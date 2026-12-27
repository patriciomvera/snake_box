import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s25376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3624304651) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 15704342568) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 16643981388) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 6272640659568023879692) (lf 2007253) (lf 2007253))) (node (node (lf 614411) (lf 116554004594699) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 442420) (lf 7449468967) (lf 7449468967)) (node (lf 6510272597) (lf 1103463281693196296) (lf 6510272597) (lf 6510272597)) (node (lf 3449251) (lf 7674755346455666966554) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 8633850931400998748188) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 13422362678) (lf 12685107373) (lf 12685107373)) (node (lf 123709958095056) (lf 1103509463061299236) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359031) (lf 8781587019075087368230) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 102258474123304) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 1035933474257403968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930565173323) (lf 96766150443016) (lf 59930565173323) (lf 59930565173323)) (lf 3424633))) (node (node (node (lf 1335435) (lf 425995) (lf 1335435) (lf 1335435)) (node (lf 129204361715875) (lf 7822284272944942678060) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 1053958868151599188) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410315284712) (lf 90169885884436) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 774704907479523466) (lf 1106006) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215841098488869093392) (lf 13422362676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 738667312957390860) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 15570763880) (lf 3326223) (lf 3326223))) (node (node (lf 14295474325) (lf 1116978477548355612) (lf 14295474325) (lf 14295474325)) (node (lf 864796144299262110) (lf 6711590966) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1053968771877191842) (lf 1103503965905731626) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3342661) (lf 8781587036667273412678) (lf 3342661) (lf 3342661))) (node (node (lf 12819095703) (lf 123151745204264) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 8486457146985404858440) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 828753600028393480) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85771235524636))) (node (node (node (lf 9463472261) (lf 9328951350) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 11543347244) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 136347495727190) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 91269531746326) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 15033524320) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 1117009263874179124) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321755) (lf 1103478675795738646) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 7453232293481722200100) (lf 3195173) (lf 3195173))) (node (node (lf 12349259912) (lf 116558702215196) (lf 12349259912) (lf 12349259912)) (node (lf 5033746499) (lf 16643981366) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 134706147819630) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 12013887651) (lf 109957874253864) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 13422592072) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943791) (lf 7674728314962298044424) (lf 16040943791) (lf 16040943791)) (lf 1053928081825431563))) (node (node (node (lf 1368199) (lf 12885426187) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 1008900881242652716) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820693) (lf 1117015860944076896) (lf 6241820693) (lf 6241820693)) (node (lf 140753462083774) (lf 107762474844186) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 11879456909) (lf 85765531172892) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 15704342580) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 13556998218) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7453340379872779288612) (lf 3375405) (lf 3375405))) (node (node (lf 6862900449933387776138) (lf 126454307012636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 981886980059775034) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 6272523563778688778248) (lf 57731273498697) (lf 57731273498697)) (lf 3457383)) (node (node (lf 11544076420) (lf 1117009263874179112) (lf 11544076420) (lf 11544076420)) (node (lf 120410416439491) (lf 704588) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 8559982881516640485388) (lf 2023669) (lf 2023669)) (lf 123151745089547)))) (node (node (node (node (lf 286739) (lf 116557292929076) (lf 286739) (lf 286739)) (node (lf 10920940892388331929636) (lf 94563100688428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 14227783764) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 8781415867995595816972) (lf 8121147447) (lf 8121147447))) (node (node (lf 1663115) (lf 116557293060180) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1053944574500094004) (lf 12819243183) (lf 12819243183)) (node (lf 8120967255) (lf 1103478674856214536) (lf 8120967255) (lf 8120967255)) (node (lf 3227913) (lf 107763145932836) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 1008892084880834588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 6711509046) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 1103478676869480486) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 7305793452179133595690) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873420) (lf 5771788328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 927851487757353094) (lf 136352327729216) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261412394) (lf 6125057697579801018376) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3187075))) (node (node (node (lf 1597603) (lf 116557292929078) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 900814488574951468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 128657088397396) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007723) (lf 104463537258516) (lf 1007723) (lf 1007723))) (node (node (lf 385041) (lf 1008926169741606923) (lf 385041) (lf 385041)) (node (lf 105564995961004) (lf 119852807847988) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584816600607743361050) (lf 1103492968776024076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211543) (lf 114362363281476) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 21475369008) (lf 136347495612470) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280644) (lf 134702523875376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 2617548835) (lf 442408) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 109957874368584) (lf 5436416069) (lf 5436416069)) (node (lf 7315742797) (lf 7674593206973476683784) (lf 7315742797) (lf 7315742797)) (lf 864776894657298443))) (node (node (node (lf 10000375941) (lf 864793387331960843) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 8486457131592242069548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933395) (lf 16643981398) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 6493992586751244533782) (lf 1810621) (lf 1810621))) (node (node (lf 1433759) (lf 819211) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 704564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 909811795379175450) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 7305676355290286866468) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 85768618557468) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 8265042167208377647162) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 1103509465343000646) (lf 135805726957799) (lf 135805726957799)) (lf 3490139)) (node (node (lf 55528894275619) (lf 119852807847976) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455598217) (lf 9150639012831959007304) (lf 114912455598217) (lf 114912455598217)) (node (lf 958563) (lf 8560226073697495678984) (lf 958563) (lf 958563)) (lf 10470121500))) (node (node (node (lf 9740205138888510980100) (lf 116557561364556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 11543543852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785941) (lf 15435874404) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105537) (lf 6272631660065350516762) (lf 2105537) (lf 2105537))) (node (node (lf 14027202705) (lf 85767678656540) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559979) (lf 102261292744758) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321435) (lf 747687706351681572) (lf 15101321435) (lf 15101321435)) (node (lf 3506477) (lf 7453376408669798318116) (lf 3506477) (lf 3506477))) (node (node (lf 8043618172539877081226) (lf 94561624227880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 1053944574500438074) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 6124985639985762959368) (lf 66527500738633) (lf 66527500738633)) (lf 3457387)) (node (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1053962166686400588) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 93467883945996) (lf 2023651) (lf 2023651)) (lf 327691)))) (node (node (node (node (lf 1138821) (lf 5771788299) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 1008900880973856812) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 8634058127770183745620) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 7453340366678639755276) (lf 2040055) (lf 2040055))) (node (node (lf 81000833945388945089052676) (lf 1053958870366240852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 105559827677236) (lf 16040452267) (lf 16040452267)) (node (lf 8120868937) (lf 1103492968507588616) (lf 8120868937) (lf 8120868937)) (node (lf 3195149) (lf 122056797306916) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465157) (lf 1116978477548339228) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356211743) (lf 981901273039798326) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 1103496269055787046) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 8560172060188781084734) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 126450682724392) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 109957874286664) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900334283) (lf 7010501413119470108680) (lf 130307900334283) (lf 130307900334283)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 5771804683) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 900814490185564204) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 14630469718) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007709) (lf 114359142055956) (lf 1007709) (lf 1007709))) (node (node (lf 647215) (lf 14630838362) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 622644) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1103475377126588436) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 122059347443786) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 85768618475548) (lf 86871553228934) (lf 86871553228934)) (node (lf 9445602264933595545776) (lf 1035951066443415606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076773038304034852) (lf 936845487368699952) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490125)) (node (node (lf 87650737709102135901454371) (lf 102261292744744) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899512329) (lf 981894676641169480) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 7305676339897124077576) (lf 7315497005) (lf 7315497005)) (lf 954848892238331932))) (node (node (node (lf 13221666949) (lf 102260353220619) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 981879282807259180) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 1053962166686482522) (lf 14295916739) (lf 14295916739)) (node (lf 17248805055) (lf 8560036930209727168534) (lf 17248805055) (lf 17248805055))) (node (node (lf 1187857) (lf 15436177510) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1053962166686400564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 11812118576) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 7010555471708161441828) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 102261292892218) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 1044946172479602762) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)) (node (node (lf 55528894341157) (lf 622632) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 116554944118860) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 6051225687487578062860) (lf 974899) (lf 974899)) (lf 5100601355))) (node (node (node (lf 9731907717) (lf 123151745384459) (lf 9731907717) (lf 9731907717)) (node (lf 3288719403) (lf 9150638997438796218412) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 128658296356966) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 6494019610548032061466) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1053928081825529884) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 105559827677238) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 101166076616740) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 7305703377987562766374) (lf 3244337) (lf 3244337))) (node (node (lf 1279072873654468620) (lf 954857684640038952) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 109964384813188) (lf 1008911876090331200) (lf 109964384813188) (lf 109964384813188)) (node (lf 136904835915977) (lf 6051207670890045292552) (lf 136904835915977) (lf 136904835915977)) (lf 3482023)) (node (node (lf 126455515504774) (lf 123152013983784) (lf 126455515504774) (lf 126455515504774)) (node (lf 8634058124478159274122) (lf 1053965465221333068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 108861046964236) (lf 1859763) (lf 1859763)) (lf 837764092583575563)))) (node (node (node (node (lf 1204359) (lf 123154631229492) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 94564711317548) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 8634085149367948017748) (lf 16040730831) (lf 16040730831)) (node (lf 8121147497) (lf 8191264172823892541452) (lf 8121147497) (lf 8121147497))) (node (node (lf 95118293049477) (lf 119856096297046) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 109956934729780) (lf 1450033) (lf 1450033)) (node (lf 1549304248956272712) (lf 1103512759717183496) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3162383) (lf 111061815083046) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046450943836164) (lf 981870486713974812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575599) (lf 14227767350) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497))) (node (node (lf 6375858207) (lf 105557411676200) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 954873077937373256) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411765419) (lf 7674584199774221926408) (lf 131407411765419) (lf 131407411765419)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 123151745204235) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 94563771973676) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912791167120) (lf 15033172054) (lf 114912791167120) (lf 114912791167120)) (node (lf 2105581) (lf 909828289731313684) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 123154631262304) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 1008922871206674484) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253801626) (lf 1103509461987557396) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925))) (node (node (lf 12416360585) (lf 8043735265026314502172) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 819254) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 134703463465030) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 15235063971) (lf 105559827677224) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 123158724870216) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 7674638242969750470664) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008892084880637963))) (node (node (node (lf 319495) (lf 12483387450) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 11543429164) (lf 97318390243469) (lf 97318390243469)) (node (lf 981901281160872082) (lf 9150639022727563657306) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16040845503) (lf 91269800181786) (lf 16040845503) (lf 16040845503))) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 1117015860944044084) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 16443277380) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 7674638258362913259556) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 1035913683048103964) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150531) (lf 954865382295502906) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 1103512766159634536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506533)) (node (node (lf 11544076450) (lf 1008922871206674472) (lf 11544076450) (lf 11544076450)) (node (lf 1044949476249731208) (lf 119852807929932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811091) (lf 828747003226963980) (lf 811091) (lf 811091)) (lf 9060401192))) (node (node (node (lf 1138699) (lf 128652189450316) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 116553870131252) (lf 3154468903) (lf 3154468903)) (node (lf 6376054855) (lf 134700107522068) (lf 6376054855) (lf 6376054855)) (node (lf 3260675) (lf 7674611231267590848538) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 774704902915325980) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 109956934729782) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510338129) (lf 1103490771363348516) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 7305793449980110340134) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186389) (lf 1053936877918584872) (lf 103914386186389) (lf 103914386186389)) (node (lf 56629748359235) (lf 105559827857472) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093896) (lf 84671522357256) (lf 136355080093896) (lf 136355080093896)) (lf 3539315)) (node (node (lf 57727112241189) (lf 128649974808616) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 819276) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 7010501415318493364236) (lf 958565) (lf 958565)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 286725) (lf 102258474123275) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 16643981352) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1008922871206690900) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 116557561380948) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 102259682132020) (lf 7449600047) (lf 7449600047)) (node (lf 5839167561) (lf 16442785800) (lf 5839167561) (lf 5839167561)) (node (lf 3383707) (lf 91270471270436) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 116553870311478) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668572) (lf 1044925281758674980) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 7453277332776530870314) (lf 3408183) (lf 3408183))) (node (node (lf 846763051944411276) (lf 105557411659816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 113812943986883) (lf 12885721152) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 108860778528776) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 1597579) (lf 1138740) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 8265006130714777223212) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 14227898452) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812360888) (lf 91269397528596) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 774704907278172292) (lf 704523) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783085) (lf 1117002666804314164) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961290) (lf 1103473177566429196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 111063425695806) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 837755297698627612) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 126450683002934) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 1103509463463952426) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162439) (lf 8781695128555888640080) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 6711328808) (lf 14966579351) (lf 14966579351)) (node (lf 7047028807) (lf 8634031099575349706824) (lf 7047028807) (lf 7047028807)) (node (lf 1071985919098699946) (lf 7231871349203642138632) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85765531074571))) (node (node (node (lf 10000343173) (lf 1105974) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 954857684774584364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 15435874390) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 111060741341206) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 126452897726564) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 123151745466420) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241869909) (lf 1103509462121775126) (lf 6241869909) (lf 6241869909)) (node (lf 3162407) (lf 7674593222366639472676) (lf 3162407) (lf 3162407))) (node (node (lf 12349243528) (lf 9150539909450900865052) (lf 12349243528) (lf 12349243528)) (node (lf 6644392003) (lf 105565599039546) (lf 6644392003) (lf 6644392003)) (node (lf 108203214755541699262988326) (lf 1044939575409836094) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391835)) (node (node (lf 15235113123) (lf 13422362664) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 1117002666804543560) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 8560172030501967134728) (lf 16040911055) (lf 16040911055)) (lf 1053928084040663068))) (node (node (node (lf 1630343) (lf 981894675969933323) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 8634085127377715462188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704818709) (lf 126458870415456) (lf 5704818709) (lf 5704818709)) (node (lf 135255903944894) (lf 108861986488346) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14026940557) (lf 864776894657396764) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 16643981364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 16443375696) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 7305793448880598712356) (lf 3391789) (lf 3391789))) (node (node (lf 8043492070650799079562) (lf 128653330300956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 8634058113476532584506) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273498665) (lf 6493884492663606050824) (lf 57731273498665) (lf 57731273498665)) (lf 3359083)) (node (node (lf 1368103) (lf 123151745466408) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 136347495612492) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007267) (lf 8781343810401557757964) (lf 2007267) (lf 2007267)) (lf 6711214091)))) (node (node (node (node (lf 548899) (lf 116553870114827) (lf 548899) (lf 548899)) (node (lf 10920940888539839889416) (lf 954857684640104492) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302214727) (lf 1117009263874195540) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7453277316283856453644) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 116554944118795) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 12482723892) (lf 16040468655) (lf 16040468655)) (node (lf 8120885321) (lf 134702523547656) (lf 8120885321) (lf 8120885321)) (node (lf 3260681) (lf 108862657576996) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 85768618278940) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 128649974612022) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1103489671985922086) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8560172049193664806954) (lf 3440955) (lf 3440955))) (node (node (lf 8117414155484147122316) (lf 119852807651368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 954873077803089992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288167125515646877738) (lf 6272631650169745866760) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 116553870131211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 7822320301741961707564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553310987325458780586000) (lf 136353669906516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 107762072190996) (lf 1007707) (lf 1007707))) (node (node (lf 647185) (lf 119853479051275) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 123151745384500) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350219) (lf 909804098797781004) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 111063962566726) (lf 3227927) (lf 3227927))) (node (node (lf 47832447049751) (lf 7822320292945868685340) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691421881) (lf 14630469686) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280612) (lf 1103489672657010736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 2885984291) (lf 136347495350312) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1053952271081717832) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 8560036922513145774088) (lf 7315742765) (lf 7315742765)) (lf 85767007469579))) (node (node (node (lf 11074117765) (lf 900822184887795723) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8634031084182186917932) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1008926170010091610) (lf 6107619411) (lf 6107619411)) (node (lf 1153055660864929980) (lf 7231862349700968775702) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1695903) (lf 1138788) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 136347495612468) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321741) (lf 1103509462390210586) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863))) (node (node (lf 32437673615379) (lf 10469687324) (lf 32437673615379) (lf 32437673615379)) (node (lf 15235326147) (lf 109963645616186) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 1044943973456347206) (lf 131407277777095) (lf 131407277777095)) (lf 3539291)) (node (node (lf 29140078370853) (lf 123151745384488) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 136352864600136) (lf 128106595131529) (lf 128106595131529)) (node (lf 958547) (lf 81373255860236) (lf 958547) (lf 958547)) (lf 94567328481320))) (node (node (node (lf 79791760605864921497911300) (lf 9328836684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1116987273641754668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 15704342628) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 6493992588950267789338) (lf 17249018081) (lf 17249018081))) (node (node (lf 936845489248239752) (lf 981870486713860124) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916399583387) (lf 12482723894) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195679) (lf 1103475378200330276) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 7674737337554715590692) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 837764092583575592) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 12483067962) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738601) (lf 6493920521460625080328) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 95668720124038) (lf 119853479051304) (lf 95668720124038) (lf 95668720124038)) (node (lf 1053955576127045770) (lf 14630469708) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023635) (lf 96766418878476) (lf 2023635) (lf 2023635)) (lf 1138728)))) (node (node (node (node (lf 1204357) (lf 119852807651339) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 11543150636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 119860995244116) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 7305793435686459179020) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 12885426228) (lf 12819226791) (lf 12819226791)) (node (lf 8120967241) (lf 1103496267042521096) (lf 8120967241) (lf 8120967241)) (node (lf 3244301) (lf 127554355527716) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 85767007682588) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405487) (lf 1008922871206674486) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024067) (lf 1103503965637296166) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 7674737355146901635140) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 426024) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1053952271081635912) (lf 1646665) (lf 1646665)) (node (lf 130307900137643) (lf 7231862342004387381256) (lf 130307900137643) (lf 130307900137643)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 9328836662) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 8633977040986658373676) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 1117012562409111638) (lf 123709085524113) (lf 123709085524113)) (node (lf 893021) (lf 6494001592850987663380) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 14630469643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 136347495530548) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 127556905664586) (lf 3277083) (lf 3277083))) (node (node (lf 10134659209) (lf 1053928081825824796) (lf 10134659209) (lf 10134659209)) (node (lf 1153027620231151800) (lf 15033172022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1103496269726875696) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 11208532131) (lf 1053944574500093992) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 8634058121173113978952) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 7231916385199915925512) (lf 15906726061) (lf 15906726061)) (lf 85767678558219))) (node (node (node (lf 13221798021) (lf 981886979388424203) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1008900880974135340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 14630551642) (lf 14295916691) (lf 14295916691)) (node (lf 16577847519) (lf 7453277321781414592534) (lf 16577847519) (lf 16577847519))) (node (node (lf 1140957193) (lf 15704342539) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 14630469684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241755165) (lf 16443113520) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 7231916400593078714404) (lf 3522857) (lf 3522857))) (node (node (lf 102815008792731) (lf 1008892085149630492) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 12482871354) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1103509466014089296) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 55528894275589) (lf 136347495530536) (lf 55528894275589) (lf 55528894275589)) (node (lf 8560226109437932765320) (lf 1053958868151468108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1007715) (lf 6125012663782550487052) (lf 1007715) (lf 1007715)) (lf 9328754728))) (node (node (node (lf 13490004101) (lf 123154631229516) (lf 13490004101) (lf 13490004101)) (node (lf 3288719399) (lf 136350985551916) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 136354877866086) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 10469310492) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 12885426230) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 1103486373316771876) (lf 14967070879) (lf 14967070879)) (node (lf 3309873) (lf 7453277330577507614758) (lf 3309873) (lf 3309873))) (node (node (lf 10478164980977407000588) (lf 981879282806915112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 116561454579844) (lf 12885524544) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355080093896) (lf 6124994647185017716744) (lf 136355080093896) (lf 136355080093896)) (lf 3359091)) (node (node (lf 1035923583015338118) (lf 1053965465221333032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 15033172044) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 111060070252556) (lf 1728691) (lf 1728691)) (lf 94563100622859)))) (node (node (node (node (lf 1335431) (lf 6711312395) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 11543167020) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 123159530176596) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 8781559983183671934988) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6346382602072256233604) (lf 9060515926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 1008916274136809524) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956256328) (lf 9396199436) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3211535) (lf 111062083518506) (lf 3211535) (lf 3211535))) (node (node (lf 14295408787) (lf 1008892084880850972) (lf 14295408787) (lf 14295408787)) (node (lf 12953575583) (lf 1117009263874179126) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 8560289157077627813956) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 5100716072) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 8043735289215570313288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690250) (lf 8560027915313891016712) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 123154631229494) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 981879282807177260) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751184) (lf 1117015860944044118) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105565) (lf 84672461881366) (lf 2105565) (lf 2105565))) (node (node (lf 1433745) (lf 1053965467436007520) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 116554944118836) (lf 12550824099) (lf 12550824099)) (node (lf 990912328639266970) (lf 1103512760522489876) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490077) (lf 828753601907441700) (lf 3490077) (lf 3490077))) (node (node (lf 101165137297544) (lf 8265096193911231774748) (lf 101165137297544) (lf 101165137297544)) (node (lf 4765294659) (lf 15435874358) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 134703731900490) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 11476983971) (lf 12885426216) (lf 11476983971) (lf 11476983971)) (node (lf 7047028745) (lf 9150593976835685220424) (lf 7047028745) (lf 7047028745)) (node (lf 1648378493358686254) (lf 8560081958509419560968) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1008892087766876188))) (node (node (node (lf 581639) (lf 954868679756480523) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 1116987273641639980) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 136354072559706) (lf 1744981) (lf 1744981)) (node (lf 140753999085790) (lf 93468823470106) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 5435957257) (lf 16644137080) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115739) (lf 819252) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 16443293766) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 8191147092427720228900) (lf 3260715) (lf 3260715))) (node (node (lf 120409073885339) (lf 1053928081826021404) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 116560715481146) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 1071984262918291560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 94569074278532) (lf 116554944118824) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 123151745466444) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7010456379322219577356) (lf 811059) (lf 811059)) (lf 5771689995))) (node (node (node (lf 106507) (lf 1105996) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 5771804724) (lf 4228243499) (lf 4228243499)) (node (lf 6376054807) (lf 16443179131) (lf 6376054807) (lf 6376054807)) (node (lf 3293443) (lf 7453277323980437848090) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 1008916274136809526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025212113) (lf 1103492970386636836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 7453376409769309945894) (lf 3473717) (lf 3473717))) (node (node (lf 103914386186381) (lf 11543085096) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630151028807) (lf 12885606464) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093896) (lf 90169080578056) (lf 136355080093896) (lf 136355080093896)) (lf 3252619)) (node (node (lf 26940786663433) (lf 819240) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 136347495727180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958549) (lf 7453223273088327909388) (lf 958549) (lf 958549)) (lf 11543085067))))) (node (node (node (node (node (lf 548869) (lf 105557411659787) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 94561624293420) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 116554944135252) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7305676342096147333132) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 981901273039798283) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 954865381221548084) (lf 11879702699) (lf 11879702699)) (node (lf 8120885333) (lf 1103472077786349576) (lf 8120885333) (lf 8120885333)) (node (lf 3178761) (lf 93469494558756) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 85767007666204) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 119852807847990) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1103512761596231716) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 909828291207708714) (lf 3424567) (lf 3424567))) (node (node (lf 990878240020267148) (lf 5100699688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520195) (lf 126456722931776) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609034) (lf 111059801817096) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473785))) (node (node (node (lf 1335443) (lf 102258474139659) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 864785693166534700) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1117009263874310228) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 93468420816916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 139275) (lf 1138774) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 116553870311476) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 765688910721662988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670533) (lf 8043618171436002656284) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028272) (lf 128649974693942) (lf 175926223028272) (lf 175926223028272)) (node (lf 55531981545509) (lf 1044928580293558314) (lf 55531981545509) (lf 55531981545509)) (lf 3227975)) (node (node (lf 14966841503) (lf 126450682740776) (lf 14966841503) (lf 14966841503)) (node (lf 4899528713) (lf 116561655005256) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 7305658325498614562824) (lf 1941613) (lf 1941613)) (lf 85771235541020))) (node (node (node (lf 11074084997) (lf 442379) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 8043735273822407524396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 15704342614) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 6125057705276382412822) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 128649974808587) (lf 1433735) (lf 1433735)) (node (lf 1387172460461703204) (lf 6711590964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 1044917585177280534) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 8560036937906308562980) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 981870486714236956) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7822320309438543102010) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 1103490773510832196) (lf 131407277777123) (lf 131407277777123)) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 116553870311464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 126457259802696) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 7674737322161552801800) (lf 16040911023) (lf 16040911023)) (lf 10470088732))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726246480931749908) (lf 128657893703776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105593) (lf 111061009776666) (lf 2105593) (lf 2105593))) (node (node (lf 11879456905) (lf 85767007567900) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 954865381221548086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 16443572328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 7453367401470543560740) (lf 3440941) (lf 3440941))) (node (node (lf 8043618172539944263818) (lf 136349911810076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 1008908577824047162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 7231754255613330292744) (lf 66527500755017) (lf 66527500755017)) (lf 3391851)) (node (node (lf 56628540153895) (lf 6711590952) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 1008926169741606988) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007251) (lf 90169349013516) (lf 2007251) (lf 2007251)) (lf 327687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 94563771777068) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731147) (lf 8265123246295321624660) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 882806691430170636) (lf 7986798647) (lf 7986798647))) (node (node (lf 42334217805837) (lf 1035944471588290644) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 105558217064500) (lf 11745452199) (lf 11745452199)) (node (lf 6510256201) (lf 1103489669972656136) (lf 6510256201) (lf 6510256201)) (node (lf 3293449) (lf 111061680865316) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 1035913683047710748) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 622646) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 882796794684669990) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 1044936280431722544) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651824268) (lf 123151745187880) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035937878814244998) (lf 109956934762568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407546245323) (lf 6493992579054663139336) (lf 131407546245323) (lf 131407546245323)) (lf 3375485))) (node (node (node (lf 872488965) (lf 116557561364534) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 900814489246040108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396576851988690042896) (lf 119853479051350) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 108861583835156) (lf 1007675) (lf 1007675))) (node (node (lf 385035) (lf 1053962166686400523) (lf 385035) (lf 385035)) (node (lf 105564995960976) (lf 6711509044) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350171) (lf 1044912087619141644) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 114362497499206) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 109961632350236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 1117012562409111606) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678058756990325784612) (lf 1103490772168654896) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391821)) (node (node (lf 6644080675) (lf 864793387331960872) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 13422477384) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 6494019600652427411464) (lf 7315693645) (lf 7315693645)) (lf 85771235721244))) (node (node (node (lf 13221601413) (lf 102259682131979) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 102157552558725185994768402) (lf 8634085152666482901082) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248936159) (lf 7674584207470803320854) (lf 17248936159) (lf 17248936159))) (node (node (lf 1695919) (lf 15436144742) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1008926169741606964) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 16443015204) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 7674611236765148987428) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 981870487385358364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 9150485882748046737466) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1103512763877933126) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 55528357437477) (lf 6711509032) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035209) (lf 981901273039798348) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 5682272791614206427148) (lf 1007735) (lf 1007735)) (lf 3489988619))) (node (node (node (lf 9740205152082650513412) (lf 119852807847947) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330671253) (lf 1117021358502264932) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018049) (lf 7453223280784909303834) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 105558217064502) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 1103478676735262756) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 6494019617145101828134) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 864785690750451752) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561655931074) (lf 128655343566906) (lf 116561655931074) (lf 116561655931074)) (node (lf 57731139051561) (lf 8559955857719852957704) (lf 57731139051561) (lf 57731139051561)) (lf 3309935)) (node (node (lf 1035923583015338118) (lf 1053962166686400552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212746) (lf 1117012562409111628) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023603) (lf 104463000387596) (lf 2023603) (lf 2023603)) (lf 94561490010123)))) (node (node (node (node (lf 1335429) (lf 119856096297012) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1116987273641361452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 9150566961834990714964) (lf 14027448519) (lf 14027448519)) (node (lf 2023655) (lf 7453367388276404027404) (lf 2023655) (lf 2023655))) (node (node (lf 95117487743109) (lf 14227767307) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 109956263641140) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449786155080) (lf 1103503963624030216) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122309) (lf 954848888547098652) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405471) (lf 116554944118838) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024035) (lf 1103509463195516966) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 136347495333928) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 13422395464) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 7305649318299359805448) (lf 131407411962059) (lf 131407411962059)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 119852807667723) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329751240) (lf 123152013983830) (lf 123159329751240) (lf 123159329751240)) (node (lf 1711434936395595868) (lf 8560036929110215540756) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 116554004594740) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253867210) (lf 1103489670777962516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 130855440597066) (lf 3375389) (lf 3375389))) (node (node (lf 12416376981) (lf 10469605404) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620231151792) (lf 1117015860944044086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731273482279) (lf 1103509463866605616) (lf 57731273482279) (lf 57731273482279)) (lf 3342673)) (node (node (lf 11476967587) (lf 12482723880) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 119860189937736) (lf 7047094345) (lf 7047094345)) (node (lf 15906717868) (lf 7305703361494888349704) (lf 15906717868) (lf 15906717868)) (lf 981870486713761803))) (node (node (node (lf 73735) (lf 102261292744715) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 94564711579692) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 126458467762266) (lf 14698569923) (lf 14698569923)) (node (lf 16577847487) (lf 909828289865531414) (lf 16577847487) (lf 16577847487))) (node (node (lf 3288473613) (lf 15704612970) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 123152013983796) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 11812167728) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 7305703376888051138596) (lf 3162411) (lf 3162411))) (node (node (lf 120407194837147) (lf 8634085118581622439964) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 8043735281518988918842) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 1044949471014486096) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613)) (node (node (lf 88255274378863047984037892) (lf 116554004594728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044945627757707400) (lf 14227767372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007699) (lf 6272586616372495335436) (lf 1007699) (lf 1007699)) (lf 116557292929064))) (node (node (node (lf 13490069641) (lf 6711509003) (lf 13490069641) (lf 13490069641)) (node (lf 4228259887) (lf 102258474139700) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 136355146301546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7231889373497756303386) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 1116978477548240924) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 109956263641142) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 8560081975002093977638) (lf 3375413) (lf 3375413))) (node (node (lf 1279072873654419468) (lf 1008900880973791272) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 116561655931012) (lf 954868680830386240) (lf 116561655931012) (lf 116561655931012)) (node (lf 16644907238) (lf 6493929528659879837704) (lf 16644907238) (lf 16644907238)) (lf 3391859)) (node (node (lf 26940786663461) (lf 15033172008) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 1117015860944044108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 114358605185036) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 954857684640038923)))) (node (node (node (node (lf 1597575) (lf 126452897726516) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 1116987273641377836) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 9150593983432754987092) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 82473304375316) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 702640716170477700) (lf 9328951382) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055115281) (lf 109957874253876) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 9396248588) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 111062486171696) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 85768618295324) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819325103) (lf 119852807929910) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 1103489672254357546) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 8781695121958818873412) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 116553870131240) (lf 12819095707) (lf 12819095707)) (node (lf 5436416071) (lf 8265096218100487585864) (lf 5436416071) (lf 5436416071)) (node (lf 1071986469458690218) (lf 6272640657369000624136) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85771235426332))) (node (node (node (lf 4630683653) (lf 9060515894) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 94564711497772) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 128649974808662) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 828747003898052630) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1053958868151468084) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 16442900502) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 7010510435711887654948) (lf 3522845) (lf 3522845))) (node (node (lf 10067542152) (lf 954848889621086236) (lf 10067542152) (lf 10067542152)) (node (lf 5033730115) (lf 15704342582) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 134705745166440) (lf 65428391780423) (lf 65428391780423)) (lf 3178841)) (node (node (lf 12013854883) (lf 109956263641128) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 1035937872303915080) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943847) (lf 1044936277747367944) (lf 16040943847) (lf 16040943847)) (lf 85768618082315))) (node (node (node (lf 1122439) (lf 981890277923356683) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 8634058105779951190060) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 1053965465221365856) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753999085758) (lf 96767358402586) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 5436219409) (lf 774704900767809564) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 136347495727156) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 13556949066) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 8560081973902582349860) (lf 3309867) (lf 3309867))) (node (node (lf 120409073901723) (lf 10469802012) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505183301) (lf 102261292974138) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841)) (lf 3359079)) (node (node (lf 11074289796) (lf 1053958868151468072) (lf 11074289796) (lf 11074289796)) (node (lf 50033081294923) (lf 6711590988) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 7305604284502109274124) (lf 679987) (lf 679987)) (lf 119852807553035))) (node (node (node (lf 221195) (lf 622603) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 6711328820) (lf 7449468971) (lf 7449468971)) (node (lf 5839052823) (lf 134705744666728) (lf 5839052823) (lf 5839052823)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 109957874253878) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490641) (lf 909817292937314340) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 7674737338654227218470) (lf 3506485) (lf 3506485))) (node (node (lf 121506572230797) (lf 1116987273641295912) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 8486511185782886891584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644907208) (lf 91268592222216) (lf 16644907208) (lf 16644907208)) (lf 3375481)) (node (node (lf 57727649128487) (lf 136347495727144) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939107644646129676) (lf 15435874380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958517) (lf 7674584201973245181964) (lf 958517) (lf 958517)) (lf 11543863340))))) (node (node (node (node (node (lf 286731) (lf 5100699659) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 864785690750517292) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 1053958868151484500) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7453250294686092181516) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 1008922874092453972) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 981886979388424244) (lf 11879702695) (lf 11879702695)) (node (lf 6510272585) (lf 1103473177297993736) (lf 6510272585) (lf 6510272585)) (node (lf 3211529) (lf 96768029491236) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 954848888547082268) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 123151745384502) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668560) (lf 1103475378334548006) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 1044936280029069354) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873428) (lf 116553870114856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 127007486189767) (lf 128655746220096) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261609002) (lf 114358336749576) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321))) (node (node (node (lf 1597587) (lf 5100716043) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 105564659515436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 126458065109076) (lf 1712209) (lf 1712209)) (node (lf 1153058410180968632) (lf 96766955749396) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 253969) (lf 136348502523990) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 5771984948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357895706) (lf 1103478675124649996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 111063828348996) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 864776895462899740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369022) (lf 704566) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 1103512761998884906) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 1335331) (lf 128649974431784) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 7453232278088559411208) (lf 7315742821) (lf 7315742821)) (lf 837755296490422283))) (node (node (node (lf 13221568645) (lf 1138742) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 954857685714108460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933443) (lf 1117021358502264918) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 6272631657866327261206) (lf 1941693) (lf 1941693))) (node (node (lf 1695879) (lf 1106020) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703188) (lf 128649974693940) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 765696606900404250) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 7010528450110397169700) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 1008892084881113116) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 900822185827434554) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 1103509465208782916) (lf 128108608643271) (lf 128108608643271)) (lf 3473755)) (node (node (lf 1351717) (lf 5771984936) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 128656283091016) (lf 128107132035269) (lf 128107132035269)) (node (lf 1076488969238724782) (lf 8560181037701221892104) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 10469212171))) (node (node (node (lf 9740061023700435124228) (lf 116553870311435) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 1053936877919043628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330785989) (lf 136354475212896) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105569) (lf 114359544709146) (lf 2105569) (lf 2105569))) (node (node (lf 14026940553) (lf 954848888546983964) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559987) (lf 1008908577555300406) (lf 105016045559987) (lf 105016045559987)) (node (lf 123710025195727) (lf 1103473179177041956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 7674728330355460833316) (lf 3457325) (lf 3457325))) (node (node (lf 8043618171440365453450) (lf 94561490010152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 123157785346106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 7305541231908302716936) (lf 66527500754985) (lf 66527500754985)) (lf 3441003)) (node (node (lf 88858040197222780681601030) (lf 704552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 119853479051340) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 91268860657676) (lf 2007219) (lf 2007219)) (lf 1105960)))) (node (node (node (node (lf 1106053) (lf 9060401204) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 981879282806980652) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 981901273710936148) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1044936278015803404) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 1053958868151468043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 954868679756480564) (lf 12819226795) (lf 12819226795)) (node (lf 8120967253) (lf 1103490769484300296) (lf 8120967253) (lf 8120967253)) (node (lf 3326217) (lf 114360215797796) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 10469408796) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211759) (lf 136347495530550) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 1103490771497566246) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7305793455477668479024) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 6711312424) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 981894675969966152) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407546245291) (lf 828752500516749320) (lf 131407546245291) (lf 131407546245291)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 9060401206) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 8265042159511796252716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502259728) (lf 1053962166686400598) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007725) (lf 111060607123476) (lf 1007725) (lf 1007725))) (node (node (lf 647199) (lf 1053962168901124186) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 126450682921012) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 1103473178103300116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 114362765934666) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 1008892084881031196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115557171377) (lf 123152013983798) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 1103492971191943216) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457357)) (node (node (lf 2886000675) (lf 954865381221548072) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 1117002666804428872) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 7231889363602151653384) (lf 7315693613) (lf 7315693613)) (lf 954848888546885643))) (node (node (node (lf 11074183301) (lf 954865381221548043) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 9150539918246993887276) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 123159932829786) (lf 14698586323) (lf 14698586323)) (node (lf 17248936127) (lf 6494001593950499291158) (lf 17248936127) (lf 17248936127))) (node (node (lf 7600842271574581133446) (lf 15435874315) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 119853479051316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 16443064362) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 828759099465662500) (lf 3408169) (lf 3408169))) (node (node (lf 85232590831888008332066826) (lf 8634058096983858167836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 981886979388571706) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 1103509465611436106) (lf 135805324288199) (lf 135805324288199)) (lf 3514795)) (node (node (lf 55528894308389) (lf 128649974612008) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747652) (lf 1008922871206674508) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947)) (lf 9328558120))) (node (node (node (lf 9740205152083120300038) (lf 119856096297036) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1433647) (lf 128654404042796) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 16643981412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 85768618180636) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 1008911876090232886) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 792723702625468452) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 828759099599880230) (lf 3211569) (lf 3211569))) (node (node (lf 1279072873654468628) (lf 94563100622888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 954873085387358340) (lf 136351925076026) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500509225) (lf 82472499068936) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)) (node (node (lf 126455045701766) (lf 14630469672) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053962173196812426) (lf 123152013983820) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859795) (lf 107761535320076) (lf 1859795) (lf 1859795)) (lf 94561624227851)))) (node (node (node (node (lf 1597573) (lf 123154362794036) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 1008900880973873196) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 1008922871475208276) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 1117009264881107028) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 954873077803057204) (lf 16040583343) (lf 16040583343)) (node (lf 1549304248285167688) (lf 1103509461182251016) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3326221) (lf 12349390886) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931262867980292) (lf 85767678771228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953575611) (lf 1035944469373550646) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 1044926381270302758) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 8560199085085080240196) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 102258474139688) (lf 4228112407) (lf 4228112407)) (node (lf 4899528773) (lf 1117002666804346952) (lf 4899528773) (lf 4899528773)) (node (lf 131407411962027) (lf 7453223270889304653832) (lf 131407411962027) (lf 131407411962027)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 119856096297014) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 954857684640301100) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 1053965465221333078) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 8560081965106489327636) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 123152013983755) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 981901273039798324) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253867162) (lf 1103492969312894996) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 6272640672762163413028) (lf 3391773) (lf 3391773))) (node (node (lf 12416376969) (lf 954848888681562140) (lf 12416376969) (lf 12416376969)) (node (lf 1153027620096901296) (lf 126450683117622) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029942616135) (lf 134703329247300) (lf 61029942616135) (lf 61029942616135)) (lf 3277139)) (node (node (lf 12013838499) (lf 954868679756480552) (lf 12013838499) (lf 12013838499)) (node (lf 5436416009) (lf 8634085142770878251080) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 7453277314084833198088) (lf 1957999) (lf 1957999)) (lf 981870490002604060))) (node (node (node (lf 188423) (lf 12482723851) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 1053936877918928940) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 128657491050586) (lf 14698569875) (lf 14698569875)) (node (lf 16577716415) (lf 90170288537626) (lf 16577716415) (lf 16577716415))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 15033172020) (lf 16644571321) (lf 16644571321)) (node (lf 14832853205) (lf 2007224) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 7453277329477995986980) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1103509466953613406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381)) (node (node (lf 94569074278532) (lf 981901273039798312) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747592) (lf 1117009263874179148) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007667) (lf 6493947545257412608012) (lf 1007667) (lf 1007667)) (lf 116553870016523))) (node (node (node (lf 900799099506311300) (lf 9328951372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 5100716084) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653250196) (lf 134699302215688) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 954873077803057206) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 882795695173042212) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1044936279760633894) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 1035922479140667432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 15638249672) (lf 7305586267904576503816) (lf 15638249672) (lf 15638249672)) (lf 3424627)) (node (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 128649974808652) (lf 51132727140421) (lf 51132727140421)) (node (lf 991349) (lf 6272631652368769122316) (lf 991349) (lf 991349)) (lf 981879282806915083)))) (node (node (node (node (lf 1204363) (lf 1105972) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 8633913990591875072044) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 1035944469373681748) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 7453160227091591118868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 774698310208405636) (lf 126452897726550) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91880723694654925561987088) (lf 1053952271081603124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 1103472078054785036) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 13557497930) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 10469425180) (lf 10537312389) (lf 10537312389)) (node (lf 12819325087) (lf 123151745466422) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 1103490771766001706) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 8560226107782356140102) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 5771804712) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 954873078876897352) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458493610) (lf 6494001586253917896712) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85765396856843))) (node (node (node (lf 4630814725) (lf 6711328779) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 1053936877918847020) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329702032) (lf 819286) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007277) (lf 90170020102166) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 15033171979) (lf 1302667) (lf 1302667)) (node (lf 102266595197074) (lf 14227767348) (lf 102266595197074) (lf 102266595197074)) (node (lf 1810525) (lf 1103472078725873686) (lf 1810525) (lf 1810525)) (node (lf 3359011) (lf 7305658340891777351716) (lf 3359011) (lf 3359011))) (node (node (lf 12349259924) (lf 8634031075386093895708) (lf 12349259924) (lf 12349259924)) (node (lf 5570601027) (lf 1117021358502264886) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 127555697860712) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)) (node (node (lf 15235080355) (lf 954873077803057192) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 1053952271081832520) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 7305793433487435923464) (lf 16040943823) (lf 16040943823)) (lf 85771235917852))) (node (node (node (lf 1237127) (lf 1008911876090232843) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 119858310889516) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820741) (lf 15033204832) (lf 6241820741) (lf 6241820741)) (node (lf 140753998954686) (lf 104463939911706) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 9731940489) (lf 85765396955164) (lf 9731940489) (lf 9731940489)) (node (lf 32439015923739) (lf 15435874356) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 16443326538) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 1044936279626416164) (lf 3326251) (lf 3326251))) (node (node (lf 120409073868947) (lf 1116978477548732444) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 8265123232001670463546) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 6051162634893771505672) (lf 66527500755045) (lf 66527500755045)) (lf 3408231)) (node (node (lf 94569074278532) (lf 14227767336) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 128649974693964) (lf 58829979623499) (lf 58829979623499)) (node (lf 111830139851395718072385586) (lf 7453178237092054122508) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119856096297000))) (node (node (node (lf 352267) (lf 1138764) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 126450682740788) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1103458883646619656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 8560172040397571784730) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 774704904525938716) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 1053952271081603126) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564942032) (lf 1103503965503078436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 8560226090190170095654) (lf 3522869) (lf 3522869))) (node (node (lf 103914386137229) (lf 3624304680) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 123158187999296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 93467615510536) (lf 1925227) (lf 1925227)) (lf 3408249)) (node (node (lf 57727112241161) (lf 15435874344) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 15704342604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2040053) (lf 8560027917512914272268) (lf 2040053) (lf 2040053)) (lf 9060139060))))))
set_option maxRecDepth 524288 in
private def p25376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a2115c08704553cde0438f36845b021c11646218bfe1882238c60108e13cee0438f3a8717018c1c5413180be04c204dc0830135028604180a088ef180423b44738c0211ca237c60108dd11d6300847480ef017403b46238bfe188a312c5ff0c493cb60428f2c82c702140b14161810a05820b3c08502cd0e36031838c871f018c1c74f5f869a3d7a7dfc0451e9d3ef60738fbc83e701840f94e538cce192a373c2971fa502ce7518e9d01663a6a36bc51d00551b1e37d81858ee21b9a059c1851ca63a64732805f01661a6e7178689826a3a7a059c27500fe06bc16e82150dae1e2c34d86d90ef61b1c3448677032601640788d8501b207ec01780b31f7e003403584010a660ce41bc839307163aaa781c0d91f8906167818e528307061432481829fd337cc0b68e2e9c7304dc0998e389e0704dc74f4e7b80fe064c16e8fe90299394e75190271cf63bcc7818e5300fa0b7413f81af042a1aae36c877b0d5604b2813ce991d3639940d7807f04ea0b7410a86d90ef61aac721812d83260164166812ca04b020c118809e8723018c1c84fe98d6608527efc30105f11ace7f486b2866318ec32483308d5f1e24357403780f6035411d8037011d1b2e0068fdf0d95408e135902181c20ab280fc02706e53e860308fa0a03b06cc14a8faea03700a41b950198366077279cc0871e71405e02e804500ed1ac602c86b0a02b0f1403b501381d2404620b80cea01f0a2c15646a58ed61a92806c0e30319402e391868487db02241f65009810e0a14067400580aa00127dbc0b31f6e04ba002c069000a0df21f8c08907e1401e05e80cd055540163078f3c87db104c1f65003805a024a800c0bd05593ffe7e686d89ffb100c02a834107420dfa350c6a101653fee05c80c905551a6634c80b28eeb1e443ba85de9ff301540fb803100cd1bc67e686f09fef08c415346b181ea064403f82dd059a05340968fb90d613ea619d84050ceb00340598fa90ce91b763a686dc9feb06d4134472b8e221caa7f9c04b04a606d40eb4ff18d3602ca7f7cfcd0d2504b607a812c9fdb130422584e309493f9e0648fe69fd70a6c19447098f221c227f4c76b0db53f9e05c82ac9fcb1b743a686949fc7038412c82a69f87020c07082591f853f863c087169fbf1d3433d41eb850e07aa7eec61b1fb718d43bf87910f1d3e4e37d86d18ee21b423a1c7910e851c1e7c987068f031e0c3c0469f8d3e02ca7ecc5fd056a0b1a341c3250d061c1a7ebc2b505893f562af8f349fa710640674fd1842602cc7d486d68dab1e2436a4fcf8ef61b1a7e6c77b0d113f1602c81fb1f893f2e3cd87069f9302241f64fc78bfa0b147cc861a8ddf1b5c37782a09f8b00bc03346918f161a4279ec5df0c6a3cf43b94fa78bbe3e9c3a84fc38096026a362c07f00b206bc7df82130d8a3ed63c586d68d8701647df467d81aa08ec15046738d861b2c339867d0d0a1ca47da469d8d3a02ca7dacfb500d53f06059837f0d3a1c963bd87249f7f06bc0f44fbd808a3d52377c78b0ddd3eee0448413019d3ee63bd86aa9f6f1aac3bd869c8de719f43794fb5800a0dfa353c7890d4d3ece0e78a129f630a4c7d7c06103d53eb63b586b2813b020c04e4fab8f121b0a391c7890e453ea63c5869a82cb02140b246a38f161a8a7d3c79b0ee5078604381e09ebb02247ae4fa58cfa1b2a3b2c7910ec90786147822a83b3076400a81e09f4701841498fa1836607aa7cfc063068a0e321e4c04707911e363c686349f3b03941554169810a05a27c5cf8b0e0d06fe0de81bf0be93e6e2ff85710c410b0e08581c705853e663bf86f78f221bda340c7810d021c5c1924f9785320c92389c1b900551a0e34187129f2b012c0ed4f938d061c4c1934f91864e0b447c7c7130e031e6c3804f8d8242061a37cc6f9064e1a0438b4f8b8f361bd27c4c2c71ec318d47b086f89f0f0acc0f282ce8eef1ddc2ef47418e821e6c35a4f858c2219727c1c04f03b53e063a4874f0e193dfe3cd87409efb0bdc17c82bb04513dee3c186f88a43009401385209ef3070c14882289eef0c1c325443f851e089a21ac435017a10fa7bac013004e0dba7b9c1b7036a0bea7a5c34d1e953dc67b38dc907463712376c2a10d861e243764f6f86020bea7b6c0b9017a13d27b5c6691ed30c143254f67876a0e746e3438980c60e22356c76b0d59153e2a3854f0be93d960d181309ec718d43aa8f618f061e4a0dcc1b7037217d27afc06308360e227aec41d07e13d6e03186210c260e427acc425019d3d5e07e84588c4f19b43134f5580ba0f3403b4f538bfe189a7a8c5ff0c2218927a7c05d01ca01da399c05d079601da215c42b0e461e243994f4d8c2218542b94f4b8112106c1f444fd89fa13ec3254f4981120d1c7a443c980ba039c1e480769e93104c1f44f47882a0f0c1c44f458c6a0c943c787910e293d0e262862b07be16a47a0c4a31e7f18d43a08f3d8f361e3279dc58f1e730a441154f378376089a2c4c62b0b520f7c2c44f358bee186c2958f338efe1d4e3c887529e6318d437387710f293cbe31584c507be12a2218c4310866033a796c10702c53cae7958c1b090a30e2795c489091e3022794c45108a600aa793c62d05720c3417041f383760a340f94afb898218ac271844b09452be657d8af909262c7a57dc48909162bea792c1e50411) (q (ReplayFast.packedGroup 6 0xb7410a86d90db63ee47d6812d06f610063448e4286f73fa47aa80f11c5d064e0c98ee104b23d6a0c9c279035e0b7410a86d90db63ee47d6812d1c86064c7aa80f10d35064e0b58fc31d1900060c98e99026609e40d7800106f6085416e8ea286f709e403f80590db23ed47e68fcf1fe2019c03786c3080200cc016839306f614cc70a8fe51c2d000601a8e9902663a8c13c81af00fe016416e8001042a05ac36c8fb51f863f347e78ff11ff2019c03786c3080200cc1c9837b0a663b947f28ee88d57012404f4133806a1aac09946b18b7e196a355c6ab1e063a7a357c1911c8504ce01a81330d5703946c241339cca3a6435581331b0a3a8c0d787830d621aba099c08b04f206bc7f48d851d460b7410a86d91f7204b40998e42854f0a2c15346ab8d56361474c8ea3035e1dec35880f10d5f38e470f81391ca91aae74c8d8504f206bc35786ab1c211abe0b586ee8327064c75146ab9fd20b7409982150d56373a34ec27d0d3900260d283208003002434280670002000c3bd400985ba09ec35786d51eaa002410a4f5585ba064c0a64f03865a0a241564eb3862a033a753c289034a404a74ec1a50f25338628b85a081ef03dc09846e78342017c3734cdd88420e423c9c2971eb11e26210838e8ddb10841c446c5805a034c3c946b3856a0b82356c0e71ea91a9e16286f70e2a0c92352c54b07210986356867884bf098412f864a8d2b3f2c3c644e5868a0e22133c02906e1053e37681e8806b3a7474d80351cc904662318118822f069427a409b84ce0c82047c6a50cf100d674c81af04e2023c0fd809b1be6361474f823501aa084c36e8695027200d2055c3450721026e0fe81fb03ea06bc02c827100fe36147468e9f1d66037c0208077027204dc7de8fc5078a38bc7218eaf1d4e3aac078819101ba00f47d4408f9d3206bc05580d90136023c6f940b385be3cf204dc0ab1d3202cc08b8e9f0f123a3402580d9035e0164138807f026a390c0c886b30462027c0718eaf076e053c03786850daa026c10a414f81ea06441db806f0d0a1a9c3578699025e13940a746b3835e016403f86c5042614cc36c8fb51f9a3fc4037840107260e941c78eaa89cb13942048ffe8d4705343598214822f02ac3c48e8d0096338466e80d91d3206bc02c827100fe02cc71780f11e0600bc34286871f561b5433886a303ce1b0c10982150a26183411882df022e026e0b5814701361a6407184079d5e10242038fff9d6a19647584fe5868a0e2a08bc11702323f5c2238f658cfe1bd27a3c4051d55099e14b865a8157099c06a80ab1be51b2619d837e8157099c06e80ab014e034474c82710166020c6c28eaf00ba3d1c7468f650d861b2436686ad0e2216e475a82970832033c0d281a11d62390c07a847b025d3d967de8eb30a763d927a3c1af04e201fc11982130db23a7c7dc8059027204dc7178e4301e200ec097867708fa0ce47a38eaa9ee310541c84f67819a0c82377c0410139099e74c81af04e23d9c6f98d85046a084c36e86951ee200d66f98fe9006a38ba047c2350ddd00d601a808e84c7099c32382629ee304e474f4f679d3206bc6c280df008240943774f659d560f0c80b4f5b8096027a377c2710ddd39ee7bf84a28f37038c04e479981c6027a3cbc1ab0062084c7ff80668f2b16cc1344793811e3f9410947918c6a1c6c193478f86960d242fa478b8cca3d423c4c0d904e208cc0d586ef8dde084a3c1c16d01e21dea339c05b0ce51dee13d8e7a8eef17fc7ad47738aba3dc23b8c06320291dbe03d90028d8b09e4362476d876e3d9a3b5c05f1ec901ae02a806a80cf0154033406d80aa01b2034c05500d101be02a806e8b1718a42c545878c52161a2c2c6290b09129e31584a6894718ac251452d8bf214b2297c5f90a5d053603e814c83cf01640f3409380f6024a109c07f0425053e03e814e82a301f40a8438180b60e021bfc05b06fd023e03d808e86fb016c1be41e980b207a2097c057025d024603d8090859317f416442c78bfa0b1a165c5fd059511962fd8464858b17f4162421580fe085230dc5f70c350b8631682e0895318ac25444a58c561292172c62d05c90b8e31682e28a6317e429845298bf214a2295c5f90a551d563c187768e0b1e0c382474f8f061d52396c7910ee51c763c8872c8dc71e4437146b78f221ada33bc77b0ced1a663c486988ce31e24338471b8e3a1c6a387c71d0e1d1bfe38e86fe8dd71c7437546d38e3a1b4a35ec71d0d791d263a787488e731d3c39c47318e9e1cc235dc74f0d751da63b887688ec31dc43b0472f8ee21cba3abc7710ead19fe3cd867e83631e6c0d847638f361d8a3aec79b0eb91c46388876e8e6b1c4439a47218e221c823a6c74d0ed911363b5844c8e7f1dac39f471f8f161c7a360c78b0d8118d63cc86348ef31e5c31a47738f1e18d239bc7950c691afe3c986348bbf1de42ef467f8ee6177a226c737089906c635f81b0801b19fc006467b8cf6003233cc679001919de33b800c8ce319c40064f8d89be3e320f5c06103d53f5e2fe8fd69fdb18ac7f650278c263e6a7bcc0871ef110fe043843e8c4f17fc3134fc580a61cca7a3c0631e8d0fa604483e88147020c051409f8106027a1f5c08907d50fbe04483ee83df01840f741ed80c207b20f8c06103e108be043822e844f021c1134229810e) (ReplayFast.packedGroup 6 0xb5446d88bb03b60cac19788770f9237a40a4904b1b23418445a48778462030405a8cc710ee0aac6c84877842221da6c8cd911bf3419c6ebc7ad029221ba6c8c089010e021425d84b90bde168c3348659066921de457906111210cbe118801100420cbc7638815902a075c735432f818208c405a8083010e02146ea8cc71cd208ec1558e708657020c0438085065e37e4195905b102b020c04282370466375a195c32b065e21dc0a488151b2237a26fcc32b065e21dc11880110042075c73581491d0a20546c8c2dd1bd921de11880110042075c0608faf0106021c3d2879d0f42072c7358e4705ba37e411a8ed0902b08c4008802103ae0cbc19580c11f5e412c09c9061106e1f7c6c8881483b70b5446d88bb20a21f240a48231018202d4008802103b60aac8328e6b0fa6073443b50698a1e14aa828c2d511b622ec11880c1016a004401081db05563894833886e9c4b022404284e9097137a604390511bd205b47124de98106021c6f44e85810e3a12833c8b50f9241960418087010a05240468e6b1bae08cc6ea4ec78462411a457c8af0f853af62d7887691770c1c04180852092060c0c4810b024212fc4068fd90dfe22ec31685f720c9203640c848f10193ade1ef85849b23021c0e58e6b1c8e0b7475e8d9103f63b42723cec71c8e0b3475b50658b6218d2831c3df09454186044808509ae416282fc50f04220f7c2c5505d8dfe1cea82dcdd5047639c2735c083010e02146e88e69046a39aa82cc44f0975331e008802103ad1a5634a82cd1c75007e05f801f026115162a285f48d2b021472c42e58c5a021c04282e5198e1a5282bc30501060044043802120ab077413550538e6e1d5c2945051810e021472d504f84d2030405a82aca09b004401081dc9cbf39542c348af829222ba714c62d0e590b8631682e09bdb020c0428e5f1c5205b46f650458dfe4112825c01f0022049a420c5af10811dbe15a8f88805b00b40348fef0edd22ee439848f10d12246448848f117520ee416848f10754126041808509ba06227c8c60905720c347c85047818202d415550458f0e186a821c04d013d26fe4ed89c506ba26fa120c5fd0dee1cb412082ca85c316ac108878d1f960b82820c1c1038617d281fc5f503860bea81ec1b303d940ee3cc830901393ede05c843a9abb03a421d40f581ea3eda06ac0d51ab940e61a78390a06f108c1c75035850a0aaa819c415087140c62b48bc4a05f15942af8bc09e673ccc30d502d8a1e14ba815c3e90b45046601e8118a053021c14780cea04b04140b44fb780ae3eda80bc05303b94056333865aa007066c7ffc0ff02613d6e20d8f5a855f0974070809e85530abc05d82a88e2f3dec38b4ff995c63fde4c9856b15b53fc619b8ea70a113fa6286852a9fcb1d743a84fe389ba140a7e7c4db08dd3f3607c81609f8b113c2374fc381c610ea7dac66d1f530b543124f5b869a0e2a1bac74f0ecd0db61b6801706e93d6615986ff05893d5626b844f08e13c3e2d387969e07176c2944ee9899e0d841fe4ee5889e11d2770c7370ed2162a75ac70b1ef63f62758c21f1edd3aae26c8e9e9d471aec3bc4e9f82b612da3c9c4cd0f253a6622784b49d030c04325477b89861dea73ec12108e139b608981729cab1da439b4e439f961ad271cc21f0b3938be3c682b51f960b9270fc21f05e9386e39787469c2b0ad41724e11836a08a23cbc08100fe1e0a3c9c07d00f605c23c1c50f0b151dee22284a8881b020420686988e67020c0c446dd809a027236dc04f03b91b661038341074e1b5e1bf900b00d51abe01980d9040e0ecc03546a38a2e166a049c0d507ea00e4049469b89ba063233bc03307360dfc80580688a0f0e941d88f0e8a03386c29f8e16880f0a2c20c85c68803021427684e9019e00640b1437b89623cb21bcc5070c7614021a8c0e5042b011c399419581ae00e41fc8092826700c4035412d8a3e1b5a054c49d09e900d626f864a805f0d441a785f480033a6c73280010266034c6f980010266036c01a8195005e000474c81af01523a8c16e82150db23ee40968400805f00040998035005e036c0caceaf1d3e029e144832d029501b63c7836e805f000409980db1d3206bc05280a70152016401a8ea31c5e3abc16e80f1005e085435186d902d63f347e786771f860ce474681f700da1b0c1c983790a6602bc7554193819a10ea057c4150715019e3aa87450945000674d8e99006a06bc13c813300020a2403380af1bbe00b473e832d02960dec03486850daa1a6a0a5c0e9055902be0338289015e07dc7368e7d065a3f8a057c0671cfa0384144832d1fc639b414482791fee1e5a033ce9f080e064403381f7015e0a2413c81af065a37cc0c986da815f1b7474f4067880e065413c81af00fe01640578df31d6200b403386851f561b5436182150a66052c338865906723ad429f8cdd1d5502be20380e101060654057818f051209e43578eb100be1a243c98ea708423ad47578eab0a7e0e8433986c28dbb0cb41448fe31d19101e13c81af00b23a7c203832d051201fc34f86dd0d371a6c1094407880e3c0a36dc6c50d3708c4154440781d2101a344c05f0342033a000c0011cc90dee1db8e8080033a6401a800101c20dec751409180d23fbc048419388023fa2000cea3006a3a64099800103ee064c1bdc279035e))) (q (q (ReplayFast.packedGroup 6 0x125e41487d4800b1f9c41787d9084e018c02e8005092e0f5c2b8881c8d4f0acc3534497800a1f6406280b700c60174007801b03ba21941ce83b71b2a07d41568db4800b001424b880f018a02dc007801b03ba0ab4663480f907a205c240880e907b003c00d81dd016e0314156806100be23447278eb908fa20f2468c06100be0804450868b88fa391233bc33b0ced125e02e8061001e006c0ee8d89103e073c46340058fb2185c06280b700c2017c02e800f003607741568cc7000a23446b94005998e101444d806100be036c3458e4508fa125c39f80048d17018402f82010062393c034847d0d161cfc24b4cc780c6018402e8da511ab3afc1008ef09137018c030805d073a0edc6d247d98c2220bc33286210fce1f64007801b03ba226a461c1cf1d71226e06380b700c2207c46381cf08763b0a41ec1cf11351ffe7b282c48fb3003c00d81dd018a02dc031805f055a1ffc0fb81fb1daa392476c847d11aa1f623ffc0b7018a0ab402e800f003607743ff8d9911aa207642181e511991ffe02e81f51b7223543ff81cf107a079446147ff8ffe079440e488d902a0b12378c6f1054120a644681e51051235606380b70ae210f244fc71f06c920be16a878a8fb3227c41781e50fb1234623e88a0919707d46dd48c189b222ee0ad81869173031405b82ac916b0bfc19a48af89b2192a44cce371ad607fc7194887801e006c0ee48838c864152002c68b0e4e0e8400246738ce607a243fc30105ed21e626c818c90e70cec1cb837c90df2524244895290d7137c23740b186fe02c40f44869802e007401180291e5211ca42cc4230715211e1a383e8896312c40b44711837e3eba36fc3550be91b362598f4a8d3f040c098458381be01da14ec05b0a7e02042c181af053a07a434f86cc853b0a7410986df0d3f1c442dc429d853a1a7c2dc48418612062434d80f902d120ee5c285bd170d165620f859506aa0faa41bc6070c122c9a2c4c5890e8f1da43a3483380be017409e48198efe1d4c294480d8e8205c23fec2ff0c951f2630a865a8f6316b43d847c38cde3da23dfc3d51ee20f623ddc50f0a511ede26e85048f630d742b485288f5b191c31c83348d57191c32281890d56061a1ffc7370e5e0ffa3d2cf7b0e9e3c0c16347a18026407a313c5af039a0a6c1244623809a028a197c089010e3382061c1db01860cba25ec4411e790cae2fe832a89431d6c3698208865f15d419780c100423ebc0ed88470fd623440f28ef6865f0cbc2ae81db0fd623442b3862711b50cbe30a855d03b60cbc34a88da865f19b431140018002216211cc60d0a223cf2000c0010472236a172c1cd0a61030e30880c285c316a482f42458112021426c84b88473184433681db0c49030e3368624803f0afc2fa4001908e007c0ed87fd01860cbc00087c91b2217dc0608083010e008404284c702920ae43168e731bb238f411c86350e1e0b8c1668faf1cdd00063fe80c3065e1f242fb862d0002221c26888b90b5e18d437f880d103100063fe80c3065e00043e4887f03b6020c042808d1bb2052471288b48003076c3fe80c3065e022404387a109aa000410882450f6e12f43d64245857217dc10885ab097e18b4170863505ca0c2c37582451bad00063fe80c303b60cbc3d084d5097e191415c86090bee18b40008089010e1e943d887b70f8611142d0850b1e79000615c862d010602140008879115e22ea000c6090bee03040448083010e008404285a10a16145c0f680010f7616c40468f3d1bb2128445a47bb9d7a21a479e844510dd1e860ed87bb10e6023444380830046004445c837306c2383225ec3df1e090cbe3e988c081871ff4041808501860cbc3d0830709791e863fe80c3065e41842fb862d0f6e13043d286350dfe1efc3d0880d83a23f5a3d2c5af0f7d0cbe3d284f7065e123c3d8432f857217dc3168083010a0c1c0c48183097e042c40682c70dfe0cbc31a47a589ee1e9441d8307105b020c04284bd89be0622061c7fd0bee18b4266848f01862104416878d20c23dfc41b81491fda20ca061c48f0186122444140c38ffa17dc266862d119616bc31a870f0572418406182e30292122444c40c3a0c2030c0a488b48187418445a830b20c2007c3fe84cd0bee18b446585af0f1a3dfc27b80c3018202fc0418021010a3fb427a86690cbe18540f684bd011a21aa198c4f50cc10916198808d05320912465c489113922ee0468dd8865f16c475e41db803e0b5446d81db10b21ff444880c100423ebc423832d065e0c1404180870042232c36d88bb04d50cbe041808503061f246f48ded05ba0cba45dc7eb0c1216942d988d51176073c41148bb8a1e1fac2b58f349123020c043904d04c521de29588158eae1bea3efc2b3058d076e0ed88588fa70c1c824479d8216062a34fc74d0d3d076e16a88db0106021c04288bb03b620543ce8de9209641843ef87d3029202346ea4815804208c400881d71d0a03040108faf046202d404381cb102a21dc6ce820105563bb243bc08703ee35fa40ac1391bd21e8234ac7eb0ad6232a0edc0c1046202d415581da897b37346e982cd1bb50cbe04286951bd9076e0ed82d511b600841188011102a18ec32488bb066a084432282310112021c0428cc7065e167c2d086590bde12f46fc432f915e135c26a889086573d847eb41db803e) (ReplayFast.packedGroup 6 0x42be15982c49e0713641818f028dbf0d4c36f4dbb9b7618d261ac485091e30d251ec5a7147942b60e8808d048d3d667ac863497ef2fdc2d785ad147d2fde53385b117ed28f62d585a91479429e24489368eb31d643ad86ff0e72429c16450ab85320992854c36102261de42ea82c70e72429e2ee8464a14b16a42d38bee97f716a42d38bfaa147073c7f450a1890a252284fc41307d542762af861a8bab1bf437f87390c6a17542324b998b5a206220dc5a917310d361a6841b07d53bb6776865e928f12144a3509b8c52143c2d390999ec614aa84bc6130ab52ba67ec82c705662ba284acc4d091230ba3d2c7a50d7d424e3b3874f0f7542462fb85f915b9423e332902e87e30094013822f019a0fc283cc0c9019641e2846c0e700ed422e0128168a113042c163508788861d52842c2b30591420e2ff866b0c951e0e2d38782a1030d5c2ae87baa0ff19a432d476f8c5a17f43b74f698e721d622e5c41f052241e22c5cf690b92172c2c5874709513da63c68ee11efe3da283ecf3f0ef541ee30a855aa0f308bc01483f0a0ef123c61bc485186d41d62428491175941ce2488bb8a0e30acc7b287de8337121456440ff833603fc0b15033862e40ca663c72d0d7e1dfc7bd8cc70c3541be2ec8ee09d473a8c0ba506d8dea0b125ccc5111dc11dce244849317311db63b9876c9fc30ca47f0861aa0d7005c0ee50678bc2192a737ce6f0281419600d80c5045d417e152826ca06719a48194239856608e270ace151f163f5a82dc55b0aae15c41c4505592ca044c61550518bee17ec560504b9ef61f7a770c6291dc1407e2fc901ea07730142438b9ea067198432f86150ce540c61e0855b0ae940be308865e975f12342478481175d40b62d38c22a03f18a42d3901e9c5f18b4717501f8a1e3b82544c62d0c522a22565c48f09022b2a14ec2710539210626e88408db3102c36c4fa58092028a40cc55f1031220e31f88828803067c2004e458b4e3912468c42711a138362d98e0c91970e9c465489b874a226a7ccc55f20613e1607490329e7b136479e4ec789ae3b1a0dec1bd03dd0ee60cf83b89ef3169c81640d581b2035279bc0e320751dc6072877084ff067c13f4d6b8cca35aa2c1c0410b050dee0cf837a9d97165c7bc4e698cca3e1267ec28d1e6d32ae26084cb10d9329626988708f2f20842fe85a5010201ec03f87970b661fec46481d1048e1bac6528cfd195618d267ecca50f2e2324410807b0102169403f85b30ff6074412386e11f963b5c42b8f7f00fa33f473b8ecb1f32012c27080a3094e056c4594cfd994a1e5c464882100f602042d2807f0b661fec0e882470dc23f2c76b88570dd617f41128f9519fa18d2652c7971192208403d85a500fe16cc3fd81d1048e1bac2fe85931cd2329431a4e698f2e164c464882100f602042d2807f0b661fec0e882470dc23f2c76b88571efe191c03e8f9909c2129c45984b31cd23dcc7ca4f9980f6169403f87fb048e1ba43708fcb1dae215c35d86eb0bfa3e6478288b30c5618d27ccc07d00f605c43e34e9f9f920fac227834708e908b67e483eb00520d4c74f822c9ee3191431c865b0cc217ac17884b6800714fc0014f698bb212a279ec15b09713c1632386451e07056c25b85f305f53b5e03e807f1c291e5e4698797104136de2128291019d365e6db8d9703f63b5a6dbc1f503ee36da3cbc5fd0f2d39560e587e88f2f18a42d288c91caa1e5a776c5ed05e93b460e882469d8f056c71b4ec3862e197275fc563039a16bc7f44287850e07c275ec7530d9d3a16012801303b939ce0d981ee9ce30364001438186760e02737c0f7028539ae07180a08ce7107c14885990b8d000e00186729cc7199c32f4e47809e049a722c361205938f671e8c6b0b5a2ffa71ec5a90b4e2fe25dec4db08e123461d083b28ee723443b949bd81ca0ab23b6c8d10eda3722468c3a511a123fe1b0835f137912c65e1902f177909fe08384b083cf06a413f81e68ddf037c37748fb91f223fc1b088fa9c6f113c25b4e258a9621626ecc19d1ffd235646a81fb1bb123de7128e3711ee073c47f4e37839607344854e2591ba23bc0e888de9c1b087c1324df9860e37c633483329bdb16b429448198c0a143440c861a9bd30acc79e4ddb9f4a07a21dcc4b302c50ece1dc83ad07663c7a1dccf1307723c526a2c3b31a8937660fb8ed49baf042c09e48cb873e232a6e6c30302c536ee37f82ca9b23186c7cc82c691730e8c1d78dbe91370ec41dd8f14800b226c1d28004818f16bc0e882cb003b205429840059066001444d86670726018c06383b1076e007478946c384f21b0a44dc00510660e4c031805d0036031c6dd889b1b8a0ea46df86db1b2a007433788b91b2236d26ddc05d07260e741cb8dc10cce007600e8508818f0e4c0634dab9b8e0e5c6e14d9d872e36d26c8c1f50fcd35ae308862099c341143ef401d803a003c236836e800b001445e4cc78ba20b1a44dc06300c2226c77e48d1876e0eec78f40c7818e02dc21c400589ee0012105c6fb0da2082a465c3991b81230628785a70a55229e4658daa907b143429448178dee0b2a002c005102d20a602f805d02812076731816d1be1205e2498487114d03d60c880f4901f1bdc16246d783a216bc29840038016000c36b47d9860623021b3c3670e3e1a1a172c5af05c9)) (q (ReplayFast.packedGroup 6 0x7441fd82c490cb12fc26084cb04722aa455e914687f71bec3ab8a30845b106c11c8a3d0bfe19941818a9d045a219454f83fb0ba6175c57f835d16162b3e33285ff06062b3a585ca5d03a242ca57fcbd317d22b4626f8abd82b6288622790e709750fee2fc87790d7e1cc47bd874f144210a41ae83fb07b62af452e8afd14952a7e33285ff153d21962fc862b10ca1e3435f8f7f1ef61d3c510842906ba0ffc0458abd1496137c0908a57031605147f64abd94921b5a510ca3f21622c2a432cabd10ca445a116c5f906062e8c51084df0c56192c5d9822d02b6113c27884bb02423a7a54ec41b147a2b4454e835d0c5217e435f874f15fd2bf626f815b20b12b4611c841b0c5217e451e86bf0e9e2b445188d6b218628aa568c6290bf21afc3a78a31152d2a7631485f90d7e3dec3a78a31154a2c0c519d0b1146d28c688b90811ad5123626f9004883708e420d8a31091a2efa518c41b099217ec314848d147a2a745188afd0d7e3dec85781cb1381106e22d836d099217ec51e841b172612345194a9f86062b3c5684a3394662a7c51081d103b233da20dc4c9091a18a42fd86bf1ef61d3c20d836115ff29243dd4acf89b24012524c55d1ad5288657f8a331eb22a7a20dca2915ea42c454a42398606443c2ff8665060635ac2ae85710b6a192c25f84df09b208e462b841b156e29148af8c0e883717ec51e862908364594629862922c1106e5678a0f21d2262a11cc6650bfe16d432584bf1ad6157411c8c290c5628f45108abf0bfa29248b286bf08361d3c86442398c5628f42fd8239229a2b8211cc4450bf618ac3328d6b0aba28f48b1916504721cb47a1871509c240bc1858326847317ec7b88af104722e027b8c5fb1ee2289a8b2ca3d14823dc435f8b09139a3dec88451638c562ac456d91618bf60d8486850058b6a192a547c2b308964012510cb75151e28848afc5f91ee1426e0178390897317e484d422d89b2056c11684b8a18f18a48634437819610da8aec5b709c242d28adc42509e90cc63348330a2b3185432e4fc9883a3f228abcf7f09494556246915389022eb28a8c30b211d453e026818a88370f7c2fe86290f1a1d8c3bc87490c6a1bfc288841b0b0a16dc85a8e6909c20c2c2518f450bba08cc162514d8c6a1bfc5378a0122122cf28a5c02500521162887d12302b6443a8a4c48f09122ad28a3c4cb09922a92891c3172245451661584811891450e20e83eaa283133c5f950738c521cb2837c4cb17a930ee2db865a983b0acc7c44be5836a44920a6c0f102992f3e5f28bce89f30f7c1fd83fd09f208dc83784a2829b05347d68678982311147974c0d802a00a41b74c0b8c5618a46264bcf979e132c2608bcc979f2f3c2628c0c980718ac3148c10975f0acc30482ce973b0a6c1924773973a2ebc3b98c0a977744cc17a4b9d973a41cc5dd4b9d980630742458b9c97772eec2418c3a9817302c2438ba690cb137c09088651f1944fe2448a98a21f184418b911b1cd2109427a80bf221d44f67e4913b883a107c85a4a7b8c12181c53d51399326159c56f513789961304554513585ee0be40439132a25f021404382f890cb400c8974005800a2192899c2bb057a00aa898c0850106062a897d12f20860632897c18d01be04f2891c2f905ee021c2f69122a25b137c23b4f898bfa3e22895c317066544a6315862918b1449e26584c1160944961428228a21f067c88751238cd20c5c7be82f922430a4432e511f8c0e182458f511d8c72197288dc669062e197a5fbc78d1efe3cba51eca3d17ed44665fb85a917d5445e26f90fca22b04840c6510d88821774886511383960b12888c5590aae108c1c4510f819206947be510da11211d2885c1c71f8d075e0dc81d68f3b17f435f87371ef60614164824701161e72884c1cb215d441e38a8328a20b43e40ba4ca1811a3282881c23b0595430626684cb126542d633290b4a0670bfc819866921810fbe1a383ee901f3cd43bf85db101d17462e8888ca20316b43bc4f5983a23d6287fc4cb09822fa287ec12108ed43ee0858f54a1f317f435c86bd1ef618d42eb82c682df13340b750f78b5e307a87ac44b094543ce0e881cf12e9307e0e88c1ea1e307440e7897c959b2aac2628acca1df0bec17b828f045143b65f784c518953b8617c820f1dc10e8e1da83af07463c4a875c5f105e943a60e6909aa1cf135c227846f1eaa0d1c872c05106e1438e08587de945f28bc2458a52a1c3072c4f850dfa16e3de286ed0dd0996133449848ed89a623b286ecbef09a6254a484d0dd1556134c48450dd8996133448250db89ae113c029804f08e9307e2fe8f58949317f460f8f71149143667bd90aea193291c4b885a72191435e2258a428d031a0430d4f338b4e3ccc3dd50d58896302a619c4431865434e0e881cf12d92f9e26184cf17cd43467b187baa19f130c2678aa8a19b1d343944b9386c20d7c5c950c58dfe4312865c5fb1e7d432628781cf0a55431e2d58778a18b17441624be58986133c2648be4a18715747b8c1d121353c162f085e30aa908b63228f05045a107c7b850c1862e3bb285fc01503d542f60ae831f096e17ac32f475d8eba1df27eac50d0c0a3f5285dc2b30c1a19fa85cc1e51d8929fe3028a7e9f2f0c2c7cb50b7902a0b2a85ac6110cb542ce446852ea13b181484e50b183a2) (ReplayFast.packedGroup 6 0x45d628b86caa2e716641f551718e1245aa7f6c1491fd945be08987dea2db40cc25a516b856a0b8a8b4c2b9059d459e1cd8f18a2cb137c7bb4f639ec637b28b1c6f70c5a0ad433f872d097e44328b0c2b9061a0b3a70fc3011c3d38e6365821f21d51b2e2d98e3883cf06a436581e6a24319a48904b1d8b4e2c725d9c5a71765457e33787b68b9716642e547bb8b4e1eea706c3011c19441e3358fe2a05f1994817415989b205627e2c4d71f8942462fe90909bd317f46f45103875a00cc0344241a20608fe317823f0482441a881c72d0d7e1c547bd91030651455e15282a3019d453626286bea24f199c26a9126a05f184432d8297205d171630a85c50cb9451e0898fd89ea3199c7a8514380a20dba89bc65d0522283417c810502c544ae18d8319019d1eb633383190cba0a2c3d6512789d21412890c2ff22552fee5fd8c74a0bf025c82f5119810a022425d40df81be027a566d1371599443e183869aa1df113c2298168a1d30484281818304fe11c286fc4cb1309433e4c583df13092ade8678ab7098a2a9286cc1211ea92e760e58b9ca1af08cc19250d5810a021c17d50d18c7a0632845d08b044d431e04490c6988f069417b415982b2311a21bc0b9086d43260ce8168a18f0d1c01550c381de04ba859c28f045d0d4e1a983e8a12b0c2c849c6f9058941462fe9050a10f0a4c0f6438b88420e2a07ac47f01e92e765ce87171fad30ce8a184ba982b28846198c14a107055425b508183960822834c1cb1fad41760268798a0b30a540f6503f89be3ca4015811d08e138be2fe8e2e9f370afc3c74f7989ba420a07ec0fb01fa17d2797c4d909693ace1a38e7d883e0fa2722c0970311316606780971081311e22b84b698771374729431386263aca61cc5b309ba1f0a61bceab1e7a11541f54c1f851619725fbcac909162a825f6cc29090a311259fc42107ad2cb62b5897a9487290c24884851459290e521848b14552ca622284c314bd2c9600e82c4963b143c2c245618ac231ca563c5690ad6270a553c4c316552a3e60984c517a929c62b589ba94bf455c3c646eb8dd6092252dc6130cd63e6a52bca57098613145eb4a57982a133c5f642e586ba15b41724a5386c20d7c5c74a51888a435a510c44521a9283618e912105e9118626f8470845b08b42308c5e8e8f1d1c797446188c208b4446c489187d174615985d088c32cb4116c22d0be611843ffc4df1cf917462e884708f3b16143a384a6891b13145f8422d845a123463247318c5213145fb45d182163e2227cc5d10a551236287862908c2417461c822d89f21234244822d0ffe13043158a570b5e307c59244f98b4e1234244822d0ffe130431585f908c2137c27c84df0c560c0c0908f8d08e228e40a2844117ed13e62d385f903a21afc7bd874f05963de4085879c845b12342448a0d158e12343ff822d0a1e169c24484c10c5617e488b8357218e1afc55387310e921d3c27c852e845b1234116848915962ad23ffca2108c2123482e911914a218c452f903f09be074409090950a1e1ffc22085dd08ea0d5c4468f788fff17e43ff8b2a94a3294c2448a5094a7122484a8b1d0c52307a510c46120ba2b4a50ec4e118751e761ab8476891b39141168c59091a05143ce448d898218ac24e8c370bf2287424681d114b6112c5294a1d986e17642878a21188d1236260862b093a30dc2fc86bf21b212323cec22d1c8a3164260862b08c2137c61b85f906060bec107879d0a1e2ca40e88a1d151e296a3cecc3714e21e7459f4b2998b21304315822d186e17e435f8f7b165242bc50e4b298bf21afc7bd8b289c8b41640ad8e44a0b31184116905918b541760ad905986060bdc300844f1d8e195c5d1503f8c0e182458e4f599efe129a722c22d18b531661168ae2986f16bc2d38a7088c3118462f8c3708c2123c6114c3788c22cb61168c6e885b03742164b2995c642c45a04b1f8ad62672561d0931765288689485f914a6143c5108c5894a71afc3bc87550e923fb459644619652306c7228ac3186e18a42d38b1f08c207442428a5288c3117c23090de963f17e435f84851ef6294c8588b1e95872ca460d8ac3090a39161168c66965328f4594848f045a31d41168b29159613242fc86290a1e1afc7bd874f1c8a074452d8f59143939161168b291c8a42bc587503b86c22aca594c22d1e5630aa246cb3f143a2ca42468b2ca00b41742324f65a2ae1bd273dc36106be2e5261ccc3914c92b3e73d8750845b08b462f822d159e31923ffc2b30ffd2b3e1168acf14ca143c3148c398bf22ccc6278ad718720744159844b0c1e3d948574fb5939613144f44f718cca40bc20d84f48f3b0744159879c99ef137c67b47558566183c3aa4f598566183c8434cf79f6a17ac73e4c578aba1b5a5dfc3570a5d2ece28785869703073c5c04ba3a07e43ba5c9c62921a11bae375875a970342bc40a9068961718ac3148a5c95ff074455ec88d20d12aa6315862918ad2a7e315862918a12a761488e6894433cfc7f6486583ca1502246cfed0e92431a20dc6651cd2109481743fb883a13d211cc7470b0908b6116841b04720c0c2ff8665091a40ea116c41b047208b426584c115fe08b425f84cb083608e451e850f10ca0fec0ad8a21147a2c0c51b82b303a228c66b582c50aba21da1fdc4c109962f3c8938a3b0566)))) (q (q (ReplayFast.packedGroup 6 0x42fe2778378a15b00a41c45083871202f403b501ba17e01da2a4cf2b14050ba61748309087d15162a485449def0efc7124edf8612025c0c64ebb88e21ffc7e64b638c522d8a3aed09d0eba14348c649b9860226e271ac4d921053886225823896c718ac3168b629ab335646a4853f1a2900f623e803c9b43014c1b9402d81a600b26cfc049024d3186026860118c13626028812698c30d1c1b94ab98c02005480d49f78bfe18044fb8ab9090212245604ab993ee17fc6c48ab893ef17fc6cf8ab9090a31840e789f69b3f17fc3008481091243ca6c7c9db13fa12144f24d8d88460e426a6cd8d0a7214ec6a64d8d9a3214dc6874d8b890a2ea26c4c48515b135b62ff82d71a7935a66b48edf1dee07dc6de4d699ad207fc0fc8d8e9ad33aec1028da093733dbc0ce82f4913322644dc8d6d03f638d2082c10502c126e671081fd1ad1229e4538d9f1b1636244538d9f1b1636324c1c98321a626e26cfc8a7040608140fc8d9e9b1307f46c44e5d8b62091a719c5ad21590e861d083951b8538b607288db808e01da398c5a90e611a5634a88da9c4f020c043879484730f7c2d48239094538860ff82071c650cbe2d9832e9bd713343c843b38aba0e9c1d94de79c4e37ac0b68e5c9bcb379472b816d1c41362e0ff8207040a3ae26b1c16d1bcd207640e8e2c9abf020c0438d8b23ea357c1198d62a3eb08d411b8d8ca3e7030405f8001064147c604380851b593f7e04380851fbd36b617f82f891b7292446d4d8b9ac2362c11d8daca3a7185428b91d2a3df0ab4131420b84160b2215fc029004e0afa8f6c5a90c5217f422583df0eaa1d9c2c251698c5216a4269872c9703169c5c0506584d609b48329008a1ff18cc626c56b22d1123687f848d189947ae10f83011c1a47a613580e101390ade15b810d058d479e1b087baa3c3325c8f08d52a07740ec56051e58bce190c31f8087010643541348000a3c30e846a451df8bce190c01080870022020c86a8883000147162998574a2fb16b427c50f3984a073c4f050e18c1241148574ce3931a2b540e68a10807b2b24085803d027a338c80191c494c343cc8708a6099c7478467151798bb60b12671c6011811305e19a82d6807b477c01e8463182d33662ff857c982f190431b85ff0c02339466c83cb079214243b9403d807a18044ea8c05039e2ad201ecc1723be00f2077c04503ba06d40ec86430c7e160c7df8268807b17fc3008cd719ca333409b81d91f7a011465e8ce303ba015c07781a7036a333c03f91e519b61dcc1e58cd9007a45e419d917ca3cb190c31f83c50ee2160c1344c178c8218dc28491df0bfe33941e6857c9573180460b89d9039e2ae28d3c0e3234d3f6e7ed909ca3b316bc8ec51e39f4e14a26edc729035209cc6ed4add835209cc0f4495f8bfe2b74089895ea207143482940db81b6440a5c9c5a71725309e611855f184d0ffe2d683fea3c3044c4a551df93ce17fc624856b187d1e762d483df098a1e72840c5b30a2e1672432c60d10c93e4e7c99080a3bb145c2de859ca1570c347938325041e42aa8edc601061200d28ecc1d109f1475e388855aa3ab086c7b751d38b7a1552133c01504cd1c461498710a2d3073c27c4ef58b7a42d276ec425083a1a8a623c19f188d3b1630a85bd0aad366e0f29168914f3b144538d9a9d8b3b140fd81f71db93b1676282011de935de02a805700b635da6b7c1911add474632286470311473e0148021003600541818bbaa39b06cc36d51cb8c02135c3254ea7a16a3a9c73451c989aa13740b151858c8a192413440df89be4612020c04101bd2b3e26184450a1e0d846f683df159d471e028846ea0c7112c83143b98b66087c17c82f50be204141dc85a088eb137c23a51c58c8619040c340038822000a1b3c033067a0fd41b380d300d5470e2e384250cbd4706148822e9e1b18340f291608d073c9c18686829ddf3bbc76f8f0d03ea3bda777d1c1040607e477751c19d9e07f475d51bf8cd244ac32f51bd86ba37b2730c5fb09a21cb26f7ce6102da37ba8ddc1a307d6009c09851b9943246e4501499593fa26540e8897c94fb072c0e68adc943346ec8de89fa940b281453e81cb143128160e781cd140946f62af89fea377159c2b58c68a37331bc2b18c72a36f15b4637406f840e01ba8dac50901d246ce2818417087146c60dc86daa35f0c1c0c451ada082089a423c41d108d46ae24e8162a353410421f51a7882610e21a0c34108160dfa8cad1952345469605c80cb0871468e33784db0a0604f423891a183461a7a8cfc66f233b136c284519b804e004c1b8519985720b8a8cbc07f00fa37527cdc029004e3e6a8cac66f09b60f242845193808a07728c8c3090b663de2866c66b0a110a360dd828d1f5d16e686685b8a31f015c02c82d2a31b157c2a1426185a604bc02b8260a317135427484b6901f0a540f844f9901e173c27c480f901e186a8c4c05303bd04be16782d3032e04ba8c3c41d07d14616794846ea3070f9c25a5181857213340b8830d0d6a3f2c17150c780a6431a8bfc66b0c413e067c084a4a2a313848a883269ce309cc738517d8e5600328bdc1bf03dd1f2e043808304c61f2a439c40f10e545e6202847d10e54046073805d034a4042115c40b06820df2048c3b107ea02420e1c22b044e070c2cd4e3789ae38da8bbc0d900d5) (q (ReplayFast.packedGroup 6 0x478a007c0630532018402e800f003607746be87e69143229c3f340638fce22844218829018a02dc031806100be0ab416b88bd14b63bc446648bd890222f2778c1e51c9e11f477851598cce456200cc05f00ba00640078127824e04f2922d25310513d8e2d6850d1ec546de18683269b3b36746d951678a2e453e2de907a9e5b089417d4e3180a2453a2f3c5b3043e3ac417c85e70be2192c32786ca9beb113c7964df189e238da6e3d12b1be10e7e1cf8dc922ce3c7a671c6050c122692148c59b0b420a448d648d1851e49121cfc8d1073e371a3ddc5631e4903f630080fd08d61c4a1bac7bb06ea2c72530ca6119c505b66fa816d1c6138be0a48e2e88b3135426d8458a107420c00a9280958f46dc2b7cac7178215bc4fd51b7979646dc50152819f5e03341c4527fa0fe0c826efc07b0102377a2ddc4af083a0d4a17ec2fd02d1102620482770b7549f618082f4a4f70a6c539527780fe01ec0408e0694e3185c53843ff899e0d841ff40f580fa03d27e0c05b08223f0293ad27509e9115e22b9276a4f31374904527788aa00aa93ac6670cb9278e242848f13c529c65c18a71171110be204842ea4e7199c2815271a3fe107c365526f80960772476c4cb11d9451e8a38c229c833cac8a28c669af316b471741919cb206447204d6f9ade35e28b9c5b30a3e08742ce47958602087c3ca4dcd8bfa13440898dba85fb373417e495792ae24d42668bf29d9b107c8b94db7810e36da082c19d05de0412378c0d9040e1bc43574dfd9d9a37f411a8ed8a4db147428f92229ca30c5c17f82f480af015c02c8e509257134c267892aa4d7011c1b945918bde164425d4677882219da4d5c183031a136486445d58baa0b1a4d0c9a11356123c4ce52698c8a18e42844e0580fe01ec70252678cd20c5c86846eb8b5e0a6c0e686eaa4cb16bc2d68a40a4c7485c2ad4f8f9f1e0c9a786c7011e192a1e315862d150d49862fc8b929f171f7c7c5924c8e0f0c34383924ca4bf18246c84cc78bee331a92ec5bd0d45496e30285670c35496616b813e8df30c3415c86f9058d495e0418262a4ab009c00b8126a3332d4c2d68b6a9ecb05247b28fd89f033e048cc52538c2e0b5a712c3c11c4949467ba8d88a49f18b418687908ebb18143ae49578996134c4ab524d861a4662925c2b5157b073c55e504ba0961ae2924c22f04c5491e2ca84b4a48b17b42f385f323ed490e08091f482c3058425d52238236048c0154f7da25e3df21d0c51724450e7e1cf83a087730c041dc5063898a418a037c0d900dd10b6204842ca0bf0c1c82f4e6d89a239b20b8c4cd02e148a607492289f5319bc916466d8cda3ea27f1c66f1fc50a9e07482a69d8b145c7624fc388263f0a439c47910e5059e33381669d33135c74c519780f6465a920c0e30db944de26d8476a06340c42be50e9863a44da2c5c62b0b152af62d38abc8bab17ec2ea505b8c26416a57fc4dd21d116ae2d58afe8eab17f43aa4ed18b5e3b4214ec41105391b6606c86d89587169c561512385fe448a85ec4f3217948fe0ec81dd036a4612751c4b31d451c4e0278712a47b01341a38370a4770bc405c80bb2192422c07c8ede9c230a442cc8e109e273c4c1d2839d072e3702789cf1307620ea46e24f139e260edc6df523989b619ac27f4293852607c26cdc60d1b3502ae1ec80ab07ad48de26d8ff18d3e03dc2384c9d8cde13741838ff1193948d61b4846ea467131c0a48a5ea46313742844fa98c263ea2917c50d10c948b626d8502a45714241e4813ca453106421e52278c7618e42d0859f0bde193425a4f319e62033c27991be9e6313c42df907e849302342698f31049148960e581cd15b5488e2de86a30b4616cc67e52218bf217ec5cf521f8a2e146c1174fd180fe3f4285bc2bf005d1d1e85b8fe88b0b0f7c3a385849f1f3e3c167521d8c123f762fb8fdca437073c295c5fd0e6e18d43ab86ff0a5545e62d781d10ea61bdc295d1790a55486626f818d03060c0c877460b9cf62e941ae8bd48bbf143430585de964b0ad459248ff8a9a203a0b3c61509da170c32d416182c2059c0cf84b486b723fc1ad89cca42f00bc1c449c1852600224dfca9506c22a5a1adc9bf11fe0d6c4e048ff91fe26fa3fec66f0ff9485630a865e8137026c32f52139e960f44908c41307d13ede0658fb6a41f062402481869d671afc2e985289d2b03e40b1479b80921e6a71ac04901391596017838c8ac33acc2d044b1896215842b4856518d115862b08c6e89d713ac71a4d81839e481c1654d7da41e35f46c081f71d2935f610081f51af9483e7438d7b03f63a0a906c2f104fd1bae375852aa41716cc10f830104d53d162fe8f449bdb0d846f64f358ba63cd2904c309030d481e40a852c9d7b3af44604dcd9b9a0bd2902cbeb0b5a314a751c19f07f5327633783070665326e64d8c9d1d451b1e12186c70589480e7b09108a40315a429851ff8b66087c2d040358606180401a4b298c5617ec59450d1860e0cd281ac63b21a13e660ce8182896312c47cc8bcaa0370384126903486ef0ddc1e84fd381ca406a364c405072a1b2277bc3451ded21fe0748fd281eb103c07a4229845e21fc11451fd8caa165c2fa51fb8cb617a42cd51f983f645da7e9c28b1fa501a606c8068a3ef410411751f5834204c28c6c07501d543ce02e80e5019d) (ReplayFast.packedGroup 6 0x1462c45b9800a44ca29ec0052269125e002900888af00148144431800a3a721bac0052025033e00280ce86730014218402b800a00aa15cc0051e510a0e2d7837481672e940598bc10c162eb44968aa10226134422184650e761bfc3ef8b0081670ce405982831782182c55082b9232228d458090b10df635ac3ab8c5685732e545e382b9176a13a479e913b186d0f7607b86ca871716b45ca437583a237321aac6670a110d4e002915f10fe2222059c0b3174a057419cd15317710b7e0e7850d056642ec83642dd845e4704147865c84fb20dc7ee40b3972a2ed45e080b304fa2e9415cca49057109f613e8bc685730d841ef8acf22ba0dd2059cb95174a09f471e922100ae2d2c5e08bb5178e2f2c28783df088a0d842678b930e62407c30c80b284fb2e545d28bb5088a2f045a5827d05ba0b7c91082b885bf18442ff8ef50a2e09fc0cf90250be909f613e85e50bd617bc2f982dd0cca0b7c19c8ef50b7a49741d08497005e108482d433991860b7616e857d05d3474c7628f4b07410b7616e8b9485bf17ac1a985bb0d6109f613e864505be0ba428b925d1e96115a174cb95174a0e2c16fc27d0c8218ec32282df0c2a145c2de925d0cba3d2c8eb42df972a12c413e82e905be2e845d38605097e0ce216fc57309620db45e083611cfe2ed45a58bcb029224b424784dd177109f613e8f4b05be44ec1f4835508ae0f745ca44578bfe18442de90970e2239a21eecba507172ed4910844516960ae45e042df972a09f47a582dd0afa474a16ecbb5098a12c4174805714520a0e5e58485175909f6141827d05b6230a15ccbc50a1a015c6b5855d160237b415c860d1f4d09f61418b9505b60db413e8bb485b7145c2de85a284fb1314174922100ae12c42b98bc1145215fc02b844506c23c2c22b8e7f1e2e0f7416d82dd05be3c4432c85a31e3a142c28e827d23c60e2c78a853d0b720d0216dcb4d090a2d1a141c20f05060b6c2ff86650c2239a484790410b82163c27082270c960c245ca8bb512560ba4910892d0bce015c222923316950b6e16d8b97171612145c642db85062ed416d86150b7a447492e42db898a0ba41b6922100ae12c42b98bc105b628a65d38ba10d6718147ee42db888a0d847888e7f00ae2d2c5e58bc505b6181428691e28673015c7ee4283841e0a0c5ca8bb505d20ce22f3cb451c5e2a5a19cc4d3169638bc55042f381c610e2141c28f050618fc2d991ad0c2a18447a6865700ae0bcc5c78b8b14522e4454a8af5098643da179cbb509620db402b84c505e6115c19c8b9f145643dc57b433986c20ce222bcf1b1e2e127c73f4339975212145e142f395460bae54b848515310a0e147836d0506089c0e181c10cb216f48fe85ff05e50a0e10e82eb0bfe199414142eb86da0bac2f1859b0cb216f4179c4b10ae6353c6658d571a8e127c5d88a5317350bae10e830b041e0a0c3338bcf172a488402b8aa105d21e347e586b3168a2d242478b4c85d316b45e042838c960ba4496427b8602179a11bc21f21d647fa02bcdb902ba015c5dc91531749088e18188ae83bf001422b91830055057626a8d9880af36e402b8f54825b03dc2fa40579b7233a402b8e4f000a184433284d7089e1884830860124da439c2fa84bb05de3aac73440f7800a04b202bcdb900ae028e26b8d9880af36e426b844f01462edc02b84ba814700146dc9061175649b426b844f19d2191c5db84bb05d6168202bc0051b7241845d5926d024633a40ae815b089e18043148bb71d3247fc27882230bea0aec17782f301ee489c2d184351d6e16f405181df096215cc06781ed198a35546818d25195a350c6a880d100ae065c20181ab04f608dc7e84223800a36e45db8e9909e24184936812319d205740af86310bda185432b865301ee0e3c17a859b044608940f987971e9a12c4067802b1ab6345c6a18cc51a96034419c8283032e14fc7e04bb7a1ce36e25d5c62917922edc2448baa9dcb16f48ba4ec189d2405275bc31d0b821972755c5bd0aed393e3148bc69b7318ac5da4da9a23617ac26a916c9b4f16f43e44d9989d249ca6cbc5b30c9533a63168b4a91af00147818eab0436115a466c5170b7a167431c87c8918f131c52f48c38aee35aa458c62b1e8120a61788164892f145c2d985a319fa425a002c005092e0b5441447e78566042c6c84497892e1f9a44bc5ad003522263378307066d221e2d48eb690f707d464348439b5236640fa8db8892f125c42148338c563f7240fc4d31fb920266cb8ec11de608046d347d58c021f1626d8e52892f20cc08588d7092e1dfc37b87df103d125e304861b0ad6231a062c4d71dc902de0fb8e4e80c712741f44061861a435c793405d830e3cdc0c1400f8aea229a002c00f0009006e315914c801f221c00740198566497a007c0c5016e018402e82ad00c6003c00c88c700360d5c7e287c50fce21ec40f88b109a616b4315921a80bf0acc3158f888037231c414805f00ba04f408582d711261f9c40f88cd0a1a3602007d2450036003c06280b700c233a4404889711260ab43ea8889092e230a674c05d00be22f6090813c914348643ff401b90520b5c449801b118d224e2b88d6a80370a64007884300c2017400d80638aba228200dc5f900c2224c3f3881f119a21ec88b87ff039e0794159860d0a1a16b41ab844119d2))) (q (q (ReplayFast.packedGroup 6 0x12145934e39965e133448e4e2f91de134c4e64e239612134c48e4e21897a38845fc44bd856617dc2b58a0111e6274428784d309793886269895c9be32ce42b589a8897b12f42e84dcd9b7215ac6e3c9f50912279a1d9c3b31665371620b841924fd36fe71e84db0bee2fe461f8c6b18a6112c1ef88b109c249ca6dcc88d18bd36de6118485187d36a68a48ad6988b181c3048b2097c32f842d48c44962337d47b74aeb85662baa4a0cb1117aa134c4a04d9986d6013c23b4d8d8572362e238923514a506860d181a10cbd358e3048605166d356e1eb83d9070a0dca623d0a518b92f9e2f98c46978f042c92c4b239c46358c72c4b178c5a18a44d949e397ce2f442628c0e927b278c49e4a7f8c1229fa583c605164524f65e3893c93972cc42478b169237246c26684d3160d23b647689cb099a23924f1c4d1099e24c2189c2ff0625246e48984cb123525568608954939f0e1c27a49c5938a13444f148f1939e134c4784d579576121456245d58566044c1b085d48c4739ac3114b1f963e2c52591c6070c122c8a674c4d50bd233a26aac1611ea9084610881491c2935462638c529a97352c49a84c512a1352e26984c717d5041627481049197122c4f34105820a398a1d9c489164d0eae1d988cb1b7e0eac6e24b0589a6131c5824d43929a13144984b5196ca132c5a84d258c8e49a482e869a9a2f133c5864b1189a2133c49a4b03962213145814c05891612446024d038c5a18a450f4ce98bde13a49238ec0948b133c2628a449997363466e865a998b1ac418283348097012c027818c995b2dcc2d88a26993b13743378f76899313248378c1a899313248a049478572251a62cc4cf17d5315e4ef8c37890a279a4e2c9c509a6239a4f1c4cf11c9064e05d81928a37278c28d4bc19782277a4a3ca53177924ee4a3893a8c47188c02083d88c170da43054c35898a143c7104bc989aa192a5e3c4d317a12e863168ba0978b0c1c88a4bc39c6e10740b04155860e13640aa809fa41e027c8d74141827e0504021908c82c3113c26b816101f212ea43cc30710f12f0626484cf13952eee026818c977318042fa4bb78c02113c2fa451b93aa12244ec45198a3617bc28c8a5308e109a6132926f04d12ed68e384709767105490b48a182422282124c5b104912ec62638f64975704e41ec4ba98cce270c5d3c3390a112e96277833889cf199c26e835513860ce21f2c4e7096a457c1f083e5213d2e863148b68973f30d46114b9b860238e25cbc2b322152e56085847486270c4c3984b93898611148028fd89723362c5cf4b8f8cde434257ec66f066d29263e98a491fc52a86279908f033a38da516c60122c9270e2778502925b0c0c57e480d901a12a21c5d1c30cb902ce3a887631765015e51680b300ae2e444964057971e35ac2ae805717822a844e1838b24352e3e51680b3125a2e3c5c8c4cd098e2ee40518bb4971f2f2c5e08ac700ae20dc1c58fdc971b0ae42384b49a4ce0c5c8f88b8d235e2a660a986b0945b28b45a483070166137c30086690c962e3c2da91151532499a5c7cb49145a0c1c05984df0c0219a43259115171b09749334b8b89be06325a6d1f30c312d2e27785c70cc12d260598a2d16920c1c26f86010cd2192c2da8121060e137c30086690c9606345a585eb0bd211d4133804d247a410c15780bb21a2089c32a85a29697137c18381870cd22d34227845316952d3626f8307031a44c4300847504ce466c02680f7003d2d26059812116912d2e864827f0cbd2d2651683070166137c30086690c9648240c6825d066a0c6c580d0ef0ffd2bde0b491ae8bcf13b427783190bcd28d627786b0945b02cc5168af70cca2d2401a85a500ae2f045dc8b950bf2132c5a58a3516021afc7bd90b115412d2e5a48bb9016628b457b8665172a132c5e085f9175a00d42d280570b662f1c550850f0d7e1ffc58084410ea92d2651680b315ee0c0c26f80a317822eb45da927309c22e545508b49178e464457e4b498896015c28790630e8a1d545804b45a262033c806835495ef02cc516830315ee2bf45dc8bcb09122eb257ec12109be199c0c6850920ba44b257bcbcb01662eb4517848917712a6e26f815b15fa37c413d8e9e945f048426f86670a06142476f84ed087128b605984df145a1ffc09091171ad611441ab855d145e28d45a58bc1154216bc0e88b24945f0c2454d827f145d2a6e3088665211e2bdc04d4a2d958e2d240598bc10ffe09fc5e58b450166137c0908451225a28b41848a2f9c620dc2516ca9b23b228bc2448a2c953744fc54d4b49816604845c585eb169211445a6912c97171ffc0594b4d809a0dc25a4d03501363e6432f4b47a046099215fc2bf242d2d16059866715e92bfe2f785f324c51ede3db80cf01c61a6a57bc19d030d2bd626f8aff0ffe048489685090a06013413f805c959f0c5c334911b22b61972551c5ed1ca12a66334901b01c2394415585ed1d6d0dd67f1835509de0dd23ddc4e91b510d5626e83548da7181c7ee40fd839a3afc14d875b0da61eea002c00501f92a5e0028db6952b00146e34713800a1c4a529c005244529260028c9c945700147984a29800a3eea495c005218d21fe002887e911300148df473b800a3a9a06fc00501bd1cc60028bba8d6300148ab4619800a44aa189c0050625182e002903e8bcf) (ReplayFast.packedGroup 6 0x24062148c00841b1b3c10644bd897a2a3a47ecb75090a2de247cc8f909a6131447e48f991f2131c51d47d98fb2134c26289248fb32d3c26389228d0325740a48c528a53113c34083470975113626384c5125d023e619894e80c3018459e8061011e2ce21d9caa716050cfe14a865c811f023c1d9806100ba113468b833e889b185c730844d0c0e05745828916889b18cc2fb861b1e661e041ab8fc512250ece03083b284fb2b942478ae6811f01843148f6500ba09f2030c609170e017430d877f0dee11340478ae1056643846c8810b127601843ec895b22de308426d8f5508ee2a7c6288357098e28f429447d9856601743048d910216186c3bf86f70bee4764480916f1496136c7aa8bbd08ee2974585844106ae131c3ba85230a51018603082b300ba18246c8810b0c361dfc37b87810fb2299c02e85f723b228fc52e8a3d00350186304805d0c361dfc37b87090efa1c043c3871b00c124ee047844d15c22e1c51e899f045a24ea4cfca3d00ba4384304861b0f0e1c6c3bf87090dee2da402e8a63147e340c7a049558c36253e3bf87810ea63aca49fc0870106413a499c62d24391136226808f1266182402e861b0efe1bdc5708bd30fbe1d4c3c0893f22de3dda49fce7f00ba256c49f84630b5a3aca499c9550c12017430d877f0dee023c57087df0216113426d8f5508ee0d5c304805d0c361dfc3a987810bee24cc5f48e3d00ba267c29449339266256c44b894e97bf160c1364bd3926645bc5e9499f9d662a7a4aac44d011e38f449dc60900ba186c3bf86f715c2255449d916f180d25564aa8bf109122f7a4aac99f09a625524cfc60900ba186c3bf86f715c21f7c0858f550c12017430d921d0f0217dc00d8c2f0912302a3b2c5d908c911364cf860900ba186c3bf808f0dee11343b2499f933e023c83b499f811e267c603cc190912301a54dc62d1fb9267e047899f1c7a0484304805d0c361dfc3a98781243a2a6c6258eb295372e8454d8a9e98970d5c88b4b87811e2e1a602c087010609aa5f7c74f23cd2ad651e8fdc92a7312c263895285d70bac248848b15692f6e249848b17b50d462c1835104d91c868fa86c18ed6197a047c05d0d82023c6ab86090c52169c7998abf08be3f72047c6090c361dfc37b8617011e1f7c5cf810b0e422fbc8b790a097df182430d877f0c5240b47104b91980a2e42360c60900ba186c3bf85f717de3cd471b86c10c12017430d877f0dee18a43ef810b1eaa174471e8fdc9c6f01745f78f350c1218a42d38f33011e0d5c7e28e369e6b185c7304bef80ba2fbc304805d0242137c23b83571e6636e2787cf550ba1398609087209c6f4874168c90f098e2b4a095c31102560b425f7c6090c361dfc5f7808f121238da5f7c5f710de1b0479a8bef09122f7271bc6290b4e4872619c3570189041630a81050be92916269921c943f18a428791e2936718f41818af48ecb185c390c4dd24b2400c0c381830c7a140c28481a31e6e004c0984681889e30cc71b444da1c62b8219fcb1514f243fc4ce41198c1218a47ee40f3948a28da047c6090c361dfc37b87df21c200ec3be87010566463c3b286290bee169c2878f0f1e6607240478e61243a1dd415b8f35098e0cfc33c800d089a1c842458364811f00ec30d877f0eca18a42fb850f1e1e3ccc0e4877501e60cfc047811880c342bc02e80610d02442450f406192f201844d94a6793f244245334f77984227745d7c1cf215d1a0630490af0d0207d45d74f6f85362962503d0d3130607345034b69a1622da2556c90924391b0648591691559075636081d49ecb16a45864f4189964872489cb051226006c48c4ad589122b5279ec38d069e11ba01cc0d300713cd62fe91689387199c4e14f31860e061a5a6c3171699235e12288d69e530c14722442f81ba10ba785c5cd1e1504162f681049e3b19bc9184829833a20a278dc4dd219908de18082368b2319142c84ddf80fa377a468c2ed11a13c5e2fe91629e2317f47ed42418bfa090272fc6291cbd15862b0859c9d6717e475941e780b2079a048c0c921d100e601c80908b0b16a42c245df8bf2177a785c62f1e693aee8778eba8473131411c4e718b6647aa140c41d2375000e1408002978707ec738432b8c5a0caa398d12f0e612da60308b68943f0c3450f493b9276123c8534aff8bd62bfa0b0c16107d6032c7e68bc2820b17cc082918a8f1f1e3c781c05106e52a562e18a949de701747ee4e21984639844ae494d898213344a64be9898e134c5f44dcda18225542698bf09b7f028c5b145298bee1afc7ee874f0b9e181c30485291641354618b838a9a87137488780f9235d31666a1911698af048426f92088adf437c4c641558172055202ec05d1b9912f62618c5880bb15bc30b84bd09ba315c88b812106d6350c92c90031fe201740d183789a87048433792310792468a4cfcc6509962ffa318c609133d12f67fb84bd18ae373426d88371be218c43198e208ba335446a144bd9b9a315c26d8df11de620dc71e84bd0ba2113c6df4ef382ba2aa2778c66f0a11315e6db856b18ad3aae334831724293a9e3148c6a97db18a45f64e9d9672157c59d4907920e239426288ea920f134c26389c889a3134448384cf1209134626884d3154939fe73f893f099e24ca73fc4d109a62f4a0cdc19b157d3966242894a9c9f)) (q (ReplayFast.packedGroup 6 0x2b9a40fc8b91066000440f8a0f23b225ac4bb896f11ba18b42698f10941f207c4cbc8b9189a000240fc8b91066265c6718981130a237c316881e932f185c2ba800114260734749491b85660ad44cb483380020c5c3dd88b91f4e3ddc583891b1066476447c8973a3b23f74315897290670b44419898a9237185c00783171f4e3ddc14385750002246c4f5c1cf1d25246e5098a8115be489485c45d195ce3f740e6862b141d000600085d0913730646ff89b08ba331144fd8adb1172246c534400195b6000451e86691f4e2e8444d85d113d62e8451e8fb516d5174649e85d10c0204127dad21d140a0caa44dcd63113638bc7ee489b913636da7d3c2ff062e1eec891800f1ff6058c0128013004e44943984f9989d23ea2007c31705fe19a419a40019172003c00089b11c5e37fe31689eb9fba181c4f2400195b6003c6db84db0c02185c3348001113617146d3810509de0ba45d3857c9137136c30b857514d22fe44ae81cb011a226c6ff400f91720c5c3dd85d11eee358c007883313d5003e18b8f770c2e36dc00791209eef16f48ac4b5996b212145ae4f1786ae3c5a7b2c1cf065513ae3e984dd07ca13aa5b4c21f1ce236d45b48013002e03147b185f113723ac27b1d1ff24e20fa27adc4d311e53d068cc914712b93ce63008f3893e727cc24789dc9533087c11b8dad1736107c54c4f398b661f0a573cf0b15ce3f7264ecfc519392cb65968a68902b205436b4f3786c22ac279ac3610a61125e87f84d0801f136c8cf8f19092e0cb4149800e9e330f2478ac13908ed125e73f8fa9233e105c26d866f05fe47c419a91b501d23fec24b8dad05ea37d415d8d8a9cff04845248e7f234535a61498d689d673acc77788a7008204e443c4eb3851a07bc4078293002a00948688639011139fe0208139221d3986219918c9c6f0c1c4574e2b83963b3a496c667125a2bd25ddc11f1775245e48b85089c4f135c0af85289aab23546d28d9482c335547aa8fc5068e05826a1c4df024a06325e2c4df1789027e26e8307013d2bde26e8d4315ed3886183812112b537ee4fa84cb13a12f0651e8b1717823f7264ecdfb15a6006c55847e78fce3d52551c3090306093419a47ad993a38843e984dd24ce2ea43d682851545388626e866f236a499a516c669145937ee50985b1156111ee381847a9bdf29ec7ee4a859c522a126f6d16915c1246e30d877f0dee4424889891b0bae3f726e4c0c513d9158610f85609b8713bc0674dc18c9209b26dace71009a482a6d1c21d0ac123366d18a02837f452c0df40c1816a03041568e26844f021c04180b5018247ba0e1c5ef0b7a0ba42dd857d19fa089c08b907b044218e47a581c2815f0f5405743a386da15e41d180568b7723342dd82da9b57064c0a5489b9cd6142242ccf5b10b2167a057c057113602bc1d7805692fb0fe41f98dfa91eb23d44e9808d12f9369646a8da503ea36d26d1d27b1711366e2ae8ec5143102ce05988c0937326e40b14d579e9648441cfc39f07a6015a1c3c5c10b7e033a08bc6150b7a369c32e8387022d27264e48fb4855f13b42f48657171e406c15780172055273e30a87c90cba15540d289ce9a2f145c2d986150b7a2b9492e8f4b0ab530ce61989fa9a07073425c47058e0a006a16ed04105b9171633483190b89272e4e58fdc927333a46cd893899d32ff42d68c6895cb16f4146908115c924e66258b38926f19a430a85b30b7a49746d3865d083a0c6c27a4105889e33a408246319a0624dc22589388743181c31843878b7a145c1c3841d074241ea5eac5ad17a9340e2228443128931461b08f62989716b45864c338b5a274223dc47b05a530be2d785b117b930664bd85b113a1272626084cb13912d56098813c969f186c7ee877f0c56174c3168a3b0ea62d546f68b4e970f0ae45de4a63879e0f542098a62969719a406480cb06362d2a4a9cb8714e525364a6895297cb199c2de90811b4e456410c8be4967f2cfc055492f925e3002605c3df0b15250e5278bd7011a250a603cdef1c550cfe0f69087067d2fce1ab8fce97d31e6c2844be589de0c820f0cf3903c21972553c36124c1077e26c85eb223217a461d84e91e5e077c2c981c4844f089c21f80c9019a170493a86628b1f163c5534bd38b3a167c28e83e897a305940ce819f0cbd2e1e2d88c0096f30f8c5bac5bf0b352da6738804924152d8662f85ad17e52c2e32991870b352c161ea889b00ad2c0e1ab883c95cf173c51f4ae58a2e16f430a8cfd119a16744e0911c9397181430489ca954f46a432e4a9f8bf2440a275c4eb019d2a3e17a819d05f50f9e0ad84d908aa0f9c25d4a6381ce10ea523ca6318dd0e8e1d18a8f1e320e7478a4a37948e16b42d78a36951f0ea41cb8f1e94cf032c7374a638b5a300252ed1e904c9291e52385b117a1292e6138c2a947f17e484c4a3b8c5618b45b0499f97e6123c5ea492f86c230aa45cd26514d216c45fc43bb84c609b42d991f6876b0db449743af933e0eec1d783b51b81226e44d88b91249267e4cf83b1075237224cfcdc3076e3c624add03513560cd2001c1f700051f0e26d87c2927736941cb8da281eb09cc07a40898b3a167c04480f6925f0e7c02b41eb83d63ec419a43ab84962f921cfc3ab073d249644d8daa92470ec41d2850704023b8a48bc4170a05244e3c490372169) (ReplayFast.packedGroup 6 0x16f42e08575101e055418b82e9169a0abc19681c3114e2724671858e83870c5c18d8307008204e403a80e7178a06340c189ab07461914845802710b105560ac85bd0b82023c20380010cd243448238ffb10fe0aac0708bc51e3a0554671861b0efe25ec4fd9179132505565e788b9038622e456d8a7f0ba1023e0ac8407000219a426c808f0b6a28b40aa830b0cb2140c2d141558cd216d471b91df145a0554868887f224e146c45c8da9038731345cf408f880e000426c81590cd2185c2de85c103860c2c18b86590a06077c45c8ce3011e246c30d8d910efe042c3848f3112f605148bc82e31361077e2ba8eb3065a077a0e1c5bd0c2e15d42e085bf02aa19a4868904710fe0aac87980e1224e2f14055877282b3101c0008159038616d45168331062e15bc247cbcf091e226c2d5c5b5145a2f3c5b188b9080e16ac304827d1f6a36a22d5cbcf11722d3a2b7c407000205640e185b506620c5c18d8af7013e0d52198c3070cd2434432e8ffb200e178461d8330855f22e430b857503be34fc4e48ce31fb9070e30b840700020564157856f0cae0ba418b8319063622e433484f5200e371420e842103862c1c2d589c90b1f023c4b9889a8387070c2c745ab8cd20c1c19b83170aea0a4c453804102722f144d583a30f420f3a2b7c617080e00040ac82af05d219a46d3907f0c0615ba0efc2930aea077c7ce8eee8adf185c2ba8317061622e42038001060e15bc2d589c912e6023a2d5c40700020c1c18583170ade27ac20388b9159a17422b7c8b915b628ec2b742e9862e47cc18c831b15ee010404f915f1cfe139c2be82e90f120ed204fc0e30f32027c00990c8855f0c1c33490d10cba19847fd90070bc213d43d68af7055e30ea0acc407000219a40ac85b5145a38dc2f08ec10cba0c2c2d1c51b11721eec6268da88b1f497416d863f0b1d077e2ba8d6882b3101c000815903be168c45c90d91b52313428d408f811e18b44c045a3862e0c2c2038adb188a186c3bf86f70e122ba408584d9060e061c0a2916b16d5077e30b84070002056433490d1200e3574334865d0c2a15d42f486611bf2077c09c8121167e1e241d141df89b20c1c43c818720363a8c2d1415989b2055418386690fa613a47608da70cc205642f585ed0bc20a4c18c83e503be047c3db448f979e123c51e87d9123624cc2d589f28fb328f4626448f95c220cc5e78d03131a123c4c347bb845a28f41838c451742194c2b7c7bb028a3e345cf408f8ade023a3ddc61b1fba1dfc8b88b508ca72b5456244078cd2185c02e91b91b3618542de8517051a19742dd859d0c7e1c42000c001080e194c4768c330f761f6440f862d13691f66619899311da0c14334831711f21f644d38629103f0e847ee47d9986623b4304861b0efe1f643048ce1243a253c085862b0c520d5c6e447d991da17dc83989f28f7723b44f889a3091e48744ed862d0c5226c45b489f88ca7000420386530f76073c78590ff0fb2312c29547d98002101c32987bb039e43823ddca810002101c32987d90f762a243518aac8fb31eec00084070ca60c143348a7b0b661a8c48485f70c361dfc3ec8a8523962a1c7ee47d9891e24245558361129d1eee3348001060a0c5c47c8e3d080e194c6268001080e19a4182831711f22b8431489091c7a37ba329d0dd0ca61eec71e8ba10fb11eee1828653173e437433485b3239628ec3dd87d9988a3f723ddc88d16c1194e1828669062e23e471e90dd1672046463544078002101c619865313261eec40f8b1712723e641d0861b1fba1dfc3be87d911e2143c78b8f32927317dc4e2921d0d7e2cf44cd8bef1339207e61986530f760c1433485b31e7227141d08617169e24e42748da70ae91eee4c983050cd20c5c8f887bb11f225dc2db89ef135227444f38a010a1e47b2329cc33131e38bc4d189750c122a6c4d84407927a101c32988370c361dfc0e786f71fae46646264653927a1a8c203865315122b8440f8f9914f60b447ee496b9c522a0a40fc497103e182453b8aa714f1207e3518fdc8ca7185c49e86a30ca6101c00083050cd216cc79c85bd092e15d453d89388d4716b455846538002101c53d893d0ca638f45448ae11e660d5c7ee84971f8a0b42329c65306160c1433485b31e7245cc7d8881f0c2a1a8c28b914f1d823d2a40fc49714f6186c3be87010c2e15d440f89399fba2d3c63e8bc8903f24e48cc4653a2b2030c4bb440780020c143348317001e23e4151881f12d6470c203865306f125ae18b91f112d524f60008adb12ea311430d877f0dee2ba4085893d1e7238f45d08f0f1fb924f637b85f7127a3d047148b5892ef0c14334866109da13bc358833492eb0c143348317001e47c43dd881f0b6e23e45fc8b39187e314c63591ed0a2231a44b5c167146a3aaa47cc21f07723bb240fc31723e219a45cd91590cc22d2c27686b08d6747644bd408f8d662642000c001103e22e447c8c4d11da47644ba89690c123384247861b12e6042c047897091f3264c4848a1311bb073457348339422123c505481f800220cc45c881f11ba265c4b58601020a476447c893292d727148ec893392d624cc4b448dd917220cc46e898112fe261446f862d1489237640f8615117220cc00086691426073446e8601020a2b4c5e88a8b1562243c04681491ba239ac8cf48dd89a2))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc15b8653058204442448b6085832c842448b2e856f2d942448b5c855f0034622861b0f0e1c6c59c91b72331028e0fc800103aa01840b8800d09b6000430b82df1672466405189c30d023fc45e38f8a85470dac23b41f9801a36da0eac001001a2e0a0a3c00d0032388c15141118df204441598609061a1c1c7c88f8f2126051c86181a903f2075435441e7801a25720e9c36108c905c65b488b8821b387c7cb8e0c80b70234313400d801a043487f805b15610436086805b001a15ac000806103a6182430d877f0f0e1bdc38d8baf03ce0abc9058e0d01c20a64807817106490abe2b58a09055623720f3c5f705be25aa0e9ca77189631320e4c49d1e95043602d800d00022bb4304856b151a41145d7405b801a16b4626805b092e24241688601020a113c1578bf31731016e2d6800d0ad60d341b0835715ce313400080610c2e0b5c0868609243a186c69f857500b60cc40a8cee517c904360008061140a29e45b48a750c5a37ba006c9d100020184006855d0abe15a47ad8ff711e626a402b89ff02a216f46cd8b2d051a4202006c1e7001a271426984c511c223ac30487e6801b079c2d682b709f207240e991d90002185c16b8061069a0a8c1ab836106ba0d64292810b05820ba40068609243a186c315862d18f61df4380918f021a0c3c062913713d10c3e4d789d913ae25c433384d50b663a02006c10b03a647640008061133a25a4062913716d2345c00689a485d3239c47080c5243a18ac47542b78002079c03089990002238c26985ad23b2487419c896d0c5a26dc5b489ac83cf079c26988de83cf16b41a6835706c225fc4c3921d0c563f144c5417186162e6a0a8c23121ee188c174410d8c12186c3c3871b0efe1bdc35b82b71fc21e4c193867b0cf20c4418786f31f5a054433e817080b718ac6d48fc515a5003608581c923b200040308605213a3c443bf87850f0e18ac35b87610e360cb41d0810d0f260c9c0f3875d0a82016c208800d0e5612241be43a1922a031448c432d8c5a18ac50b8b1316d20cb21bac2cb058a042c2ed8bbf226d0b3e41b855d0b5a01842fb819b06ea2c7c15985bd1eee18547628ec10616078c6098705059d0dd672c83391c9d0d4e300810512a10d362fb89550b9e1734829405fa26e3f14085805f18a90ce626985ad0ba90cc63c085f7193a2afa197c35d16490cb65af80c516ad0ba60e88ca085c716b44cf42df8d462b6a157caaf09a62432155c5af0b5a2822151ccc70b9a175c6c8427d8ac648ba12ec4d70a51091628e8b78847f130422641df89ba2d120e1c5fd20e1060631588c680cf18ac03341598bf2478a084c0b5198903e63228b4881ef131c40640c38bf60ffa057c633047d027e2fe82de811f48ec4144001880e0004047809f015e03dc15280c30b7a170c15740c38cd2101c0008307011e027c18b80f70c2e02bc08480f9065a0a9432c831b01860e1c1a9818082130cb41528659060e091454a81de81ef027c0578659011e101c0008669112203dc2e1861920be070c32285031e5503de04f80af0cb2101c0008655011e185c448831701ee0424444841922be0c6c1518f2a81ef15d432c831909b205642e3841f0832108c7978e9908aa0c1c07b83b507a62eec1b940f7a4d60f3c1d140af880e0004183808f013e0c5c05780f70cd203e412e810906361f2415582af02ce38f45e7827d169d0abe18b831b060e1864042808323a24192155c5b3065e3b74358425d880e027c07b832d0c2e077a07cc4df23b6097407c8188830338f420386170aea34fc5e789ca81ef101c000808f013e0c5c18d82a3080e00040478891013e0c5c05781090c32060407b81671c7a2f3c155827d8c120e8453d8c451eca09f2155c4070002023c448809f062e02bc08486190302059c5e780f71c7a2d3a0c0c09f062e101c000808f06360604151c4df1d76315a0c0c09f080e000404780af01ee38f44488317021218640c08bcf160e2d3a0c0c4ed1fc503de30b8891062e042430c80f7054624dc2ba4109860e417c04b864523a203e60c680f9219103de18388910cd216cc82f8a2d04da186404c82ab083a10842cd85ef0be2178c28e80f71ed60dcc0be8181066e042409b8b04855702642d98a2d22e60c1c448866920fe47ec2f585ed0bc20f8c7b5802b06e605f40c083371aae04dc08442a3987213b42f0907e815f027c047840700020c1c334861709b202bc15282a30f9213c430c80850e650a8e19681df8aea3a82057c4070002136404f83170632023c1838669112202bc30a87c909e2186482f8f29012e18fc13f83ba815f101c00090d9015d070e04b8bc4815f027c14986170aea101c000808f11220c6c18c83170386056426c80af0c3213c483f85eb096a0d3420983e10a3615d4453926b14c60e8a057c317060e19a405e80971dbe0cdc13190b30272047c014839106e602ba0e1c15909b21f4c760912709d217ac19c84b509d60f941f591a7054a00a4924415989b216cc82f8f6b20ae1784515409f811e101c000866921a2056404f8f2a82b319a4868815585461f4c1ba409fa3b609745e2408f880e000430b8159011e05542da8a2d03860c6c18b8659013e16ac5e086091341027e57b809f22bd070e2da8a2d080e19a486890471ff621fc78e822d091d055604781591172101c00086170b7e) (q (ReplayFast.packedGroup 6 0xb5616a8f508cf7280c33d88cb00ad19ee4c9866d13be3ea48cf841709b630cc47987eb0866274400684d3038e36646c68029036a0c4c19589b48cdb279c61b8a03101a110c33d88f313520acc8b7866d0dfe177e4ff85df13f519ee61b867b1405203e60e89a8901b18ac0ae89ee847b133411d823d220919f62fb867c8fcf0aec13445898a22221a004c5bd23ba3b9410c80088adb1624831420d839e0a6c8bc820c803b0d742d6856d039e00745d747d9992e0e6e6a4839b1a8d1f4e7cd90e48f7709f47f2883c8f6f19ac30891a501351eb632f92430be91e2618a88b48f0b05b41d48c068efb28144bf896903a2268a3b2ca8103ca264a0cdc19b15921d942448ad68ecb208c26d8adb106e2fdc02f90fd125a0d5c198876195c21d7602e8f328eb30f8c4c9473f8b662dd2399c5fd24051b4e02e86d284f7136413d442b9fd21d6c37f82c50bae14aa202c40508551ace76a847d1c9115ae2b587330d6629a44fd8adb0396438459c46b38ad61ccc1f086b31426438450d46b38e6615ac359873f15261d6453d861a8eb31e1c38d8fea8e7f1ccc2b591d88e73137400646b38d66264a2b5c733212207645968ff905ae37c439c85af216215ac0e8805f0dfe27446788635099e37ec49689de8e730aa43118e2b13f51cce15488cd03b21a2c16b8ece864b14ac19247278bae28c2392c6691d851c1677f8f230a7e3c7a29dcf010a763c82178c2f121651b7e1c383dc8d53136c1b644298852015a1f9cfcf24a90ed66d483b4867b0eb401980db07e60cf444f8686859f413416740098cca184485a80090cb9128665c864a8687128475f427b82b609ea0e1c457152e49d20d6d05515c505362228113038500ee159862b0bfa37a431a878d1f1222c41a186ff1efe0b1425281ad007605321dcc237077240ca351c44b0ea90b2616487590dfa14bc24cc7390ec90a562a68295207911e623c839710e61c9c39f84988d3b12cc8c344078bf2101a34ac07f0d390ffe1ff8a148d1726543458a7d21e22852349cf1300ad1a2e4fe8a7d14d51a067218e6c8cfb18d48628fdc8cf70b545244679a2120a6c7c94653855e3d8a311c4d11705182e3498725238a1b22302ca0713062a440e58a248bcf1924322826b04da0a144de453191fe14c22eac24b00c10b061808669062e0b0447c42bf857e0e222e8c5fd1b75173e09089b30d35150e2b1850d0a85171e133901688570fe421586c88b57152c81b45a385de40922c7d14b037102de05b858f0b4607d46d2847d1ae5168e6ca847d1ae1163e46a820103f61a2a27cc02f199502de27c847d1c9202dc6ba44b9a42e2ecc25c456f93ce15067b78b7a8a6339a44e090b48a5b248c27c83971b6514a6066900087d31b7c1f4452581ce142228ec3af1e2618742b2451b857211ca282c2891cd113e66d28ed489d70a4c4078e6889d31e2481b865a89ab106485a44d193f60a6c53444b9884214120b6c16d1ccd12d684390591cd112be60383971039125e3408b6a874306e41d0448f89b62e9a23ac5110471119625784f488ab144472f444d8bfa263a203c5fb0bfa2aea1ffca4f0226240a1f5c48313cd0f960e784b887c70a6c50943e187c23ecc4bd43e1839a07444c943cf89be049471884748777319c2658c0086bf0d7c55243b595b22b2c56043a398ce24045e543a1a08229721bec47320720f421bac9b320910d6626684c10912251212dc25b00190d4e157800c869b086c8e7433989b63632198c5b3222e43643ff836b0bde368c15c432d8132350a192c4b915c10c46043925681bf182c06f430f8a5a14c42868ce885d315a48ec42e382ae0bea125c40704950b4621084230cc10b3e157871285832a643ca42b7836a1b6a125c05f000207e474286690582092c15b860109be28b412f825b1c410ade00081c705820adc6d4424b8cd20c1c18b90d10496394477682f90bda067c0ad8ace8583017c11fc1f902ab055411f42b785c613e2157c02920d508fe3e98fe3171e057493385e684430e1c5cd41f983b200020f3d1dd051a3b120eac5bd0a2e273a0b8c23f189e13344a8414787be2802082c02702c5028e3048b970019017e051856b00be2742051c0a3001a071c870800d038e312c27c40a39562017e051805f12ae00340e385ad09f2185c2fb8df1215e1bec37f8f7b0eae18d400d85d30a5e0d5c7208fc518621224627405f801a071c08280a300be051c26984c506a625020a3c1c700be16b427c8c4d064617dc16781470c56174c2eb82c50df61d5c29783571f8a27ba0a3c7370c6a1d5c37f837480bf16b427c8fd50bee258459d84d3215e0ce437d86ff184e1d5c31a805f0ba62efa051cff70b5a00340e38ae709a6242405184d0820b041453884070209044615a8aea820b041426985ad001a071c5734105820a101c4944105921e00340e3917c8147180400681c71faa2b9c486810505a100360068bf902220034051848918bd028e051800d0002079c26981d5022205c40a381f9044218ac62942218d2a018460e848b0216015c6db84db177a11dc2f7845106d649cc15c84ed17521704110902a83f3199c030861709d2369c8dc414783ce003405184d302e248743158c53014607540a3810b1eaa07e20eac00d15b505c60068b388223003461f40a383aa000403085b103f2028c0b8800d055e) (ReplayFast.packedGroup 6 0x10d4349436986d21bb2143c28d050e0992226c5ff0c2213e21b4c42119ba15c43bb4359902a42c21a9c1cf0ac61d1a18ac76515bd0a4e2d68b38837b07cc0de829324f90b2626781cf0b5a0d8416443138a2e152c7a5859a860b1db47cf83ae84b70abc6d087be845709b4022923e842324ec1d883a51df1076e2fe90a882c307940b74141a19e2b8208cc5f90899017621883348033006408c816100c2467c7d48c59082e050424582110456076c02e825b00ae10cc30c405d9b7e181c02e8ab484b719bc18287c304b60cd2115c1610232018462c8fa90cde136c30082ff0ffa08ac0648789033e0c5412d8f7c845704640b08061233e31647d484170422136c78c91a3024608ac30087fd1d2a003c12d91228457180426d87fd20c23f1400681d9055e0dc412a84330625084610881610232018462c830515fa096c3ea421182c204640308c5902e30764006414182320584030814105fe05742ea830518b230f44a48ac5185a27945ae8a55039608420a0c1610c02046426d8e53138601847d4919f082e19bc02e81410866229430c83350d6216d20a0cfa9233e105c5d68141016a10e20a0cc5906a6467c26d89c31fe2050478c91a302463ea420b8c590cde180430b86ed128e05c419a86570632196400681b91f4211ac2f2857b124905c633791b482c308ac2428c2902e20464115848502c200642d386d282e30464115848502c2006461081710da508ae11585d5187908ae1158bed003201742ea921d164108ae2d385a917b905c62d38db682c3057460141198baa04642448c5d0c52181c0b080191de504660b085d5003201745908119187905860b0848917c1058662390a50b5a2fc200cc01902ba17540b084c517f105866298161097a017441b911706ae3ccc3b090ff13d905866a5815d003308ac00c849309120d640b08bac803308ac0b8822b099201747aa810b02c22b5c00c8af882c313247e28357089e3d54830860106d205846e6800d1c4e437438986030eb908ae26490d9099208ac2649117091a20dc1ab875d21d908ae26584c1091243645ec40b79aaa02dc24a873d0e4608ac40447378a961bb485a450585161412397c1f51b25100e39784031e8d1cbe756840b1d5d19b693089dc8a0f141c6ce45818612365a1a1c50d175e073c2b18876839b158c14d81cd0685126608981cf0596360424c86fc8a4716b4265921a85b320f4501416f93ce20a44fa8147091220bc5014147986620a44fa8993025623cc266803b0216051c3b789b4828f20a44fa812b11e600ec0858993099a051c5008629101d051e4c9812b11e600ec085882913ea26ec26690f902ea022c0b78145028e25ec180821f1d62482c17c82b1038e42520a3c12b11e602344e8412b986626a44c9803b02161f7c7bd882913ea04ac4da830313a217f400d89ef02b6279c2408f8d13bd04ae4148dfb0076042c4c982b50c5a30cc7c4403b807620cc291883d19ee280a01dc9e7105227d441981470a4626ec33689ef098218ac4c989a9056605ac16c85fd0fd21f94307844b09c6160401d872d0e0604aa336c30309be22ea2c0c8330a46051c2d28035107a199450145238a46208c5014523905e264c4d482b311e620a44fa88330bfa26ec7aa89ef0c56279c307844b0b02423c1858deb064e424c38a87750a4627ea2c0c83311e6264c41489f5135226ec7aa89ef13ce35ac225860f0c560acc0a385fd1eda068c7b884f50616196420e8deb064e169438a87430eea2bec28585810b3628020d1c1a3027a085423b84730c922f9a0a3c85900ae20cc61989fb1eaa27bc4148dfb13a226d431689930bfa1fac195873707c21cbc43788f3065a0c24230912d1716037c2f78357011619b40a383fc90df30cc4148dfb136a18b44c985fd13ea1e347bf8fed13cd216641489f5090e279a41ec8291b8d20ce4ef89e7105212044fa4829829a280c09f882380be27ea1f5c5f907d517962f28afe865b0c2419641d3899e074a40fc3091c89056606581588f8718043e141098cde0422406c19b15c5168e0ce85a28cf717e4628466d8b66368a1a8c3cb06a1177e2f48b0a8ac30c1c4ad43eb8b4e287a0efc5b30ac105660668dc48257183c0954109817204220a6c9e7132619ac0ae89ef135205344ef84db138648dc0ac84db24e613844d4860f02ba27bc22582b30bfa04fc47984c70c5619b437d86f50dfe06147bf867f21ea0f6c0ef89fb0a1e28040a882db12f6083c71989d083bf05744f7844b0c56177a0a6c9a90c1e264c315813f11e6053424189fb00ae143452d89fe82b31f7c085922b226d04fe0ac84dd0cce077c4ef922d09de3fc4090813e83bf05643c58c37140505664d4866d05ae279c307815d13de112c3088667132645fc159855d03be2bd44ef867b06120fac0ae89ef0c56296c4e88c1902b119ee0ae89ef03be26d44d4866d13760c3416b910709c2264c4f3844b0cce2bd44ef84c31f02051426e818702162e4c4e8836113f5077e33682d70c2245fc2ae89a913260acc4f3860f02ba27bc22585ff0c5613741818e530b4a077c2f987ff13be19ec52d89d102b327fc4fd850d06c2056233dc1df0be61ffc4ef83eb87d6015a0efc3030cda0b5c88384ed09de1fac4f386110cce13745068ba903be015c090848313bd19b633d89930cda31644ef467b8cf6))) (q (q (ReplayFast.packedGroup 6 0x5f609f8665020e05ec2608797006a18ac0be87f510ce16c439987d682fb17f4332817b098218ac03e80810ef61d143a48f7b0ef21fec88485b10fa105ee03e80810ff220e456b8871098a1e5c01a8c1b0ef61d147bd91090fc105de2d8907c82d304fc0ad8107045a0f9c18185ff00f2184433288af0b221e5c264844f079e2eda09fc10700fa01fc3088665027e05a40bb90b51cb616640f0417782d204fc083817700fe01f472d4177a276199430885ff03c2166473481a508ca46a20b4c13f1d46423c817819d064104fe33281070bfe04fc0b4817702f605f40ce864b0f2e2c042644177810201f4732416980fa0204732908f020e04fc33285ff02f605f413f864b0f2e1ffc264413f8cca18442ff808100f601fc7038ddf03c204fc8478e6904fe3cec7658290827f1994308807b010201fc70381e11bbe17fc21f91a90382483470c8ef509f2376470b82a91b9e11fc70585410fb5041e2ff808100f601fc09f817f02ee05a40f68e071bbe423c85a902f2192168c012810723fa08ba0f6d13b02d205fc09f85ff03da465c308908f0b460fa20f6c17702fe172c85a816982ee05fc09f807d00f601fc0b4819f034a377c6ea85cb1cd105a60bf8177027e0fec30885ff1bbe05a4812827f004a17d427a807b010201fc70380cd084a108490f81ed119d05de09f807b010205dc03f8e070436087c6ef82f102a605fc7b8417782fe088c10f83ef222e13240bf8176844705fc09f919704ba088c1f79117099205de0bb887c84bb168c89d85ff0c220fa2111d20b1736165432941ed8a0207b4701417f827e0c2426c817f02b606220bfc3090bfe05fc26486650f2e22ba0bfc4d9027e0c2422785ff0c2219945508d9705ba465c93b8ea3013504fe18485ff00fa020403f813f0cca05fc11184d9115e365c12b8797104239dc2648fc32276097473c8e9f1cea042c1fb87771099088e0bf8665027e0c242ff807d010201fc11183ed09be476c6cb8257227a39da1f6c4c900fa01fc1f883ed10da214c6bc881287db01f4040862b07da1dea1f8c07d00fe219c4278d7910150fb62fc874907da440440343ed8e961c3c3a485f91dae4404426422382fe199403e808110aa22dc455881b19563b5c3cb870d23b61d243bd888a82ff01e42ff813f0cca088c1848099012e07bc03e808100fe38f40bf88b711562314655858a8447025c04c830909b242f411188d704ae13c417c831d019d05fe03c83090132025c0f786650bfe01f4040807f227a39dc12b864b23b612fc0bf41ef9d62087c15e82f9063e1b7a0bfc5f900fa020403f8e3d227a33243c6901f1efe223c3bd88ac82f3212476b8804827f199409f417780fa020403f88d3116616a42c5413f82ee05f418485ff0b02192c12b813f02f213243cb417988ee3d541f7413f810201fc74d4003810201fc00183091ef204fc12b8e9b232205fa09fd19109ba04fc8cb927702f249dc3358fc907da13fa0bfc15d227904fe29f830909ba06241849191027e056c7e483ed24721fa209fd191027e05e62599106827f41e41f881688007124c78d8179027e10cc52d84dd0cd6140c355817f02ee000c1e681391ea5000e1c9853f09661a7401486cd014a01ec03f8fc90b2616347c18d611bee381470481ef0006380229fc08100f637ca0bfc4330d56191c34d80410f32004c26e866b0a06067c5aa4179827e13743358f791e36140c0bf8179033e3ffc09e83cd1ad505fe26e866b0a060c0c52d853f02fe01043cc80130ed604f229fc8cf00fa01ec03f8dd51bbe33f43398dd31bc614fc29c8ddd0782378209fc13f10410b969268800827f04fc7bc87970e0e1f543f588c900f601fc76886e515a23dec17290b1104d0b9603d807f1da21b943a784c510c60b943ee47eb8fe62b4426287f68e0f04fc7bc87970cd601f457a87eb0fe220ac383885a8fe3015c24188a28fd7213c267884c827f19ac1818af50fd604fc427884b090621423f5c07d01021fd43f88ed70e1a1d243bd815d0fed04fe03e807f1c2a072c09f47e99ef21e5c3eac895099e21f23d8d0cb0ef51e263bd87411cd91dde75a8ed68bab01f4040877b15f622022b4c4cd09961eaa249c82f11b108de42e815d10bd007e3c4805709261e2412585d50eee1f94300805f09be1604184882d065a21ac133919b046e015c2b487e90b5a0d5c40c85b3223e2d9c30d877f0f0e1d4c384871b2402071c00f8b7d21562cc200fc7e90f1217543bb87e50c02017c26f8581061220b4196886b04ce466c11b80570ad2447c30d877f0ea61ec42858615003d1dde3bb87d514c91fa63c48bdb00ad08de11b923d1256482a11bc21f0b6608dc327859e865b114c2278451043a0cb401547e58faa306c3c490748fab124c02b878980be3cac2ea87890f87092c3dfc6170ad51e26184882d06610f3e1e785b88eef092c30b82310ad51db610e81dc8ecb0d14872474780221d1a3b0cc6303ca2cca082c731020a0be23aecff504d90876014821c8e8f0084369451f8c6a3f7437f8e9d215e44e210ec5b30a3e0872349c0870d25087610e86928e2700ac2dc91d4836f43540db802a8da719140ee8c048d27167473e85a08cdf0f84534434d869a08b228bc053008a0f4224ac477008e2e32246c60b032912260d9926e836f06dc0da89b91ee50c16182805688d7) (ReplayFast.packedGroup 6 0x15c40ea40df81be092c62940dfa40a314c5698c4d028d01e618b80790771031618088f8815b08d411d8ec8814b0e7402b4081872e015a03fc75d232501f678983d100ad01ee0b281630026041203cc317060e19a4160821f1dda2e6c04b82f9033e0e1a01ac5632145001e5598911011a2852001c003107a05ec07b8003006a1dfc92d88cf000e3b940cd87fb02d22112003c857104201fc07b88451e4e1c2c7bd80030d0600d43bf86090c361c0c8b081fd014a001c0568079213a42c40a7407980fe000c07b8845006a1dfc304861b0d061c0c8b081fd0fc500d60bd8035038e049403d920b027e0314001861700f2003413d809902ee087430d8ee50962037c525407b8e1203dc03e807b05ca200a03dc035038e04fc09287090dee05ec00180791dae213c41287df0216041c02f832d08c100d603d803502f604942d986f70602078430087c5021901ee38486f701ee01f40e0811c806b049438e86b702f601f403d8035010209ec0af8173103639b43de415f80fa01ec4038e6d0f55020638e8709020e05cc1214035810201f43a1877b08b61bdc01a90af106904fe040807d0e861dec092871d0e1205ec001800d03da05cc12e4125824a1fec72a8820824b1b8c03d807f024a091c2d788c8824b1bdc111411d900642bc412410d8006007c09f40c590421c2476b885702fe1d0c37b86e300fa020403d807f021a057c08e81c705960b1408585dd018a04940d18247052221b2092c07d01021fcc0be87f6823b057c086800302fe1e043a186f70dc617dc03d807f001a137c886811d046e3b443f988970fed0476181817b00f203140ad83e7024a04742dc8f2d0055057e08680030f021c7437185f7010201ec03f835711923b443f985ad00360ff43fb84cb02ba1fe2086c17b0dee05fc00183010b6601e4086827b239600340e390db058a0ac47588e1f02be193c1ee410d81ee000c0bf87870e361bdc0bd82dd038e043400685f3056217c416381df17290b7637b87810e860b1485785dd046e21f400185f70b5a006c41a423780fa020443a817d115505fe0bf823710cd0a4631984a8846f05fc11b808100fa1d0c3bd87090d6e05ec03d886d100e3b5c736884d04f61eaa12ec86d04f6090e4268ed7100d08de46486e301ee01ec03f87f31da2189c3e6417f82fe2322111c7ed215e1fba0f6c17b00060034455827b020d078640590af1055068e03d807f1cb905fe3c0871d000616b40b987e5000617dc0ae801b110905f626284a882f7000c07b81798646018207bc00301ee21820bbc0030c12181c4184173810201ec2d68ee8827f20fc857881a820f206c76b885481ef092c464403580fa0204405877b1025000e2498861000603dc3fd40038006124c0a340038006072c4104003853604fc46c800300fa01ec03f82430dca1ba47bd86bb0f2605cc7368169059620e4415810b020e3d5401a4173827e0a6c03d807f04861ba435d87930dc23dfc46c800300fa020456b866b02ba204c0bd877b02e605f44054169856601ec03f829b03961b1a07bc003010205a40bc817701ee1ed43dc879f0f6617f42718afb08961d143a58f7b0e1e3b5c3d387a30f5642bc7a181c716d21f0207bc8d902ee05e40b4849301ee05fc454885d0f261ae435a86bb1ef63f2c38c8ed710a620d43ef832702160c2c8478f711ad63db40d1417f892621840bc88d9117e131c03e80810f261ad435d8f7f0e32454425340f780fa020403d88131022112c07b417782d2000c03e808100f605dc409879f1016111407b417782ee05e40b4817f110a306c2ea87410f2505fe03e807b1cda05fc35c88351ef645ba0bfc07d010201ec3c4417782f2000c0bb417b9026131c3cf417982f205a40018d4a82f3236433281690bfe000c03e80810f2e05ec26d8e8124e613840bc874b094e204c429817d0eed05e63cb817b11b219942ff84db1d0205a4001849300fa1af4387817902fe070676b82e482ff01f403d87a702fa05ca0bdc07d010205ec35c86b51ef63dfc0bf816900061ed4409888502261f7c41a417b800605ec3e3417f8ef612a4225888082f7225403e807b02f505f6085803482f739b4410416982fa05a446c800302ba19944018ad7060205fc0bd880a82fb05a446c8003092601f403d817d038219940f081ed10920c040bf885b1cda044c82541ed82fa0784266879711b219940e081690bfe01f404087930d721aec7bd87190fbe45bc193810b0616423c7aa884f1d0212b42558e6483c305740e0817d00fa01ec0f086fd0d7639b460d90fb194a05ca0f0c15d0fbe45bc87d8c1a8383057441c88d90cca05f40b485ff099a1e5c0e084d71d0220920e0c82b090220c20bec16911b2000c3d3815d0cca0c043dc817d02ff472c2b4879682fb000c0ae81778f7205dc3d7416982d204fa0bbc4810f6505a60bb816902ba2b5c87d877682d305dc03e807b02ba2b5c0b48c1a82ef05dc03e807b0f26460435a8fcb1dae20020bdc481102105de24e8003092601f403d82370f5213344028ed70e1a1aec736817321f6216a0b4c6811dad04fe00187c6820f19ac45f403589b6467489b8bbd24823d24281837b1bbd000e46c8493000605a4459813f0cca041c03e80810c5605ec2608797006a05fc2fe817d0fde209c0bb882a82ff18ac03e80810fda201c40585b10f61)) (q (ReplayFast.packedGroup 6 0x178432186370bfe18fc8e686db0ab61d7420c80e30876140c2188c1683c304fc0f081351979078609f813d03af3a1400886430c6e17fc16b91f50669075602b8cd903de10541578388827f04fc69b81c180a618041578372827f00442f185e10bfe0abc6948c8b006604fc69e857d0aea0f041c985331a72070474b855b03f647e45e1868508163eac69d86c31d9a346a0e0c0111a52036414a86771a8104fe0088d29040e05ba03bc9e106c2274a008c1d5027e17fc2be813f002208747e98c968023087409f85e30bc200440f09111192e005c7a7401180ee004409f85e10bfe40dc2bc8d49038221fc20c92291fce075c7fd4077843a04fc02b85ff046a15e42588c9701ca38b403b8d47002e0e341cb8d48846b078411a41f983f21a2a11ac21d027e178c2f085ff0aae3c1411a8ac7192d08d60728077002e420a10ec21d027e3e140f0813f00ca015c300836d075d087609f81ed80ae180466c836d00ca07b41cd4219806600c467a41ef8fb207b60f68d45191d07b61cc83a71919078609f8cd883ab04fc0e8c5ff158d070602b86011aa60e541b68d46827f04fc008c011010e00840418883208d06fe75e820882e717fc16c413f82e6178431b813e82fb17fc30083b50a9227dc0e78b9f188105ce3208ba902ad0566300806682af17fc3008e40827f0a2460f412b83a2257a08ac72b02e5044e2ff880d039e05ba004c5b3001103ce87081d502f9037e15d8f2c81330c0c0418097013207bc0ab81530dbd019e795807100ce037c18490490226199c26e80190b02054430b80f30ae635b2079c0f30031044e00c807102a2185c25880f38b6613740ae8ba9019a170410c8bd281bf03cc0ae80df0922304a079c62b01e6044c2618113022a36da089c0710336019c5bb8b5b163229341868b9d025503ce31580f30986044c08ac19b090a2c9c87b8a5882270064079866700363adc0338485113a139c5c840f39812181c611815d01e62c7c0cd84bd21ee2932079c5f70c3603cc3bf410f80e21efa079c753146e03cc396862b0ba6303c06f91bd179903ce55b89e322f203ca033c05f1b6d006e308880d02b2006c09f815d0c22414430a86030922121406f8c430c56130c2228067021e157c8ec867b1471043e2428a55164230bc6f482b3243a30743c685130a2a14d408a810f0e02000a033c159003612140388067027e199c2f081bf03a6017c4a488fd16422d7408986f880cf1844406813f003218440ae8a570c2a31cc0e09129182a41443018c7518de2d046248c5b180224bc15983df23da0fac3ba80670a7211ea00dc13f02ba184430a801b18e630545608b1b184a027c4f041d389ba160200dc07100c204fc33385e103c2017c26e85810036290c02b82e905d5006e09f866700e2018402f84dd0bc2160451b861102ba4144301839303a6037c30d862b0efe1e047ee86f700362adc51983b283c301c4030813f0cce05742f089e3162a2aec607862b03a6438490e81c7146e1ce42c0800c83a718543088a4a837f17a42f681be838314342888c6c837f387c32a86ca82b305643088c6e82b305643088a030c221854639809f037e110c1a185ad17ad06fe3088c48813f027c317834282b318445a0413f8c22390208bc1bf067d04263158a5e81233e547c18dca810b31cc1d184350af6070438240718cd20244038831b0496434408481f9027e2f145cf407183f2024418381d30cd201c400c85b303c20c6404285e920ce19542cd8747242228a420986b1002e025c91f905e810b00640f08317063216cc038809103a6056410e90570d62033c00081170db6025c2b0407180e20784048830703a6185c334808521a20ccc35882d1044617ac09f8001022e0eac15781ed0ffe3682111c65f084a19720f6c5ed0c2a0bf42ba818302720e7a0f0c09103a619a42d9808521a21ac42df82450cba177c3304071812219a4042807103c2006405e8581070e17842f1865b083a1cfa0f0c09109be092c0848b9e827f096400041179d0a0002042c307010a008400880830da60622038c0910d62186404b80eb01220c1c3348337027201c4000923f0319042611f8091801a071c33481d303c2024400c8109022e092c4a6839301be18ac30b85f71ac646e428f82df21c20752084c01903c2074c00681d91e7216cc10e82af03ba3684039921324ba04fc12d409183f219a417f831711f2074c04886151d560424567800f033e0be41d5800c812319a417f831711f2074c04885ed1ca200341d5800e812319a40488d5083c3092c0efc057091630fa084c1670b8a0c5c75591f10212370a0ebc6b1054a13bc44441d585262c220e9c15d049636e20e0c53b0a7214dc77e41a3a2121c5c7f5419d874a015a0bfc04f03ad05f633e85cd0bae3f1a001c00304c105ee001867482ef000c338417380061a820b4c0030d3102d605a88da82bf13b40e1414f86c2073c2d682c90bb617742978f6903a5051e7398286827f20bc2ba4125937e0d741af411d8b5e14aa086c19d033e423a083c583045503de43f873a803b314c56980df165627bc00e8bea81bf037c5698c5b00ae03dc52d8c5518a614344f781cf16560acc9028a3081ef314c6278ad301ee2aa46b5855d020e27ba07bcc4f15a603dc62a850d1ad615744f781cf020a041e2918bea820b18bc39340f78cca) (ReplayFast.packedGroup 6 0x11da018c0110aba01840f38a188023028c0cd4007800e335c3208637027200442848156802300cc0088031000e190432186370bfe18fc1e683c31e0a46e46a48cc3007a1282019c007026e335a018c0310c6e190428181568063001c66b81390062004600380110c8618fc01b8bdf006500de0778006806733340ac85ff0d1500c6003807519ae04dc00886430c6e17fc92c91e500b900b61d480568017108c35240078bfe0b6401680310016001c2f185ff0c0218fc01981c7006e01a463b8c8700de325c2be806b0122323c2a5859d003220346158bfb08c6117c2e8409186ae0dda035c2af0c02368464640698c7e004432181d904d2069c15785ff040e07ec6888d151a0e15f41c982711a2a08c429985ff0c0201a468580db0d0a1a3c36a87230e6a084c364857f1a1e152c68c842f00324512034c6011b4100de0088cd2805b001c008803703b206d47f9823103ba014c0348d331912329c0168d2a80d305cc01b81b503ba014c0ec82311fe6002c003806903f634446518d0b005b0fe41d6802c80d3001c01b8ff302e606d40ee805303b208c4018800b0bfe324c6438c7f191a01bc0ca83f9192e1a5c305857d0e6a323c1c9842d0a96326201bc00b0bfe0b64019c033006e32140fd8ce6806f080443d40338022322467681f71a1100c600580110bfe15d48dc8c971a6a34540fd82d88017004432185ff0c7e002c2ba91b903e6325c69a803100663404132820112f500ce00886430c7e06cc0f74031846207640088d351a0208cc691400b801600c400385ff0ad619042ff86011de23902005c0370016154464b816f040208d46804031806e002c29980070022178c32185ff0c7e00c464b854d193201a40198c8504da044c6308c6f0b360062034cc93191e323436487290e9a1022018c037006205bc100823519f100c601b800b0a66001c00886430c7e01ac2a68d5323c2015c1e9803304da3404630803102ee01a46a7406b800e178c2f085ff0aaa15f41e880110c8618fc019806a80d3402c7fe40378016001c00886430c7e34d469985511a5a00dc0358011000e002c69a85511a5a34cc01b817d19d900de00885ff006612240ec8d2b194e08c4246400b8022190c31f821d0022002c64485ff19da081416c403380a64062005c0370022190c31f816f0406087464240078022002c01980070122322464280690406024a048c033000e002c008809119da34ac1028527012717fc3008d8e812300cc01bc20702e5001e0088cd3001600cc04883bd000e320c666803119b617fc11f86d8800f001c6308cde800f18043d08c83001600cc04883930022190c2ff863f04da00dc6c4800d012633b46538cb31286001c09583fe8127002c006863f0022190c13685ff01261a2c64f40938066081c005800d0bfe23d201bc0d3002205ac0498cfb1a5e32a410181331fde00da049c6410c8618041a38f03031902460e8803280d70a341324069990a149c64640338332075408a800b012204a467283c7012601a41c9806b0d0a1c8c7d580ed072600440198d2d1a1234ac19d81f7016100ce1c9820115ba04fc685833b10e60dfc6898411006501a600581d5022a0664048812919ca0f1c049806903763ec2035c01119a605dc666406987260044321863f04ca01ac342806902fb17fc34580010ad505de100917680d70044321863f04ca0f1c1c9872301da01ac68e8d1f10e60cec690837f0822196469340ed872633e467a833b10e60dfc67f84110cb23412035c72300aa0e4c00881ab00d634b4695833b070205dc23e80ed23ea3302035c3930bfe080406c8271046601ac34686f3053e0c8c2b54129846e0752048c1d5046e075409483d50016340429981150c8205f455c90870122196493941298a6604a20ccc5ff192e47140ea8c970782323c1e38c8d001632140088c89022a178c2f085ff0332321c8188297035207d46ed41a987260e041a0887313ee324464a8433034a28a20ccc00b190a004432185ff0c7e322c146826503f20b5a09fc0111a5a2b746874115827e14cc0058011038207541c981a919da32146808cf919e6036402a83c704ea024c67a833b022a33fc03486850e463eac1a0838106fe33ec23e8411197e34142a68ce703f61b0c6758599050101a6008806919d904560cc840f022a21ca0d4cc830022334c100816e816306a405841d58382015c30081ed191e0e5c1b68c8c838333942ff83c10af9034e00880d901a6329a09fcce5025317fc2ba40938432323401f8c848017070400540919a9a3562005c13f03ae002a037c01103fe07f464440338cb23462005cdd7025217fc8dc801119a6320c0ea8393025207841c2824300160364103806f0d1a1bcc0ec8033056e333a019c23104e20a82005c5e30bc215742ab85330022190432185ff0c02320463c8cb3196a32bc44c86af006609cc34286871f561a4438f86c303d232c40d3800b048a3e540488e11031a32dc04983f500720d9c1b2805f050640ea122c011196608c41298dcb01263b3465b42438022154c8e68cbb03b232046598cb504ee08c437841e18aba078211fc533237104a60ea8129046f0f04672412983aa04a41ea42358022190c31f821d83660a340f7c26903b107862f185e11e0a40742ac41298bfe15d40f0813f03de04a409e41ef83b2413400886410bc6)))) (q (q (ReplayFast.packedGroup 6 0x15740ae861109ee461c0258393204e01b40b68c071bca207408b80d58efa2c8c06a8dcb08c60f8461140d581ae0584202406d855223dc04880611db23bac0368e4c81230aa47698ee31c9601b623e856e80c323dc47d897d12622394493820d1209012e866878b217e472426e800b008200cc02b8139095e23dc022c0451dce0e5c7754045873a0ea4771403383b2002e3358061001600cc04181f9012100ce005806102ba19ac01990b509f60abc02285b302ae0944908859e808b00cc85a8e69034a01846b58e85026241340ae800b09da13847d180450aba071c00e86110cd601b48138ba51c7a0c7409e884102160564220804b029a352c06a82cb0df61bd43ab8f7f094a125c4608fe918e103565708315037e2b6a025c61100c235ac742815d001600cc85a80451cd206940988fa3209a1384276806d174a04f40ac844102160c744208e3d038e0074315804b0232241c45885d10281012e0308d6b1d0a00cc85a8e69034a0574005904d0c2201147d184e109da0abc07081311eba01b45d2831d10820a3c09e8e4708b60564220810b0cd62f441378393003a185c27b804b01d20392025c0d51aee012c0c880eb0e7a126a075c169081a104477d404b83f6012a036c06d009e04f2036c1dd00de17942bb404b9ade35fc6c2829d1b0500ce0368659001613ec27784e11ad601842db855d02ba184433582af1c4a00cc02b85770b7a171c025816f02ba3a140b182af209a007407280eb095e11040ac404b86122104034804b04aa1cc2075c1c7003a058c6a580e5095e013c3898e3d01d638f45708c6b16da0cbc5ff40eb81d62fe45a9924b156103ae11c83df0b9222c2072c93512ba252c61a8962806701b427780611d0a002c157904d09c216dc0ae86110cd6409c5d285c101ca042c0278159088217cc7ab88a1006603a449a8961121e07444b140e982ba00742638e3d00c235ac2ae81c70c5603a42e88a8a81d3131c0a48bb1094a2b843a2874f11822b6a072c06100da13bc7428131008a04f2036c00b08320114030878b105e18443358e63205e140c05386450c921d7449f86db00da10cc344813c80db19ac281800b1ad61e2c3088e63014e01841578e85230a15dc77a88d108b2044a005c06d00c235ac15780e1001642d2070c66b06d101b6022806100fa014c15790cd09b60dca022c0611ad6057430880451f7a433426d817703b90186030806d01c203a407280bd017218443358355219a49a432484db04d603ac81380fb1996074a07dc4db004e49545aa40eba4d2025448984e503e9025602b90cd09b63c4c7ba925116a901b60308505105e0ab2030c61100da098c0f0806124e6023e0ae84ef02bd018603681e10cd614946b5855d00da07841889273105e02f4131815d003a18ac30880950866015c14680eb02a238f407d80ff1cd2179404788d10256207c030851906da07b4483835b0206120c3368c228207279447489c713aa076c4c440ff86020544131828d09c2157405c820f03c205742db854b02060d5c8cd836d0262445409e810b1afa38f400e862b120e05f456180ff13c905f608c89f90f4a2b82081c263051a07bc02b40ff958615b44e640fb812a03ac417815100da098c146843300ae02f405d861102e608bc13381ee81d7025421988c2812b03ac036c1f30c8a1924132831103f242fc03681fd09da0de2036c31103e607e485f864509b6192413284dd0dde07dc0ae86110176025403680fb1cd205f407f8131004a040408182290b2e01820bec31103e6191432484dd09b6099437781f703f20254036813c81f705f409e406d86f21e2c85f86ef0c22367c92a80fb19ba01b20bec78b217e18443359243089a01b60e9805700da05f20fec0cf08ae2a720fcc4dd0dde1844071879b09f6398c85a86e7027907de52d816706da0bcc0faca5b00ae059c6b5815d0c223c4c2a583130a8e154473485e511a201820f9c3111ad649cc27784ed03e602ec0fa81f90aee07dc1e68f1a83f3296c21c8f1a83ef13ac0f441f5862249cc27784ed03e602ec3358be909de1bbc04e801380262d520f9c0cf01c643320f7c16f03db08446aa852d12460e5c39741e99afa05ba0f0c6451b81075e35490cc83ab42d427689130e6e154427285e507e505960d2815d02ca0c7420041d387a21e840988d890279074626d815d24e60074270858908ea1d9c22085dd1ef642245de417f82ba0072003c00702fd045e00381168383001c0e941bb800e0fa20dcc007074106de00390b68367001c3e941ab800e16020d4c0070f5906660038bb2832b001c25c417d800e14720bbc0070b1d05ce00382be82b3001c1674157800e365a096c007025904fe003878e8267001c2b2412b800e153a094c0071875045600392168227001c2a240ef800e46c2076c0071f35036e003871081a7001c8bd406d800e01b2058c0072135028e0038ba28127001c740402f800e00ba048c00704bd01be00381b880d7001c27e4069800e192a030c0070be901767488e57093e3a3201ec0071ebe1bb41a7854f05da0b6a01bc06703be017c09081df003e017c038806109ba1ffc2e79117136641245178d250bde48f4026905d030e16845c38379044a09fa019c301036d00c61eb83d901560e0c1b9401180c2004450c855d00ce3b1401886450b6600340d991891f06) (q (ReplayFast.packedGroup 6 0x9e40d786c51b7a017c4de8075063a03ea0b8c44b012105a63ce807a82cf16dc03b85fd08aa01b20b2c32b00c9058e1ef807a80270034056816f016e004c1a9880c8083006c32e401382c6004c16a80ba80273f8c085910f1e3a13741838187033e055402080130f31058e0859195226d0586332908f08360e2c06480a882bf01ac57d809082bb0044087847082b7105c05440778982131403b4057876e015a0acc48700ad007625b801c82a312ec00e414d89e600720a0c4f10039049e0ad801c822f136400e410f89ae0072081c5710e6d03fe3068f8681af0c0c06b40fb9fbe088207bc5bd0c2a1c92079c4c5181503ae03d84d300e103a602b835d06b1039653086051bd623da071c91d11de07944ac40e18ac61eea06bc2bd05c502ce18087e68063356c0184001801a02cc0008ac281ab3b1c00e400d801a31ba042c00d0109030600683ba817700340d640b7801a31ca057c00d12a502b60068a46814f00344664095801a2882048c00d1891023e0068b88810f00345eb4083801a2c3a03fc00d17c501ee0068c0080ef00345fa4071801a2592036c00d18e901ae0068c6680cf003459a4065801a2dba030c00d1241012e0068c2a806f00345fd401f801a2d0200cc00d14e50046227801c801b043c006806700e2006418480c1066200da006c06500e200440cd804b02de007c59b8e39001a159c030406580ce05c400c801f02ba136c0ef800d1b321db2030c1c701e5017e2c18fbf00fd016e14d8af28097043c00c85b3003e077c038806703ce3b945729167077e3f141894045889e11442f785b30d260cb200fc01f0b5a066c626816e803f007c1258b72803f017c3e181790b660c24094801e807b4134113403b8b5a3cd2000c1c7000231bc81d81cf00ed00ce0198241220900e618b8dac806718cc05781750d721aec7bd8719059608f419440278b6a04a2011c5fd0f19008604c920a8017184433580210016009c1a4834b00720f2401184dd09b613ec6c481a90279008e6b5802100720f1c1e4800b0052008c019866b1386245c07b843901763ebc0f440398016009c01090bf02623c6c6b5866b233a362409e83cb03ad002e01c80210cd600ec005803d1e3642fc8ce836f008e025201ec03b0016008401e84ef008a466c0984045807600841e4800b21ca04f201ec021079200ec005882f0c2219ac73187b7245a0c7c7ba914316a9002e6b5802100160f1c85f803c801720bc0108d6b078e42fc1e5839311fe002c15480390066057430b84f708b648dc0229238807700e401080331ad620bc005815d0cd6185c27b90b509de00ec1c9902707960aa4275803d08b648dc022c847016e05ba01ec0211ad60f1c78d83cb0072074a01dc021233643941b684db004219ac85a84ef026248aa01cc0211ad63bdc1a280e1216900860108d6b00720f0478d86110cd6409c66580290046005c19c90bf0076009c09881268073002c010866b204e00ec0ae84f7006600740b784eb105e0aa46aa803d105e00e418a8adf15b607345494039a44a20bc45c82a91ad6157430b803916722c3459d8af3098a143401a829b0dd628c43a88ed307ea17747bf8479094500e6912882f117235ac2ae91090df61b4401c86231e4a31a201cd1090dea3dfc37d81850eae0acc6b5855d105e185c36b8ebf146211e45fe8b850bb2131402d820d0c4e00e4251403d9172284c5368a1b068629a2010c03b006635ac417800b00ae0114010908f1cd213842db82a711fe16ac0f685070ade15dc31185bd007a021c03087ca807b002c0ae801d009625e461a896e804301146b580210b5610546b5800b0c2219ac85a84e9033205cc01e82e70b6a01aa010c0450f16029c02b803b0066008414681ee8043015c0228d6b0f16029c019803b0042012c283855d105e002c308816f03da036c27585bb0c4629bc5098b811435012e01d85070066184402580e303f249cc047806180c201940368233074a3b8a036c3a51e1101961d8806180ca018411983971b6101966c982331b5d012e283804b00ca364c11d8d6480cb018411d83971acd01861cb8d9480970ec41d28ee30476384a010c5070042021c0418fb103da1f2c6af83a5076202b47094045807635ac85f83791e3601f407085ab004e07545aa403b806635ac2ae878b105e002c0ae86110cd6019401d83c500ae160c09c91370b5613a47af8e69216a059c39b8173022a005c01e85a311a21ab41aa87850ee223dc0308e88807735ac01d83cd01ce19ac8d984fb09aa10e201dc033105e002c154803b00f6011402b403b8f16002c86684db09ba0de4270804b02ba009c8c3806d004a010400e88b9027203540a28091244a00ea048c40714a2060203dd0cd0c92137426d837900960574013918700da0094276800b00821e2c85f86110272398406a81c302ca01ea036c00b00821e2c4178d6b00ca00cc2ae813700d9018647d80611bf9012e417800b06f213b427090cd09b6137425f866b00821e2c6b590bf00ca00cc2ae815d003a18448e481310272012c01480d50c6223dc0228057204e024403688fb07b606ec25182b10e8a3dec3a782c511be243475f890a81ab433426d866b0066002c27b84af02da301c6f2881d00ae409c25a80d480971e2c86684db02720de44178d6b217e04c48e484dd001619ac02080650066) (ReplayFast.packedGroup 6 0xbe000802308e611bc31d8625027201f42d58f5f002e21ac324864514ba17c42cd88d11cd1008e000846f0c8a21ac00b864914ba043c239863b1f9e409c0178e350dde02e405e807d00460e42017c00108de18ec813864510d6005c3248a5d021e3f3c41781e1050a26f47f3852900fa0e440009027004739bc30e802f036e39c41768160802f00044178017176a191431d86490046409c1b584730086013c02481e104d60a140a58529072201f2011c001176a136c3248645002e20bc01884730086013c024802303c209ac1c48285200100c65da84db086a00045da864500a61924026826b03c2011c08784db0c7620bc01580311fce14a405480010c76423c77a87c911a2044a018cbb50c76011c2bb802b80021884309830480470144235402182de073c5b5401f8016000200ec5f3151e37d417d401988a20ae452982a2802700ac008806e801b1324261817e8003003427b8e410026003427b880d00020304056862d056a3e24085815c8027003427b880d00020304056862d056a3e2408585fd0f1a3dfc03d809102be3fb41ef807100da0074720804508c10036048807b00d605fc262880d0bfa000431680ad1ec2003400c880d000241a40b7400d80d605fc22586670002203415a85fd00f618b400981c100da00341ef850f003e3f6437d86f50ed23dfc33f8b1d20c6180c50e401f80d6004c010807a802701ac0bf844b00f61314000880d0bfa02b403881490ede02ec26d927309c20422007c4510572008c32380de80030004032807b02de004c00780ad101a007c315862902fe0074036401f803217f40e5824901d61ccc030400f8532003c053400180820194036801f000220340758629015a00c200fc01f00da042c000880d01d617f431480ad0ef21d2403d804b02ba0f7c0af404b82160004075817f07be003480f820f09b62ef44e185f31621007e03680ad00022034314801e8083019477291b90aea010416b8ea0808316cc82b80788073067475640379b0e02946c1401f81d6007c05d8c1c8063307400f402b804a0aec7b981b5151e46aa013c2a90c46038c75c402182fe042c26e84c5004201b401b802707be26cc2e787ff222e061c045844106ae05141fe8e1b0951008608584dd0026008402589b30b9e1ffc88b8187008a09fc82e83788043131426e8021088a00ac018863d00720514284810b0306022c21380c3001900e622284c5094a13842814031821613740c38145094a138409486390a0500ae01585a5015e0c24094402b8bf6008479f4027802601ec03680370096042c26785fb004201943c6807b1efe1d8c608814524f20064170800c804318ac0bf401d8ad60304057801902de072c0068165004e007a009c021003a20340098001045a00342d7801f02de009e1a180f7016d004e0008303004e15ac07b8012804700ac11280890b42107c0314021800215aa00ec0010031006e11180a88003000462b8039003a138400680210a1e169c314880d0bf205140938077003601fc01183df1eb10006000831700720c2c01880208073000400e8657063e0c7418184dd09da00e482480cf012e3b7c0c482ef027e13743288657174e14240ca90110afa2c1201cc001063a0c7c00e865106ea035a00ec01d09ba49ca00ec001062e0c2c010801d0063003404784c90c5217e42d38790803b0034010850f0b4e20342fc80d50122006e03b86290896006c1ef86bf11621d5427180668037020c3078de8800300842bf8303003a19a40aa834d001e07ac000911b1dda006c1278a2c800319a4890800f054a00842bf8155069a3f7c03486b1087603e40a98a2d007201043b98aa30b6e04e408f80310aba083c00040698446109421085eb0c2a006c04284df1b15007600680210b4e0c0c04c820f003a093c1268129012a01a427080b3019a05140938b2901e6021a066c303013200741278129041e093405984c9001a008428785a70bf203340b18ee0819b045c0c440b380422034006830309be03340938188812b02641078217003a093c18181291fbe003401085a70afe20342f6861505ee02dc0938167012901a632f80b30cc5007604c8217041e3f7c010880d001a0c0c0348095024e045c17b85f3056217b400e81510cba05040a683db0c72033c3c180970ece09b40c58f7b05850256107800d012a198433380cc812b003404a820f019a199c27780d7891e28ba066c0770a1e169c31485f90d7e407c1ef80cc812b143c2d386290bf2006c02080950cc6199c27080770d7e3d0c06640698132083c00680210a1e169c314880d0b6e161c3b38069028a049c06681710b09033604186a300fd01a6059800d004202642db83030b4e143c10785f91cbe12fc034825723a102ce00680210b4e143c04c820f0b6e17e4181863b0cce193406682f70be602cc00e40cd8cce003401085a70a1e17e409380b380ee397a04cc00d0042143c2d3830305f20bd40a281270be617b404c80cd0c7202ca066c65f0cba13842db879d16521ffc043409986060bd42f682f9024e051400680210a1e026431c865f0cba13842db816881330c0c09482f50bda17cc17c812702a6035c04c82d720422d1c4de80ef206a1b0409d4099819a0a2c0548662804308c4181816b00da16cc7728021043e02648dc81470aea41343ca80791fce0b5c74b8f071c1e))) (q (q (ReplayFast.packedGroup 6 0x5bc04e87ff08a2004402c800b1592005e271807303b2019403c400b800e05bc04e800b0ffe004427b85eb0242445c0e586a7061601cc02580830035002e003812102de2c9c00b8a80800f0284003816f003e012c2ae800b00a22ccc62f867905662af41ac81e30ec231941ab916700c200c2005c045001604e409a810b0096001c0b78059009200cc02e82b303960b2c37d87570aba007c0378067010e2af401a80c700fe018c1ab808500c210d404d4033899a020466a8032809305bc0e5855d00b201a448f80810cf21a9c16681d91c91002e003816f0016243c00b894a8017001c0b7800b002e01240d18b26802f072c025800f08ee0764238845106ae05742ae807300b2138c03c801706b2023203ccedb23420254359400782de0164509801f009629942ae80070c5629042918a68800f0114025806f02ba004409c80071afa036c47f8078813b020404e801f14c902763ff80110c5602043ac804b0aba2904291808c810701cc05c81a1042a04f2040c29b02dd006e00d808280cb48943374057947e486c2868ade80030004032402d8146015c073802d013a3ab40408c0d1d5100b604e80a3005a02946068ea48147099c02b800f009a11da02bc029002a0dc400f809d08d500de02b80368143002c487409d817a42b2015c02b1aaa067442140398072361a04dc00f00fa11bc21085f3022900c6007846f00621144048405b8242002c46f4017802e016a011c017004500062828000807b005c01e4099820a000204ac3690001024608180008013000400b8008811f000400b8530811b005c311408b89d60002043c0171959021685a80008107423c000407f802e20ea03dd027000101e6734800080ef188400040758c3e0002039c665000101c630e800080df1844000406d802e2dda035c01716e501a600b892880cf005c5c14065802e0ab2031c017170901862b8800080bf005c578405d802e2bca02cc0170551014e00b8a2680a3005c5bf404f802e2d0a026c1390089012e6b580008093005c5bd40458f160002021c00f0602055c23884770be61144229826706e21254026818d027a007480191f5042e08a2020c0290b72086c93e4031801e3e7c79e400b800200c401f800b15ae0564564403f91260002018cadf002e00c454940198032362a018c00100162b5c6b5855d15b60b7c018830b00021994308865d0b6e0b7c28685f900162b5c266816f15022ac407e8865249e284c3af8a8b018a37b2018c5f9001e37ac193862b0e2a00443a98b0308dd00be00b8a92805702946aa4027a4c22b8200bc82f0001003e0008d6b00021e2c0008017005618ec813861d001e119c1e580d3000220bc0ec82a903d1003e000861d0056005c0ec88b9105e0aa431d9027021e18ac26f84db08b612fc324800f007e00bc085812308d2046c09a80d323563e94018877d004e35f4159802305621f3c09680a280630764018800103b220bc15481c900fa064c0ad8a2901a23a1c7418e571c7e3a2c07a8e90806301740ad8030805f00bc239403f8002003c30e84df105e005c01581d911720aa431d9027021e18ac26d845b097e032405c80cb1f6e07c4050807d039202c41c882b110d2042c01380319d1e3a246bd833d1d19009e0ec88f71afa3e2464d8967011a2612007c0010056005c45c882f055218ec813810f0c56137c25f86ef00e60f3409c83c5026e11cc434800f017e0324065818f0a3607c403181a7021a009c47b8403180e2c8c0b6881d1bce00fc02c827301ba0cec2b7847d02f638740788e3a804f07642ae8de5004e14ac487400f8002187401580170c76409c2ae882f0002137c0878453235617cc2f788b9055218ac26d84bf0c9218ec275802321aa003c29e830b0062039430285fd02320f8c668403183b2379419280268047026c00d8f670151005e000863b0056409c26f84db0c9219144178023002e114c233846900621bbc03a822b0a0a0ab2018c13d0262032c7db837c8047000431d802b0c4a17ac011846d0796050a015c0010056137c26d86490c8a20bc21a8041002e1144233846900610106000863b1e9a1892018c0310dde017c2f3403180fa0e24065802f8d3e04f2015c02f09b6317c018804109b610d4087862b097e00ac0ac8a58805700040b78429105e0aa414d85b11a6200aa020c16f15622c340d18a408063000426d882f16f605645bf402f80021574087862b09b612fc417802f16f605645118ad716e203a4577402f800222e441785f9005622e456b8a610a5500ae31a871b065205642b74017802e00ac00081dd0c2201ba015c001002e008c26d846d0c7600ac08786490c8a297401886dd0dde490405c80bd005e04f2018c001002e008c31d86450c92297426d846d0056043c41785e704da04f46d58fe70a5200be05481312336409c055861d177214842cb90b480570004324863b0c8a20bc2f681b90c4207741a8813d020204c405c8fe7013a0782011c00108de19243228fcf08e621ac41780230f3636ac3ae86db04d9008e000878b0002008c239846f0c7604e4018802f005500c6000847307b200be30e80ee80470004237863b08e6008c7a986210c262eac09c830480470004011846f0c92191400b802f0c2618740188f4f020d00c603e8a67071d00be000802308de18ec2398625027201f4017812b0265) (ReplayFast.packedGroup 5 0x42000c0010019005600084c880270004614401180022932002c003000a012c0308062800b0004039806700da002c73d801100960014035855d02de133c0e78499029e2c9401d80690216013c3ad84dd00ba0c0c37f8509122e42c40c68439012e014a008c00100da45540284003803e000c62f80010006308c2408c3e800f000461140038016000c0b78001039e158c00f84c917aa10aa001c00102de158c001850d001a002c0e78099000d000e005816f0a1a158c0e78045013e110c223844903ca073c2b1860d056614341b1845d210a082c40b86f500aa1b3c381875f041203fc09782d3000609f42a180d91f72065c0d884110d29002e005816e801f15dc025400b95b60004007800b055601640ec802f0eb2012c01c855d00ca33bc00f800d15ae015c03d91548017000400f84c90096002c030808b002200e42ae926115c216cc18a8a8115be0b7c54f80e10c5618b468685b7006a2a2c1df83c70f4236d410f85170111004679b800f80022afa005c001024a000402585770aba007c00484c9004d001e625921a800b01ac2d680668003012c0078001002e013401080b508ed00060078001000a001c01e8019002a009402091f5117a007c000800f000a00dc003803d00320054020830b04360aec03980930b4a0c040ab807b037a1574009801d038a11bc238850b06ae042c05081e9053205bc6c090dd1d4e30747a2805e800b001c01e800100e6010c00f843500661d94018400180de01cc008800100ee003c00b8007007a0064012800b027a0484050400180de001c007803d0042000405c80bd1fe205cc0118070800300440009117014100060008007007a00840258577001e14640478011003e01bc076919b0122002c2ad813d0b86016c002801a8043003c026849508ee00b446d401180de008400880ed0052011c1b8402980de0044010919b0016008e0d9813c8023008400f806f00e6012c007846f08ee00c4008804d00fa10dc011402180de01cc03d8077001e005c003803d00320094014800b199601c41ab813d021605bc03780770aba044403a82c7039e008402486f516723c34033407582220b1437d86f50eae1c041878b3916d6019c634830d01fd01c6007801f00de01cc237807d00223edc011404982de073c6344045a40e42ba01cc075008900de0388044806b045c0d54033806e00e2015c5d30131006e21e802a802f011400783cb1e29002e0398720800f05bc00387ff002218ac00f800b00ba014c028802f0982021c399400b800e007c88b8357001629945998ad7009615741ac8c5e8017001c0b7809d0ffe114400880590016005c52c400b800e)) (q (ReplayFast.packedGroup 2 0x1400880091c7a486a004c04b02de002c2ae921b001222e2008c01f000e455462f4005803e003c0b78007001600340028ea7001245545304005801605bc0068629000a00246354005800a13440ec805919dd00362e981cf0131001e007800b000e012c2ae816f039e00ac00f801507ca073c08e80130012) (ReplayFast.packedGroup 1 0x200fc001800b18d2007c025855d02de0034631852317f90006007804b02de1574003800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25376 : (runProg 6 (evenMask 217) (s25376,get4 s25376 0) p25376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h44 h56 h64 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4255 u90 90) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R (R (R Z5187 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨Z1977,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6959,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2243 44),Z5958,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3333,Z7383,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),Z4933,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6394,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3572,Z7626,Z3572,Z3572⟩⟩,⟨⟨Z696,(R (R Z5074 u84 84) u90 90),Z696,Z696⟩,⟨Z1789,(R Z5638 u114 114),Z1789,Z1789⟩,⟨Z2725,(R (R Z6782 u16 16) u80 80),Z2725,Z2725⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1062,Z5237,Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R Z5775 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3118 u108 108),(R (R Z7068 u16 16) u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1205 u56 56),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2313,Z6047,Z2313,Z2313⟩,⟨Z3390,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z479 76),(R Z4964 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1600 u91 91),(R (R (R Z5475 u91 91) u107 107) u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2556 u114 114),Z6482,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3641,Z7826,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5095 u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R Z2770 u125 125),(R Z6808 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4348 u91 91) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1095,Z1095⟩,⟨Z2083,(R (R Z5805 u107 107) u114 114),Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R (R Z7189 u16 16) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4664 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R Z5380 u90 90),Z1296,Z1296⟩,⟨(R u62 Z2351 62),Z6190,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,Z7495,Z3489,Z3489⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R (R Z5018 u56 56) u120 120),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z6566 u28 28),Z2635,Z2635⟩,Z3733⟩,⟨⟨(R u65 Z854 65),(R (R Z5132 u84 84) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1850,Z1850⟩,⟨(R u127 Z2866 127),Z6858,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4107⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4459 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5292 u114 114),Z1121,Z1121⟩,⟨(R u44 Z2149 44),(R Z5841 u114 114),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7299 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4906 u84 84) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R (R Z6327 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3527,Z7533,Z3527,Z3527⟩⟩,⟨⟨Z646,(R (R Z5048 u56 56) u120 120),Z646,Z646⟩,⟨Z1729,(R Z5560 u114 114),Z1729,Z1729⟩,⟨Z2669,Z6719,Z2669,Z2669⟩,Z3789⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5155 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1908,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z1908,Z1908⟩,⟨(R u121 Z2949 121),Z6930,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4274 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z992 u28 28),(R (R Z5197 u90 90) u102 102),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1987 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6981,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4566 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5336 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2248 44),Z5986,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3353,(R (R Z7403 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z436,(R Z4945 u90 90),Z436,Z436⟩,⟨(R u126 Z1546 126),(R (R (R Z5458 u91 91) u102 102) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6406,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3591,Z7660,Z3591,Z3591⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1813 u107 107),(R (R Z5650 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2743,Z6793,Z2743,Z2743⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4330 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R Z5247 u102 102),Z1072,Z1072⟩,⟨Z2041,(R (R Z5783 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7073 u16 16) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4623,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5365 u90 90) u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2320,Z6078,Z2320,Z2320⟩,⟨Z3424,(R (R Z7463 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z493,(R (R Z4988 u56 56) u120 120),Z493,Z493⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5479 u91 91) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2581,(R Z6494 u28 28),Z2581,Z2581⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1829 44),(R (R Z5674 u107 107) u114 114),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2780 62),Z6813,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4371,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),Z5272,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2093 57),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),Z7204,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),Z6271,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,Z7505,Z3503,Z3503⟩⟩,⟨⟨Z609,(R (R Z5023 u107 107) u114 114),Z609,Z609⟩,⟨(R u65 Z1694 65),Z5525,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,Z6646,Z2644,Z2644⟩,Z3739⟩,⟨⟨Z873,(R (R Z5140 u84 84) u102 102),Z873,Z873⟩,⟨Z1857,Z5703,Z1857,Z1857⟩,⟨(R u57 Z2935 57),Z6876,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4516 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1126,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1126,Z1126⟩,⟨Z2169,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2169,Z2169⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7308,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4912 u84 84) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1475,(R (R Z5425 u91 91) u114 114),Z1475,Z1475⟩,⟨(R u127 Z2430 127),Z6351,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3533,Z7546,Z3533,Z3533⟩⟩,⟨⟨Z651,(R (R Z5058 u84 84) u91 91),Z651,Z651⟩,⟨Z1740,(R Z5573 u114 114),Z1740,Z1740⟩,⟨Z2680,Z6735,Z2680,Z2680⟩,Z3806⟩,⟨⟨Z940,(R Z5165 u84 84),Z940,Z940⟩,⟨(R Z1919 u102 102),(R Z5728 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),(R (R Z6934 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4279 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z5201 u90 90),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7003,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z269,Z4576,Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5346 u90 90) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2256 44),Z6006,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3373,(R (R Z7408 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z457,(R Z4950 u90 90),Z457,Z457⟩,⟨Z1559,(R Z5465 u91 91),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z6430,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7774,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5083 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R (R Z5657 u102 102) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2751,Z6797,Z2751,Z2751⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4335 u91 91) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5252 u114 114),Z1076,Z1076⟩,⟨Z2061,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2061,Z2061⟩,⟨(R u62 Z3182 62),(R (R Z7077 u16 16) u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4638 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1235,Z1235⟩,⟨Z2334,Z6122,Z2334,Z2334⟩,⟨Z3445,(R (R Z7476 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5006 u102 102) u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1654,(R Z5489 u91 91),Z1654,Z1654⟩,⟨Z2586,Z6513,Z2586,Z2586⟩,Z3677⟩,⟨⟨Z833,(R (R Z5109 u84 84) u114 114),Z833,Z833⟩,⟨(R u44 Z1833 44),(R Z5681 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2792 62),Z6822,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4387 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R Z5277 u107 107),Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z5824 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3247 127),Z7225,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z334,(R (R Z4700 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5393 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2367 62),(R (R Z6305 u16 16) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3512,Z7513,Z3512,Z3512⟩⟩,⟨⟨Z625,(R (R Z5033 u56 56) u120 120),Z625,Z625⟩,⟨(R u65 Z1701 65),(R (R Z5536 u102 102) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,Z6667,Z2649,Z2649⟩,Z3775⟩,⟨⟨Z882,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z882,Z882⟩,⟨(R Z1866 u108 108),(R (R Z5711 u102 102) u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2941 57),Z6918,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4147 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4527 u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1132 7),Z5308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u108 108),(R (R Z5863 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4917 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5437 u91 91) u114 114),Z1487,Z1487⟩,⟨(R u127 Z2441 127),(R Z6363 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5063 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5601 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2700,Z6750,Z2700,Z2700⟩,Z3830⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5172 u84 84) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1923,(R Z5734 u102 102),Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R (R Z6939 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4288 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R Z5216 u91 91) u114 114),Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z5770,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u44 Z3079 44),Z7024,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z290,(R Z4592 u107 107),Z290,Z290⟩,⟨Z1182,(R (R Z5354 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6026,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3382,(R (R Z7417 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u12 12),(R Z4958 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u127 Z1588 127),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5089 u84 84) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,(R Z5663 u107 107),Z1821,Z1821⟩,⟨Z2761,Z6801,Z2761,Z2761⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4343 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1086,(R (R Z5259 u102 102) u107 107),Z1086,Z1086⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u126 Z3201 126),(R Z7131 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4652 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5375 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u125 125),Z6162,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z586 76),Z5013,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1659,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1659,Z1659⟩,⟨Z2620,(R Z6542 u28 28),Z2620,Z2620⟩,Z3713⟩,⟨⟨(R u65 Z847 65),(R (R Z5121 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R (R Z5690 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2848 u56 56),Z6834,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4412 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1114,Z1114⟩,⟨(R Z2131 u107 107),Z5833,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u127 Z3257 127),(R (R Z7294 u16 16) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4723 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R Z5401 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R (R Z6318 u16 16) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,Z7517,Z3521,Z3521⟩⟩,⟨⟨Z632,(R Z5042 u114 114),Z632,Z632⟩,⟨Z1718,(R Z5545 u114 114),Z1718,Z1718⟩,⟨Z2663,Z6710,Z2663,Z2663⟩,Z3782⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5150 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1870 u108 108),(R (R Z5717 u102 102) u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2945 57),(R Z6922 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4540 u102 102),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2194 44),Z5883,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3323,Z7338,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4926 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),(R (R Z5445 u91 91) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2459 44),Z6374,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩,⟨⟨Z684,(R Z5069 u84 84),Z684,Z684⟩,⟨Z1768,(R (R Z5619 u107 107) u114 114),Z1768,Z1768⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6764 u16 16) u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3841⟩,⟨⟨Z974,(R (R Z5179 u84 84) u114 114),Z974,Z974⟩,⟨Z1937,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6950,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4259 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z983,(R (R (R Z5190 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨(R u7 Z1981 7),(R Z5754 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5329 u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2244 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3341,(R (R Z7398 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1536 126),(R (R Z5454 u91 91) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6395,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3574,Z7637,Z3574,Z3574⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5075 u84 84) u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1792,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1792,Z1792⟩,⟨Z2735,(R (R Z6786 u16 16) u80 80),Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,Z5240,Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3119,(R (R Z7069 u16 16) u80 80),Z3119,Z3119⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1210,(R Z5361 u90 90),Z1210,Z1210⟩,⟨Z2316,Z6050,Z2316,Z2316⟩,⟨Z3413,(R (R Z7455 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z481 76),(R Z4968 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,(R (R Z5476 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2567,Z6486,Z2567,Z2567⟩,⟨Z3642,Z7848,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1826 44),Z5668,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2771 u125 125),Z6810,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R Z5268 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R (R Z7196 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4674 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5383 u90 90) u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6226,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z5019,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u1 Z1678 1),(R (R Z5518 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2637,Z6595,Z2637,Z2637⟩,Z3735⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R Z5696 u114 114),Z1851,Z1851⟩,⟨(R u127 Z2868 127),Z6861,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4483,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,Z5294,Z1123,Z1123⟩,⟨(R u44 Z2151 44),(R (R Z5844 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7300 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4908 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,(R (R Z6330 u16 16) u80 80),Z2402,Z2402⟩,⟨Z3528,Z7539,Z3528,Z3528⟩⟩,⟨⟨Z647,(R (R Z5051 u56 56) u120 120),Z647,Z647⟩,⟨Z1732,Z5562,Z1732,Z1732⟩,⟨Z2670,Z6720,Z2670,Z2670⟩,Z3801⟩,⟨⟨Z917,(R (R Z5158 u84 84) u107 107),Z917,Z917⟩,⟨Z1909,(R (R Z5723 u102 102) u107 107),Z1909,Z1909⟩,⟨(R u121 Z2951 121),Z6931,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4275 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z994 u28 28),(R Z5198 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1990 7),(R Z5759 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6986,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R Z4567 u114 114),Z247,Z247⟩,⟨(R u71 Z1165 71),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2250 44),(R Z5990 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3355,(R (R Z7404 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z440,(R (R Z4946 u90 90) u114 114),Z440,Z440⟩,⟨Z1553,(R (R Z5460 u91 91) u102 102),Z1553,Z1553⟩,⟨Z2507,Z6418,Z2507,Z2507⟩,⟨Z3593,Z7665,Z3593,Z3593⟩⟩,⟨⟨Z703,(R (R Z5080 u84 84) u90 90),Z703,Z703⟩,⟨Z1814,(R Z5653 u102 102),Z1814,Z1814⟩,⟨Z2744,Z6794,Z2744,Z2744⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4331 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,Z5248,Z1073,Z1073⟩,⟨Z2052,(R (R Z5786 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4627 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5366 u90 90) u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2323,Z6079,Z2323,Z2323⟩,⟨Z3425,(R (R Z7468 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨Z1633,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1633,Z1633⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R (R Z5100 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z5676 u107 107),Z1830,Z1830⟩,⟨(R u62 Z2781 62),Z6816,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5273,Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5817 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7207,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z6286,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩,⟨⟨Z611,(R (R (R Z5026 u56 56) u107 107) u120 120),Z611,Z611⟩,⟨(R u65 Z1695 65),(R (R Z5529 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z6647,Z2645,Z2645⟩,Z3741⟩,⟨⟨Z875,(R (R Z5141 u84 84) u102 102),Z875,Z875⟩,⟨Z1860,(R (R Z5705 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u57 Z2936 57),(R (R Z6886 u16 16) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4520 u102 102) u107 107),Z164,Z164⟩,⟨Z1127,(R Z5301 u114 114),Z1127,Z1127⟩,⟨Z2171,(R (R (R Z5857 u56 56) u114 114) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3302 126),Z7309,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4913 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1481,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1481,Z1481⟩,⟨Z2431,Z6354,Z2431,Z2431⟩,⟨Z3534,Z7547,Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z5059 u84 84),Z652,Z652⟩,⟨Z1753,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1753,Z1753⟩,⟨Z2681,Z6737,Z2681,Z2681⟩,Z3823⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5166 u84 84) u114 114),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1920 u102 102),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2956 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4283 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z7009,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R (R Z4578 u56 56) u120 120),Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2259 44),Z6010,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3375,(R (R Z7409 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z459,(R (R Z4955 u91 91) u102 102),Z459,Z459⟩,⟨Z1581,(R Z5466 u91 91),Z1581,Z1581⟩,⟨(R u57 Z2521 57),Z6438,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,Z7798,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,(R Z5659 u102 102),Z1818,Z1818⟩,⟨Z2755,Z6798,Z2755,Z2755⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4336 u91 91) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z5254,Z1077,Z1077⟩,⟨Z2074,(R Z5794 u107 107),Z2074,Z2074⟩,⟨(R u62 Z3191 62),Z7096,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4639 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5371 u90 90) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨Z3446,(R (R Z7477 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z574 76),(R Z5008 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1655 u80 80),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2613,Z6514,Z2613,Z2613⟩,Z3689⟩,⟨⟨(R u65 Z840 65),(R Z5111 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z5683,Z1834,Z1834⟩,⟨(R u126 Z2807 126),Z6831,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4391,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5278 u107 107),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3254 127),Z7242,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4711 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2368 62),(R (R Z6306 u16 16) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3515,Z7514,Z3515,Z3515⟩⟩,⟨⟨Z628,(R Z5036 u114 114),Z628,Z628⟩,⟨(R u65 Z1703 65),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6682,Z2658,Z2658⟩,Z3776⟩,⟨⟨Z884,(R (R Z5146 u84 84) u102 102),Z884,Z884⟩,⟨Z1867,(R Z5713 u102 102),Z1867,Z1867⟩,⟨(R u57 Z2942 57),Z6919,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4148 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4528 u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1135 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u108 108),(R (R Z5866 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,(R Z7333 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1490,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1490,Z1490⟩,⟨(R u127 Z2443 127),Z6366,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3550,Z7582,Z3550,Z3550⟩⟩,⟨⟨(R Z677 u30 30),(R Z5065 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5605 u56 56) u102 102) u120 120),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6751,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3833⟩,⟨⟨(R Z969 u91 91),(R Z5174 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R (R Z6940 u16 16) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4291 u90 90) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7026,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4598 u107 107) u114 114),Z294,Z294⟩,⟨Z1193,(R Z5356 u90 90),Z1193,Z1193⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z6041 u16 16) u80 80),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3384,(R (R Z7428 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z470 76),(R Z4959 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u127 Z1589 127),(R Z5471 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,Z7815,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5091 u84 84) u91 91) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z5664,Z1822,Z1822⟩,⟨(R Z2766 u125 125),Z6804,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5260 u102 102),Z1088,Z1088⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5800 u107 107),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z7173 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4660,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5376 u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2346 u125 125),Z6166,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3456,(R Z7491 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5014,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6546 u28 28),Z2623,Z2623⟩,Z3715⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1838 44),Z5691,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6837,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4431,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5283 u107 107),Z1115,Z1115⟩,⟨Z2136,(R (R Z5835 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7295 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4724 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1459,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1459,Z1459⟩,⟨(R u126 Z2386 126),(R (R Z6322 u16 16) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,Z7519,Z3522,Z3522⟩⟩,⟨⟨Z635,(R Z5043 u114 114),Z635,Z635⟩,⟨Z1723,(R (R Z5548 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2665,Z6711,Z2665,Z2665⟩,Z3783⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5151 u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1871,(R (R Z5718 u102 102) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6923,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2196 44),(R Z5915 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z5447 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2482,Z6378,Z2482,Z2482⟩,⟨Z3568,Z7612,Z3568,Z3568⟩⟩,⟨⟨Z686,(R (R (R Z5070 u56 56) u84 84) u120 120),Z686,Z686⟩,⟨Z1771,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6779 u16 16) u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3854⟩,⟨⟨Z976,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z976,Z976⟩,⟨Z1945,(R (R Z5741 u102 102) u114 114),Z1945,Z1945⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6953,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4263 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R (R Z5193 u90 90) u91 91),Z986,Z986⟩,⟨(R u7 Z1984 7),(R (R Z5755 u107 107) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z6975,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4559,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5330 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2245 44),Z5974,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3351,(R (R Z7399 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4941 u90 90) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5456 u91 91) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2504 u80 80),Z6398,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3575,(R Z7646 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1794,(R (R Z5644 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2740,(R (R Z6787 u16 16) u80 80),Z2740,Z2740⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4315 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R Z5241 u114 114),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z5777 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u108 108),(R (R Z7070 u16 16) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R (R Z5363 u90 90) u102 102),Z1222,Z1222⟩,⟨Z2318,Z6055,Z2318,Z2318⟩,⟨Z3417,(R (R Z7461 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z484,Z4971,Z484,Z484⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5477 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6487,Z2570,Z2570⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R (R Z5097 u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1827 44),(R (R Z5669 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2772,Z6811,Z2772,Z2772⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u30 30),Z5269,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7202,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5384 u90 90) u107 107) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z6227,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,Z7499,Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z5021 u107 107),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5522,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,Z6602,Z2640,Z2640⟩,Z3737⟩,⟨⟨Z859,(R (R Z5138 u84 84) u102 102),Z859,Z859⟩,⟨Z1854,(R (R Z5699 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u127 Z2869 127),Z6864,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4502 u56 56) u120 120),Z141,Z141⟩,⟨Z1124,(R (R Z5295 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2161,(R (R Z5847 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4910 u84 84) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R Z5421 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,(R (R Z6342 u16 16) u80 80),Z2412,Z2412⟩,⟨Z3530,Z7540,Z3530,Z3530⟩⟩,⟨⟨Z649,(R (R Z5054 u56 56) u120 120),Z649,Z649⟩,⟨Z1734,(R Z5566 u114 114),Z1734,Z1734⟩,⟨Z2674,Z6723,Z2674,Z2674⟩,Z3803⟩,⟨⟨Z926,(R (R (R Z5159 u84 84) u107 107) u114 114),Z926,Z926⟩,⟨Z1911,(R Z5725 u102 102),Z1911,Z1911⟩,⟨(R u121 Z2952 121),(R (R Z6932 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4276 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z996 u28 28),(R (R Z5199 u90 90) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1993 7),Z5761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6993 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z267,Z4570,Z267,Z267⟩,⟨(R u71 Z1167 71),(R (R Z5341 u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2253 44),Z5998,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3357,(R (R Z7405 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z446,(R Z4947 u90 90),Z446,Z446⟩,⟨Z1554,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6419,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7695 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5081 u84 84) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1815 u107 107),(R (R Z5654 u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2748,Z6795,Z2748,Z2748⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4332 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,(R Z5249 u107 107),Z1074,Z1074⟩,⟨(R Z2053 u56 56),(R (R Z5790 u107 107) u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7075 u16 16) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4635,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5367 u90 90) u102 102) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2325,Z6095,Z2325,Z2325⟩,⟨Z3427,(R (R Z7469 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4999 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1637,(R Z5486 u91 91),Z1637,Z1637⟩,⟨Z2584,Z6506,Z2584,Z2584⟩,Z3672⟩,⟨⟨(R u1 Z821 1),(R Z5102 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1831,Z1831⟩,⟨(R u62 Z2789 62),Z6818,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4379 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5274 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2105,Z5819,Z2105,Z2105⟩,⟨(R u127 Z3245 127),Z7210,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4698 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5390 u90 90),Z1358,Z1358⟩,⟨(R u62 Z2364 62),(R (R Z6294 u16 16) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3506,Z7507,Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z5030 u114 114),Z620,Z620⟩,⟨(R u65 Z1698 65),Z5530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6650,Z2646,Z2646⟩,Z3756⟩,⟨⟨Z877,(R (R (R Z5142 u84 84) u102 102) u114 114),Z877,Z877⟩,⟨Z1863,(R Z5709 u102 102),Z1863,Z1863⟩,⟨(R u57 Z2938 57),Z6901,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4523 u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1128,(R (R Z5304 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2180,(R Z5858 u114 114),Z2180,Z2180⟩,⟨(R u126 Z3303 126),Z7314,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨Z1484,(R (R Z5432 u91 91) u102 102),Z1484,Z1484⟩,⟨(R u127 Z2435 127),Z6358,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,Z7567,Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z5060 u84 84),Z657,Z657⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5581 u56 56) u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2682,Z6746,Z2682,Z2682⟩,Z3824⟩,⟨⟨(R Z966 u84 84),(R Z5168 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u102 102),(R Z5730 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2957 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4284 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z5206 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z5766,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7010,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z285,(R (R Z4579 u56 56) u120 120),Z285,Z285⟩,⟨(R u71 Z1174 71),(R (R Z5352 u90 90) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2263 44),Z6018,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3378,(R (R Z7412 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z460,(R Z4956 u91 91),Z460,Z460⟩,⟨Z1582,(R (R Z5467 u91 91) u114 114),Z1582,Z1582⟩,⟨(R u57 Z2522 57),Z6442,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,Z7801,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5086 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1819,Z1819⟩,⟨Z2757,Z6799,Z2757,Z2757⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4339 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5255 u56 56) u120 120),Z1079,Z1079⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5796 u107 107) u114 114),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7105,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4640 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R Z5373 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u125 125),Z6138,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,(R (R Z7478 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1656 u80 80),(R Z5492 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2617,Z6526,Z2617,Z2617⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1835 44),(R (R Z5684 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),Z6832,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4399 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R (R Z5279 u107 107) u114 114),Z1109,Z1109⟩,⟨(R u121 Z2126 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3255 127),(R Z7251 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4712 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R (R Z5397 u90 90) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),(R (R Z6307 u16 16) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,Z7515,Z3517,Z3517⟩⟩,⟨⟨Z629,Z5038,Z629,Z629⟩,⟨(R u65 Z1704 65),Z5543,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6683,Z2660,Z2660⟩,Z3778⟩,⟨⟨Z887,(R (R Z5148 u84 84) u107 107),Z887,Z887⟩,⟨(R Z1868 u108 108),(R (R (R Z5714 u56 56) u102 102) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2943 57),Z6920,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4531 u102 102) u114 114),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1137 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R (R Z5869 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3319,Z7335,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4919 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R (R Z5443 u91 91) u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2449 u107 107),Z6370,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,Z7586,Z3563,Z3563⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5066 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5611 u114 114),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6753,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3835⟩,⟨⟨Z971,(R (R (R Z5175 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨Z1931,(R Z5736 u102 102),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6941 u16 16) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4294 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R Z5220 u91 91),Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z5772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,(R (R Z7038 u16 16) u80 80),Z3106,Z3106⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4600 u107 107) u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1194,(R (R Z5357 u90 90) u114 114),Z1194,Z1194⟩,⟨Z2295,(R (R Z6043 u16 16) u80 80),Z2295,Z2295⟩,⟨Z3385,(R (R Z7438 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z473,(R (R Z4960 u91 91) u114 114),Z473,Z473⟩,⟨(R u127 Z1594 127),(R (R Z5473 u91 91) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2550 121),Z6462,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7817,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5092 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1823 44),Z5665,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2767 u125 125),Z6806,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4346 u91 91) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,(R (R Z5262 u102 102) u114 114),Z1089,Z1089⟩,⟨(R Z2081 u120 120),(R (R Z5803 u107 107) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),(R Z7178 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4662 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5378 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),(R (R Z6174 u16 16) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,Z7492,Z3458,Z3458⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z5015 u114 114),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R Z6562 u28 28),Z2630,Z2630⟩,Z3725⟩,⟨⟨(R u65 Z851 65),(R (R Z5127 u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,(R Z5693 u114 114),Z1845,Z1845⟩,⟨(R u127 Z2862 127),(R Z6846 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,Z5288,Z1118,Z1118⟩,⟨Z2145,(R Z5839 u114 114),Z2145,Z2145⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7296 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4904 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R (R Z5406 u90 90) u114 114),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R (R Z6325 u16 16) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7520,Z3524,Z3524⟩⟩,⟨⟨Z641,(R (R (R Z5044 u56 56) u114 114) u120 120),Z641,Z641⟩,⟨Z1724,(R (R Z5553 u107 107) u114 114),Z1724,Z1724⟩,⟨Z2666,(R (R Z6716 u16 16) u80 80),Z2666,Z2666⟩,Z3784⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5153 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1873,(R (R (R Z5719 u102 102) u107 107) u114 114),Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z6925,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2198 44),Z5947,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),(R (R Z5448 u91 91) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2488,Z6379,Z2488,Z2488⟩,⟨Z3569,Z7613,Z3569,Z3569⟩⟩,⟨⟨Z687,(R Z5071 u84 84),Z687,Z687⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6780 u16 16) u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3858⟩,⟨⟨Z977,(R (R Z5181 u84 84) u114 114),Z977,Z977⟩,⟨Z1949,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6954,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4271 u90 90) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z5195 u90 90),Z989,Z989⟩,⟨(R u7 Z1986 7),(R Z5757 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z6976,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4564,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5332 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2247 44),Z5978,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3352,(R (R Z7400 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R Z4942 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R (R Z5457 u91 91) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6402,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3589,(R Z7650 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5078 u84 84) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1797,(R (R Z5647 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2741,(R (R Z6788 u16 16) u80 80),Z2741,Z2741⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4327 u91 91) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5244 u56 56) u120 120),Z1070,Z1070⟩,⟨Z2030,(R (R Z5780 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z3123 u108 108),(R (R Z7071 u16 16) u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4614 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2319,Z6058,Z2319,Z2319⟩,⟨Z3422,(R (R Z7462 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z491 u90 90),(R Z4980 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6490,Z2576,Z2576⟩,Z3647⟩,⟨⟨Z811,(R (R Z5098 u84 84) u91 91),Z811,Z811⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R u62 Z2777 62),Z6812,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R Z5271 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2091 57),(R Z5812 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),Z7203,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5386 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6245,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z7503,Z3501,Z3501⟩⟩,⟨⟨Z602,(R Z5022 u107 107),Z602,Z602⟩,⟨(R u65 Z1692 65),(R Z5523 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z6622,Z2642,Z2642⟩,Z3738⟩,⟨⟨Z864,(R (R (R Z5139 u84 84) u102 102) u107 107),Z864,Z864⟩,⟨Z1856,(R (R Z5702 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2874 u120 120),Z6867,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4515 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1125,(R Z5299 u114 114),Z1125,Z1125⟩,⟨Z2167,(R (R Z5850 u56 56) u120 120),Z2167,Z2167⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7302 u16 16) u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4911 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1474,(R Z5424 u91 91),Z1474,Z1474⟩,⟨Z2429,Z6350,Z2429,Z2429⟩,⟨Z3531,Z7541,Z3531,Z3531⟩⟩,⟨⟨Z650,(R (R Z5057 u84 84) u90 90),Z650,Z650⟩,⟨Z1735,(R (R Z5569 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2675,Z6724,Z2675,Z2675⟩,Z3805⟩,⟨⟨Z938,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z938,Z938⟩,⟨Z1914,(R (R Z5726 u102 102) u114 114),Z1914,Z1914⟩,⟨(R u121 Z2953 121),(R (R Z6933 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5200 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5762 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z6999 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z268,Z4575,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5342 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2254 44),Z6002,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3359,(R (R Z7406 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z450,(R (R (R Z4949 u56 56) u90 90) u120 120),Z450,Z450⟩,⟨Z1558,(R (R Z5462 u91 91) u102 102),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z6422,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7705,Z3596,Z3596⟩⟩,⟨⟨Z705,(R (R (R Z5082 u84 84) u90 90) u114 114),Z705,Z705⟩,⟨(R Z1816 u107 107),(R Z5655 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2749,(R Z6796 u28 28),Z2749,Z2749⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4334 u91 91) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5251,Z1075,Z1075⟩,⟨(R Z2055 u56 56),(R Z5792 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3181 62),(R (R Z7076 u16 16) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4636,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5368 u90 90) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,Z6118,Z2332,Z2332⟩,⟨Z3441,(R (R Z7474 u16 16) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z515 u12 12),(R Z5005 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1643,(R (R Z5488 u91 91) u114 114),Z1643,Z1643⟩,⟨Z2585,Z6510,Z2585,Z2585⟩,Z3675⟩,⟨⟨(R u1 Z823 1),(R Z5105 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1832 44),(R Z5678 u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2790 62),Z6821,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4383,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,Z5275,Z1106,Z1106⟩,⟨(R u121 Z2115 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3246 127),Z7216,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4699 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R Z5391 u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),(R (R Z6302 u16 16) u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3509,(R Z7512 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z621,Z5032,Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z5534 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6666,Z2647,Z2647⟩,Z3763⟩,⟨⟨Z879,(R (R Z5144 u84 84) u102 102),Z879,Z879⟩,⟨(R Z1865 u108 108),(R Z5710 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4524 u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1129,(R (R Z5307 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2183 u108 108),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4915 u84 84) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z5436 u91 91),Z1485,Z1485⟩,⟨(R u127 Z2437 127),Z6359,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3546,(R Z7578 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5062 u84 84) u102 102),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1760 u102 102),(R (R Z5584 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2686,(R (R Z6749 u16 16) u80 80),Z2686,Z2686⟩,Z3825⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1922 u102 102),(R (R Z5732 u102 102) u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2961 121),(R (R Z6938 u16 16) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4286 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R Z5215 u91 91),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z5768 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7016,Z3071,Z3071⟩⟩,⟨⟨Z287,Z4582,Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5353 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6022,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3380,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4957 u91 91) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 Z1583 127),(R Z5468 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2544 121),Z6443,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,Z7806,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5088 u84 84) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1820 44),(R Z5661 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2758,Z6800,Z2758,Z2758⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5258 u102 102),Z1082,Z1082⟩,⟨(R Z2078 u102 102),(R Z5798 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3200 126),Z7126,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4651 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R Z5374 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u125 125),Z6146,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,Z7489,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z580 76),(R Z5012 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1658 u80 80),(R (R Z5494 u91 91) u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2619,(R Z6538 u28 28),Z2619,Z2619⟩,Z3703⟩,⟨⟨(R u65 Z845 65),(R Z5117 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1836 44),Z5689,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2825,Z6833,Z2825,Z2825⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R Z5281 u107 107),Z1112,Z1112⟩,⟨(R u121 Z2128 121),(R (R Z5832 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3256 127),(R (R Z7293 u16 16) u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4722 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2380 126),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z7516,Z3519,Z3519⟩⟩,⟨⟨Z631,(R (R Z5039 u56 56) u120 120),Z631,Z631⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨Z2661,Z6702,Z2661,Z2661⟩,Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5149 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1869 u108 108),(R Z5715 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2944 57),Z6921,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4532 u102 102) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2188 u108 108),Z5875,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R Z5444 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,Z6371,Z2454,Z2454⟩,⟨Z3564,(R Z7595 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z5068 u84 84),Z683,Z683⟩,⟨Z1765,(R (R Z5614 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6757,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3837⟩,⟨⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨Z1935,(R (R Z5739 u102 102) u114 114),Z1935,Z1935⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6947,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,Z5231,Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z5774 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,Z7047,Z3115,Z3115⟩⟩,⟨⟨(R Z296 u102 102),(R Z4602 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1203,(R Z5359 u90 90),Z1203,Z1203⟩,⟨Z2310,Z6046,Z2310,Z2310⟩,⟨Z3388,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u127 Z1595 127),(R (R Z5474 u91 91) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2551 121),Z6466,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z7825,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R Z5666 u114 114),Z1824,Z1824⟩,⟨(R Z2769 u125 125),Z6807,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4347 u91 91) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1092,(R Z5264 u102 102),Z1092,Z1092⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u126 Z3204 126),(R (R Z7188 u16 16) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4663 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2348,Z6178,Z2348,Z2348⟩,⟨Z3477,Z7494,Z3477,Z3477⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5017,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u1 Z1668 1),(R Z5504 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R Z6563 u28 28),Z2632,Z2632⟩,Z3729⟩,⟨⟨(R u65 Z853 65),(R Z5128 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,(R Z5694 u114 114),Z1847,Z1847⟩,⟨(R u127 Z2865 127),Z6856,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4443,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z5289 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u44 Z2147 44),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7298 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4905 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1464,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1464,Z1464⟩,⟨(R u126 Z2393 126),(R (R Z6326 u16 16) u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,(R Z7529 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z644,(R Z5045 u114 114),Z644,Z644⟩,⟨Z1726,Z5559,Z1726,Z1726⟩,⟨Z2668,Z6717,Z2668,Z2668⟩,Z3786⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1879,(R (R Z5721 u102 102) u107 107),Z1879,Z1879⟩,⟨(R u57 Z2948 57),Z6926,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3327,Z7375,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R Z4931 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R Z5450 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u108 108),Z6390,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3570,Z7625,Z3570,Z3570⟩⟩,⟨⟨Z695,(R (R (R Z5073 u84 84) u90 90) u91 91),Z695,Z695⟩,⟨Z1788,(R (R Z5635 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2719,(R (R Z6781 u16 16) u80 80),Z2719,Z2719⟩,Z3859⟩,⟨⟨Z980,(R (R (R Z5184 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨Z1950,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1950,Z1950⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6957,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25376 ok25376)
