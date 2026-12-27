import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 5903624713299868942348) (lf 90117)) (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 954865381221548086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930564976683) (lf 1103486371706159116) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 1071939182068957206) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 1026915279751708712) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 7527172404258653405242) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130534358689366042) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 119856968712216) (lf 999900283486847014) (lf 954846693886673028)) (node (lf 1387172460461588500) (lf 1117012562409111592) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 8486457146985404858440) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 134701315325990) (lf 2089087) (lf 2089087))) (node (node (lf 4228128799) (lf 11543085096) (lf 4228128799) (lf 4228128799)) (node (lf 1144019871287689374) (lf 9371954890327439704108) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1153045214564941984) (lf 9150612004428334268512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293467) (lf 1130534361507938372) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3440987) (lf 693631315408535564) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 126457259802696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646729) (lf 1144019866924613686) (lf 1646729) (lf 1646729)) (node (lf 1941733) (lf 1130494775867523092) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 3539327) (lf 747685506053357600) (lf 1433745)) (node (lf 3154468903) (lf 102258474139688) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 8043735281518988918842) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 1103492970118201376) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 1035911484024356888) (lf 999892582073565226) (lf 10671546515)) (node (lf 136352328261784) (lf 94561624293420) (lf 136352328261784) (lf 136352328261784)) (node (lf 1810525) (lf 9150611991234194735176) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 1130525563669954602) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966579351) (lf 11543167020) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171361) (lf 864793387331960884) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139018789) (lf 138000118751274) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162411) (lf 1130534363252768862) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 5903633724897170210836) (lf 13221568645)) (node (lf 57727112224777) (lf 14227947604) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631403723) (lf 1026937269984591926) (lf 14631403723) (lf 14631403723)) (node (lf 17114718439) (lf 1130493676490096662) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187977) (lf 15435874315) (lf 828753601907441700) (lf 1187977)) (node (lf 8781505959783715651750) (lf 1035930175722176552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364884) (lf 9372062984415078187066) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693419988130267224) (lf 134702523777060) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88520954929289) (lf 864774695634255896) (lf 104465953521726) (lf 88520954929289)) (node (lf 105015911276699) (lf 1026915279751790636) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 9150593979034708475980) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 134701986414640) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454617) (lf 13422362676) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 1008916274136809524) (lf 14161584323) (lf 14161584323)) (node (lf 57731273482279) (lf 1103478674856214536) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424565) (lf 720650713075810312) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 81370840498196) (lf 79791760605869319544422404)) (node (lf 102266259726498) (lf 136354743648356) (lf 102266259726498) (lf 102266259726498)) (node (lf 15906480269) (lf 1144039658134208566) (lf 15906480269) (lf 15906480269)) (node (lf 1007667) (lf 1130534358420930582) (lf 1007667) (lf 1007667))) (node (node (lf 12013723795) (lf 864793387331960839) (lf 1071957877390688292) (lf 12013723795)) (node (lf 12953460909) (lf 954875276826345512) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865689) (lf 9150593972437638709312) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711434936395595868) (lf 1103475378334548006) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10404224882845061103626) (lf 9371846792941266337816) (lf 130849266532440) (lf 10404224882845061103626)) (node (lf 34638576148527) (lf 9150485875051465343020) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587295) (lf 9371954912317672259668) (lf 17114587295) (lf 17114587295)) (node (lf 3260687) (lf 1130511271360757822) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 15033172022) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1117009263874179124) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 1103463281961631756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244351) (lf 765686709349597192) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286727) (lf 3490125) (lf 6493920523659648335884) (lf 286727)) (node (lf 94569074278532) (lf 119859653066816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646787) (lf 1035930175722176566) (lf 1646787) (lf 1646787)) (node (lf 58830516477995) (lf 1130514566540247052) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 94567664820356) (lf 3391869) (lf 747682206444732442) (lf 94567664820356)) (node (lf 103915460010125) (lf 3624304680) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 8412616119798322495546) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 1130494776672829472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 116558434312324) (lf 10201415704) (lf 8191264187117543702566) (lf 116558434312324)) (node (lf 34638307581975) (lf 123152416636968) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 8265123239698251857992) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529086) (lf 1130534359494672422) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375596059) (lf 12885426216) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1035922479409578028) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 9372063005305799114848) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 1130525565817438282) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 828753600296828940) (lf 1409359877)) (node (lf 126455515504802) (lf 116561923440716) (lf 126455515504802) (lf 126455515504802)) (node (lf 50032947060803) (lf 1008916274136809526) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 138001058529300) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 442379) (lf 792721502327144480) (lf 1140957193)) (node (lf 7449468967) (lf 123151745204264) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076869) (lf 8265123232001670463546) (lf 51133264076869) (lf 51133264076869)) (node (lf 13798732086666477748278) (lf 1103503965234642976) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 909828291610361904) (lf 13745439023113)) (node (lf 1531963) (lf 918828887084269612) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 1117002666804592712) (lf 6510321749) (lf 6510321749)) (node (lf 2105569) (lf 134702523875376) (lf 2105569) (lf 2105569))) (node (node (lf 53330676293663) (lf 112161729380396) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 1026922976333217844) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678058756990325784612) (lf 1103458883646619656) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309867) (lf 630578720528236552) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 828750302298767380) (lf 11074183301)) (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1144030862041055286) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654017630382) (lf 1103478675795738646) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 3489988619) (lf 8781397866791225835556) (lf 1204243)) (node (lf 35737416605737) (lf 981890277923356712) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827027) (lf 9371846814931498893376) (lf 1827027) (lf 1827027)) (node (lf 136905708437688) (lf 1103489671851704356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101715631349909) (lf 7084387477402337886232) (lf 111063023157322) (lf 101715631349909)) (node (lf 9224227824150619963546) (lf 7527109346167288709164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756454942) (lf 9150611993433217990732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227913) (lf 134702926594110) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453079184) (lf 15033172020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1859779) (lf 1144024264971190324) (lf 1859779) (lf 1859779)) (node (lf 61029808365607) (lf 1103486371437723656) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359031) (lf 6493992579054663139336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900803498022609028) (lf 3359091) (lf 720658409657204758) (lf 900803498022609028)) (node (lf 59926672416811) (lf 139653412798566) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 139646433312822) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 1130494776270176282) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 1144024264971190283) (lf 1071946878650351652) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1035940071326973992) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1116998268758081600) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056381) (lf 1130500274633703462) (lf 2056381) (lf 2056381))) (node (node (lf 102815008776339) (lf 8412670144302153367576) (lf 102815008776339) (lf 102815008776339)) (node (lf 96114251527134608856825886) (lf 918828889097732140) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690051105) (lf 9150621005030519259220) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227925) (lf 1103503967247908926) (lf 3227925) (lf 3227925))) (node (node (lf 15235113123) (lf 16643981366) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1144034160575987764) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 1130488178260787212) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375425) (lf 792708308187611144) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 7453151215494289850380) (lf 548883)) (node (lf 1026915284114751620) (lf 12885770304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 900825483422728246) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 134699570495500) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112161729912964) (lf 3506557) (lf 855768597501820954) (lf 112161729912964)) (node (lf 8707709976289488486540) (lf 112155286732840) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 7822338323837052616762) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 1130500274231050272) (lf 958549) (lf 958549))) (node (node (lf 10256524826167014998022) (lf 83566373699608) (lf 1071947978162110502) (lf 10256524826167014998022)) (node (lf 11437260579116744491030) (lf 125351439925288) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066907) (lf 9150566955237920948296) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 138001058709546) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829787) (lf 14630469672) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 109955995058228) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1117018059967381604) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 1130534361910591562) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 101164465717260) (lf 2483134469)) (node (lf 26940786663461) (lf 126457528238156) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979607107) (lf 1117002666804314166) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 1130525562193559572) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 12885426187) (lf 101165807894560) (lf 3288473609)) (node (lf 12819243183) (lf 139646432886824) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632900) (lf 9150593969139103825978) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 1103512761327796256) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346057) (lf 8412490000317058220056) (lf 909823887658270768) (lf 48929945346057)) (node (lf 11585104751532957909034) (lf 1035922479140732972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853205) (lf 954875278302806092) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1103489672657010736) (lf 3187075) (lf 3187075))) (node (node (lf 10625612834976808763408) (lf 125355869110316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602263833815416992) (lf 981890277923356724) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497435301) (lf 1130485978969063432) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 7453151213295266594824) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3359083) (lf 828753600833699860) (lf 188423)) (node (lf 90068884532267569981440010) (lf 139652607492186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 1144034160575987766) (lf 13758980293) (lf 13758980293)) (node (lf 2105521) (lf 1130507970141470742) (lf 2105521) (lf 2105521))) (node (node (lf 5570207763) (lf 837764092583575559) (lf 828759099465662500) (lf 5570207763)) (node (lf 91880723694654925561987088) (lf 1116998268757737512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577716375) (lf 8265096213702441074752) (lf 16577716375) (lf 16577716375)) (node (lf 1007723) (lf 90168208588836) (lf 1007723) (lf 1007723))) (node (node (lf 720660063086346376) (lf 9371783742546483036184) (lf 909831584239665214) (lf 720660063086346376)) (node (lf 12685107373) (lf 9150422824656682041388) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382577569822) (lf 1144026463994724428) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178765) (lf 138002266783818) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 16643981364) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 1026932871938015284) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012188368934) (lf 1130514566271811592) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3522871) (lf 738665112659066888) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3162487) (lf 765694405930991638) (lf 106507)) (node (lf 59926403915789) (lf 94561490010152) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758963857) (lf 7822284280641524072506) (lf 13758963857) (lf 13758963857)) (node (lf 2007251) (lf 138001058578458) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 94568200896536) (lf 828759099599880230) (lf 46732801122309)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189259) (lf 8043699260418551283784) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105533) (lf 1103486373450989606) (lf 2105533) (lf 2105533))) (node (node (lf 102265185853586) (lf 9371900836136794882072) (lf 102265185853586) (lf 102265185853586)) (node (lf 106115691405471) (lf 8412670155297269645356) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517664) (lf 9372062998708729348180) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227927) (lf 1071961173174108222) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275619) (lf 112162668904506) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853765) (lf 1144037459110920244) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 1130493675819008012) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 855758701897170952) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 8781316788803793485836) (lf 1335429)) (node (lf 56628540153895) (lf 116561655005256) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745161) (lf 1026926274868150326) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742765) (lf 1130485979774369812) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 3408255) (lf 738678305724858400) (lf 647199)) (node (lf 3288719403) (lf 125351036878888) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 8486421110491804434490) (lf 1728659) (lf 1728659)) (node (lf 2007253) (lf 1103486373048336416) (lf 2007253) (lf 2007253))) (node (node (lf 10256632915856606773254) (lf 954846689523728408) (lf 855777393594843178) (lf 10256632915856606773254)) (node (lf 11437512784544503480342) (lf 1117019159478976552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9408965512754617893054) (lf 1103492970789290026) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579287) (lf 868392) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 126450682740788) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 137999045009434) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 134706147213400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 909804097522712588) (lf 4630814725)) (node (lf 57727649128487) (lf 119860995244116) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 1026932871938015286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291503) (lf 1130488178931875862) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 14630469643) (lf 909815091565248544) (lf 11879456909)) (node (lf 16040452267) (lf 954865381221548072) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 1035930175990972474) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 1103475378200330276) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48930482233353) (lf 1008889885857579032) (lf 1071953475720249392) (lf 48930482233353)) (node (lf 105016045559963) (lf 837764092583657516) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 9150566957436944203852) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 96765278355504) (lf 3260675) (lf 3260675))) (node (node (lf 106113677910169) (lf 139649520484396) (lf 106113677910169) (lf 106113677910169)) (node (lf 5570650179) (lf 1116998268757737524) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 1130493675550572552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260721) (lf 693629115311538184) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40134926082057) (lf 3506539) (lf 101165002588180) (lf 40134926082057)) (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14832738501) (lf 1117015860944044086) (lf 14832738501) (lf 14832738501)) (node (lf 974931) (lf 137998776336406) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 102258474139655) (lf 855785095276511268) (lf 10403094675)) (node (lf 106114751783085) (lf 1026930672914726952) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 9371900858127027437632) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 137999715991588) (lf 2056411) (lf 2056411))) (node (node (lf 828750302635262088) (lf 7822320290746845429784) (lf 1071964470836396100) (lf 828750302635262088)) (node (lf 35738356244535) (lf 7527172396562072010796) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 8412724220483030745172) (lf 15101321375) (lf 15101321375)) (node (lf 3293453) (lf 16443179112) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 13422362678) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 981901273039798324) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 134699302060040) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 7453232278088559411208) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155085) (lf 3424633) (lf 101165136805910) (lf 1155085)) (node (lf 103915728511147) (lf 918828887084204072) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843401) (lf 8486367067296275890234) (lf 1843401) (lf 1843401)) (node (lf 2023635) (lf 137999044771866) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645284720644) (lf 105563317338136) (lf 855785095410728998) (lf 10182981059645284720644)) (node (lf 29140480991253) (lf 1144030862041055272) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398212635) (lf 9150503904843137646664) (lf 51133398212635) (lf 51133398212635)) (node (lf 1941725) (lf 1130514568285077542) (lf 1941725) (lf 1941725))) (node (node (lf 981886983952621714) (lf 9371954879332323426328) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200551866543) (lf 981879283881033772) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821471) (lf 1035947768177016922) (lf 17248821471) (lf 17248821471)) (node (lf 3162395) (lf 1103503967650562116) (lf 3162395) (lf 3162395))) (node (node (lf 55528894308389) (lf 125356808634426) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311429) (lf 1144050653250650164) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030211084387) (lf 1130496974353940492) (lf 61030211084387) (lf 61030211084387)) (node (lf 3260741) (lf 74773770731528) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 6051198665889813790732) (lf 155653)) (node (lf 88255274414891845003001860) (lf 109964048269376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 981886979388424246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801099) (lf 1130507969470382092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95117487743109) (lf 3187075) (lf 720660608680460314) (lf 95117487743109)) (node (lf 103915728511141) (lf 1035922479140667432) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 7822320309438543102010) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1103472079396962336) (lf 1859795) (lf 1859795))) (node (node (lf 116558434312338) (lf 123155503644696) (lf 101166210678822) (lf 116558434312338)) (node (lf 34638307680295) (lf 1144034160575987752) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 954873079279550536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826975227967) (lf 137999850209318) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6375612447) (lf 426024) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751483038) (lf 1026915280154820652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859683) (lf 9371981940512506298464) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 134703731114058) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106663500726404) (lf 3473755) (lf 828750301761896460) (lf 106663500726404)) (node (lf 88859811120685952419553286) (lf 13422641224) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490495625) (lf 918844280247222326) (lf 13490495625) (lf 13490495625)) (node (lf 1941709) (lf 1103478675661520916) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 11543085067) (lf 765699903489130528) (lf 1433759)) (node (lf 4228243499) (lf 105557411676200) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 8265096210403906191418) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 1130514567882424352) (lf 8523800679) (lf 8523800679))) (node (node (lf 86871620378770) (lf 83569997578264) (lf 93465468403754) (lf 86871620378770)) (node (lf 16644513944) (lf 837764092583641132) (lf 16644513944) (lf 16644513944)) (node (lf 6510321755) (lf 9371972920119112007752) (lf 6510321755) (lf 6510321755)) (node (lf 2105593) (lf 138000118644778) (lf 2105593) (lf 2105593))) (node (node (lf 14966841503) (lf 102266124582956) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 900822184887795764) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162274341) (lf 138001460928574) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195179) (lf 134706147213416) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 828744804740546580) (lf 10000375941)) (node (lf 57727649128457) (lf 136353669906516) (lf 57727649128457) (lf 57727649128457)) (node (lf 119860459299010) (lf 1035944469373550646) (lf 119860459299010) (lf 119860459299010)) (node (lf 16040911023) (lf 1103473178237517846) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 868363) (lf 7453232293481722200100) (lf 11879587985)) (node (lf 1450033) (lf 1116994970222805032) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 7822320312737077985344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200477940) (lf 138001058660388) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715631349911) (lf 83569997692952) (lf 1071961177267748926) (lf 101715631349911)) (node (lf 105015911211163) (lf 94565113970732) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 9371954907919625748556) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 138000521297968) (lf 3383707) (lf 3383707))) (node (node (lf 864779649745617040) (lf 13690830900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235326147) (lf 1026930672914726964) (lf 15235326147) (lf 15235326147)) (node (lf 65428391796839) (lf 1130500272620437512) (lf 65428391796839) (lf 65428391796839)) (node (lf 3473717) (lf 720650714149552136) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014209030) (lf 3309935) (lf 1071938082557329428) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1117019159478976566) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 1130491477735243802) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 855774095059959844) (lf 14161207443)) (node (lf 11879686289) (lf 981896874993221672) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 8486529200181396406336) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 1130496976098770982) (lf 2105595) (lf 2105595))) (node (node (lf 10404368998033136959498) (lf 7822338305145354944536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705591) (lf 7822338316140471222316) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479582) (lf 8486529211176512684116) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293455) (lf 1130514569895690302) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 15301640246) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1144030862041055284) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 1130484879725854732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277119) (lf 828759097586614280) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 828743704692031500) (lf 155659)) (node (lf 125355869642914) (lf 123158187999296) (lf 125355869642914) (lf 125355869642914)) (node (lf 1892553) (lf 102261695397942) (lf 1892553) (lf 1892553)) (node (lf 109412288176133265261609034) (lf 134699570364428) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112159850864772) (lf 3416479) (lf 765696604954247194) (lf 112159850864772)) (node (lf 6936768500368374268044) (lf 102258474123304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12470404363979179180050) (lf 900822187169611834) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007157) (lf 1103475377931894816) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 136349643374616) (lf 999890383050309670) (lf 1237015)) (node (lf 65425170161703) (lf 1117015860944044072) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350171) (lf 8412697192288196706376) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902398014) (lf 1103478677137915946) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228112407) (lf 13422362664) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1116987273641803820) (lf 35738356162593) (lf 35738356162593)) (node (lf 106993846205060452603936802) (lf 1035953265735155812) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178789) (lf 134703731245130) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3244383) (lf 747674509863337996) (lf 2483101701)) (node (lf 15436406946) (lf 119860458373196) (lf 15436406946) (lf 15436406946)) (node (lf 58829040083011) (lf 1026930672914726966) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906480301) (lf 1130507970007253012) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 12482723847) (lf 855785095008075808) (lf 2214731789)) (node (lf 7449600047) (lf 125351036895272) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 981886980462428218) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114800375) (lf 1130525562998865952) (lf 17114800375) (lf 17114800375))) (node (node (lf 48929945346069) (lf 7527046284777389129752) (lf 101166881636400) (lf 48929945346069)) (node (lf 34638576115739) (lf 954857684640104492) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321741) (lf 9372062992111659581512) (lf 6510321741) (lf 6510321741)) (node (lf 2105537) (lf 138001058758704) (lf 2105537) (lf 2105537))) (node (node (lf 35736342700049) (lf 116559775957036) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545776) (lf 1035930175722176564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076771388835266596) (lf 1130480481410842632) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326251) (lf 5534689829625983565832) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 7453205263087864905748) (lf 13221666949)) (node (lf 58827831877675) (lf 126458467762266) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1008926169741606966) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105583) (lf 1130500273559961622) (lf 2105583) (lf 2105583))) (node (node (lf 1543675923) (lf 3624206347) (lf 828755800930730020) (lf 1543675923)) (node (lf 26941055115281) (lf 1026926274868150312) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728663) (lf 918839884214009920) (lf 1728663) (lf 1728663)) (node (lf 140754200461496) (lf 1103492970386636836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715094446217) (lf 7822257240352062128152) (lf 122058139484248) (lf 101715094446217)) (node (lf 9224218816401005428890) (lf 8043618180232095678508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932669026334) (lf 9371972922318135263308) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3260681) (lf 138001461477438) (lf 3260681) (lf 3260681))) (node (node (lf 8265006124671624741008) (lf 15301640244) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161633475) (lf 954875276826345524) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780391) (lf 1130507969201946632) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408183) (lf 828752500516749320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109960827576452) (lf 3391859) (lf 738672808166719510) (lf 109960827576452)) (node (lf 24741897609229) (lf 16643981418) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1144050653250650166) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1130496975293464602) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1144034160575987719) (lf 1071946878650482724) (lf 1220629)) (node (lf 3691421747) (lf 112157300195368) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210304249880) (lf 1144019866924957760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105589) (lf 134702523793446) (lf 2105589) (lf 2105589))) (node (node (lf 120407194820755) (lf 8486457120597125791768) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251527134608588390430) (lf 9150503889449974857772) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018337) (lf 9371981933915436531796) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 1130525565012131902) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 17046683702) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1026943867054456884) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 1103469879031496716) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 855785093397463048) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 666609716570521612) (lf 548899)) (node (lf 125355869642884) (lf 136352327729216) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745221) (lf 954868679756480566) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1103512759985618956) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 3539325) (lf 882790196339834906) (lf 253969)) (node (lf 8707709974640019669132) (lf 116553870114856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 8043699252721969889338) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 134702523744288) (lf 958517) (lf 958517))) (node (node (lf 10256632915856673923090) (lf 83566507917336) (lf 792726998811541546) (lf 10256632915856673923090)) (node (lf 11437512784544503578662) (lf 1117018059967332392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 8412724213885960978504) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106334) (lf 1130507971483648042) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805829783) (lf 15033172008) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 116553870131252) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 1144039658134257764) (lf 15504007363) (lf 15504007363)) (node (lf 3211559) (lf 134705073340504) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 855760900920426508) (lf 4630618117)) (node (lf 22542605918217) (lf 13691076684) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1144024264971190326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 134700107366420) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 14227767303) (lf 101165808025632) (lf 3288604689)) (node (lf 16040468655) (lf 864793387331960872) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 8486529196882861523002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089207) (lf 1130534359092019232) (lf 2089207) (lf 2089207))) (node (node (lf 18143619751945) (lf 9150359763266782461976) (lf 999895880608448560) (lf 18143619751945)) (node (lf 11585104751532957909018) (lf 94565113954348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853197) (lf 9150539935839179931724) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 1130511270421233712) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884619280) (lf 126455380754476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1597507) (lf 1008911876090232884) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 1130488177992351752) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178801) (lf 666607517547266056) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3391851) (lf 765693306419363860) (lf 319495)) (node (lf 102816082665643) (lf 125359358771296) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738507) (lf 1026943867054456886) (lf 14832738507) (lf 14832738507)) (node (lf 140753462198448) (lf 1103489670912180246) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1812127763) (lf 116553870114827) (lf 7453277329477995986980) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 1144019866924613672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023575) (lf 8486457142587358347328) (lf 2023575) (lf 2023575)) (node (lf 1007707) (lf 1103503965503078436) (lf 1007707) (lf 1007707))) (node (node (lf 828750302635278484) (lf 7379562404179991855128) (lf 999903577189843006) (lf 828750302635278484)) (node (lf 12953559213) (lf 9371783753541599313964) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 9372062994310682837068) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 16443179096) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 17046683700) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 112157300195380) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 134699301928968) (lf 16040911075) (lf 16040911075)) (node (lf 3359035) (lf 8781388844198808289288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3252619) (lf 792716003695263766) (lf 221195)) (node (lf 11068532859376786292772) (lf 94561624227880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843405) (lf 8043645209526441345082) (lf 1843405) (lf 1843405)) (node (lf 2007219) (lf 1130507970409906202) (lf 2007219) (lf 2007219))) (node (node (lf 10182836929063844724740) (lf 10200973336) (lf 7453277330577507614758) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 1035944469373550632) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 8412634141893413404744) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007277) (lf 1130507971215212582) (lf 2007277) (lf 2007277))) (node (node (lf 119857371898002) (lf 9150566928849641881624) (lf 119857371898002) (lf 119857371898002)) (node (lf 140200686117051) (lf 954857686116761644) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348640) (lf 9150593986731289870426) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277079) (lf 1130534361105285182) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 1117018059967332404) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282128667113555558440) (lf 1103473177566429196) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 882780299661443080) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 675616915825278988) (lf 1597573)) (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532535098123517960) (lf 1035933474257109046) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315693645) (lf 1103469879568367636) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 3441023) (lf 6494001599448057430048) (lf 647215)) (node (lf 3288719399) (lf 126450682724392) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 918836585679126586) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1130507970812559392) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 981868287690604568) (lf 882798991359115306) (lf 87421443301523)) (node (lf 136902151184537) (lf 1144040757645852712) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029609626) (lf 9371954905720602493000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249067257) (lf 1130514568553513002) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095707) (lf 16643981352) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 7113982004) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520101) (lf 137999447662624) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326247) (lf 138004682096728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 999876089399148556) (lf 9463472261)) (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221763) (lf 112157300195382) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 1103469879702585366) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187981) (lf 15033171975) (lf 87967910264864) (lf 1187981)) (node (lf 12819226791) (lf 981886979388424232) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 9371981919621785370682) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164312) (lf 1130496975964553252) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520954929301) (lf 1026904284635496472) (lf 909831590682116158) (lf 88520954929301)) (node (lf 103916399648923) (lf 900814488306368556) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197329612) (lf 9371927886321861476428) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293443) (lf 138000521166896) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954585) (lf 442420) (lf 123705863954585) (lf 123705863954585)) (node (lf 6644392003) (lf 918844280247222324) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820014244) (lf 1103473177297993736) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309873) (lf 6125039683181291503624) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79790579942186610048679940) (lf 3539307) (lf 855765298966937620) (lf 79790579942186610048679940)) (node (lf 95669055742114) (lf 139653010145376) (lf 95669055742114) (lf 95669055742114)) (node (lf 15906480325) (lf 1144037459110920246) (lf 15906480325) (lf 15906480325)) (node (lf 974899) (lf 1130525562327777302) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 105557411676171) (lf 909828290805055524) (lf 12013707411)) (node (lf 11879702701) (lf 1035937872303685672) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332377) (lf 9150566950839874437184) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056379) (lf 1103512761596231716) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 8265042148516679974936) (lf 999906876395864132) (lf 1269787)) (node (lf 69823350956091) (lf 7822320301741961707564) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 8486511196778003169364) (lf 17114587355) (lf 17114587355)) (node (lf 3162383) (lf 134706147819630) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 13690830902) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1008922871206674484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 137997836943368) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 747672310840082440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 24740152582149) (lf 3449251) (lf 855766398478565398) (lf 24740152582149)) (node (lf 97318390292621) (lf 954857684640038952) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646737) (lf 864793390150582330) (lf 1646737) (lf 1646737)) (node (lf 2023603) (lf 1130525562596212762) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 109961363914776) (lf 882806693175001126) (lf 117108257235091)) (node (lf 1387172460461703204) (lf 1008926169741606952) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905995) (lf 8043735289215570313288) (lf 52232909905995) (lf 52232909905995)) (node (lf 1941693) (lf 134701315194918) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 8486529178191163850776) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 8412724198492798189612) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321377) (lf 1144034160576118874) (lf 15101321377) (lf 15101321377)) (node (lf 3195163) (lf 1130525565414785092) (lf 3195163) (lf 3195163))) (node (node (lf 29140078338053) (lf 126456320278586) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182341) (lf 864793387331960886) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 1103478675124649996) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342661) (lf 1071931485487693832) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 6124985642184786214924) (lf 286725)) (node (lf 125905692565667) (lf 112163071557696) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1008908577555300406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801067) (lf 1103489670241091596) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552868493) (lf 3219847) (lf 738675007189975066) (lf 112711552868493)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933443) (lf 8043681238323460374586) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 1130493677161185312) (lf 1859763) (lf 1859763))) (node (node (lf 954846693886673028) (lf 125354526933016) (lf 1071957877524906022) (lf 954846693886673028)) (node (lf 34638307680279) (lf 1026943867054456872) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357895706) (lf 9150539933640156676168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69826438225983) (lf 1103512761730449446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 442408) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287591070) (lf 9150611975841031946284) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913040483) (lf 1117015860944126048) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 138002265997386) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3490139) (lf 720652912099065868) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 954873077803057206) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 1130500273425743892) (lf 1941677) (lf 1941677))) (node (node (lf 11678236816) (lf 425995) (lf 828759099197227040) (lf 11678236816)) (node (lf 7449468971) (lf 109955995058216) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 954865382698156090) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800631) (lf 134700912541728) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 774702702281457688) (lf 1071950177185234986) (lf 1253401)) (node (lf 136352328261784) (lf 864785690750517292) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869909) (lf 1035937872572366920) (lf 6241869909) (lf 6241869909)) (node (lf 17249018081) (lf 1071950178057830442) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627843104918) (lf 105564659515436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 954865381221548084) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280644) (lf 138002266234954) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244331) (lf 138004682096744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 675621313871790100) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 139652204838996) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14631395522) (lf 116555346772022) (lf 14631395522) (lf 14631395522)) (node (lf 17114718383) (lf 1130494776001740822) (lf 17114718383) (lf 17114718383))) (node (node (lf 1319057) (lf 16643981323) (lf 747687704002871332) (lf 1319057)) (node (lf 35737416622125) (lf 1144016568389681192) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 8265042170506912530496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 1103486373316771876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462601) (lf 1116976278525100056) (lf 909834889216999492) (lf 101715094462601)) (node (lf 9224227824150620029098) (lf 1116987273641377836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 8486529206778466173004) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 1071953476592713776) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821472912) (lf 14227767348) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 1035937872303685684) (lf 1663171) (lf 1663171)) (node (lf 61029942616103) (lf 134702523547656) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506485) (lf 6125057697579801018376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 693636811892932630) (lf 110511187435657)) (node (lf 26941055131685) (lf 15435907174) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1144040757645852726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 1103472078994309146) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 102261695397895) (lf 909817290588504100) (lf 12013756563)) (node (lf 12953460881) (lf 1008918473160097832) (lf 12953460881) (lf 12953460881)) (node (lf 53332287234073) (lf 9371972915721065496640) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056429) (lf 1103478676869480486) (lf 2056429) (lf 2056429))) (node (node (lf 10404369013426501148682) (lf 9150503878454858579992) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823216705567) (lf 8265060173910305767468) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 134702925807678) (lf 3178773) (lf 3178773))) (node (node (lf 15235080355) (lf 15435874358) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1008926169741606964) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1130485979237498892) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309887) (lf 7453277314084833198088) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 7010429357724455305228) (lf 286731)) (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1892547) (lf 1116994970222805046) (lf 1892547) (lf 1892547)) (node (lf 109412288176133265261609002) (lf 1103503963892465676) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918828891648401540) (lf 3441021) (lf 855785094605422618) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 105557411659816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1745107) (lf 9150485882748046737466) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 1130496975696117792) (lf 991349) (lf 991349))) (node (node (lf 30238650343447) (lf 139648178307096) (lf 91266445148198) (lf 30238650343447)) (node (lf 65425170161687) (lf 1144037459110920232) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510733373595) (lf 8486484168583169130568) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388959) (lf 1130500274902138922) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 13690830888) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 1144008871808679980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 9150621013826612281444) (lf 15504023779) (lf 15504023779)) (node (lf 3195173) (lf 138002266128458) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 765688908372852748) (lf 4630585349)) (node (lf 15436464295) (lf 123158993305676) (lf 15436464295) (lf 15436464295)) (node (lf 58829979623499) (lf 1035937872303685686) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130514567077117972) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 12482723851) (lf 882806692772347936) (lf 3288473613)) (node (lf 11879702699) (lf 126450682740776) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 9150566947541339553850) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 134700912672800) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 7822194189957278826520) (lf 101166881767472) (lf 18143619768329)) (node (lf 34638576050203) (lf 1008900880973856812) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 8265096220299510841420) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 1103486374122078256) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293657) (lf 119858310889516) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 1116994970222805044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076773038304034852) (lf 1103463281693196296) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391789) (lf 5903624711100845686792) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 720657310145576980) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 14630600794) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153092) (lf 1026940568519524406) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958065) (lf 134702523662358) (lf 1958065) (lf 1958065))) (node (node (lf 1812111379) (lf 102258474024971) (lf 7453250307880231714852) (lf 1812111379)) (node (lf 35737416605713) (lf 1035933474257109032) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023647) (lf 9150503900445091135552) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1130514568150859812) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 8264979098121896673304) (lf 12348883032) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 8412553061706957799468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424664121374) (lf 1035940071595622476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 134703329247300) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453030032) (lf 15435874356) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235375299) (lf 981896874993221684) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1103489669972656136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 7453223270889304653832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109961364447364) (lf 3424627) (lf 828753600967917590) (lf 109961364447364)) (node (lf 26941055082509) (lf 17046683754) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173961) (lf 7379562422871689527354) (lf 15101173961) (lf 15101173961)) (node (lf 2056437) (lf 1130500273828397082) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122323) (lf 1144037459110920203) (lf 828755801064947750) (lf 46732801122323)) (node (lf 3959857203) (lf 1117004865827602472) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987383320) (lf 9372062987713613070400) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105581) (lf 101166210834470) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 954846691000483864) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 9371864818334892130348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332555800609) (lf 1117009263874359380) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 134702925938750) (lf 3162391) (lf 3162391))) (node (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (node (lf 125907840344261) (lf 1035951066443415604) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 1130491476795719692) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 101164197281800) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 8191020978444014092300) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 139650862661696) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166948361) (lf 981890277923356726) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 1130534357749841932) (lf 7315742821) (lf 7315742821))) (node (node (lf 385041) (lf 3359103) (lf 909811793030365210) (lf 385041)) (node (lf 8707709976289488437388) (lf 119852807651368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794259) (lf 8265060181606887161914) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 101165808181280) (lf 2040053) (lf 2040053))) (node (node (lf 10256632912558071889926) (lf 837753097467265048) (lf 101166478983210) (lf 10256632912558071889926)) (node (lf 11437512784544503578646) (lf 1144039658134208552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 8486511190180933402696) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106302) (lf 1103489672254357546) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819112095) (lf 15301640232) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 123151745204276) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 9372063007504822370404) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 138003608223832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 882782498684698636) (lf 2483200005)) (node (lf 57727112241189) (lf 136353133035596) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 954875276826345526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 137998642249748) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940489) (lf 14227767307) (lf 855771896036704288) (lf 9731940489)) (node (lf 11745452199) (lf 900822184887795752) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 1026922976736215098) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023655) (lf 1103473179177041956) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233365) (lf 900803493190074392) (lf 96764003287088) (lf 48930482233365)) (node (lf 11585104749883086422042) (lf 1116987273641361452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 9371900864724097204300) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 1130514568956166192) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225552) (lf 11543593004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 1026926274868150324) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260004) (lf 1130491476527284232) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211569) (lf 828744803935240200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3441003) (lf 792714904183635988) (lf 1122313)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480331) (lf 1035951066443415606) (lf 15906480331) (lf 15906480331)) (node (lf 1007735) (lf 1130514567211335702) (lf 1007735) (lf 1007735))) (node (node (lf 5570256915) (lf 119852807651339) (lf 792723700276658212) (lf 5570256915)) (node (lf 11215908654132681342992) (lf 954873077803057192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830104726) (lf 954868681233039424) (lf 135254830104726) (lf 135254830104726)) (node (lf 1007675) (lf 1130525563267301412) (lf 1007675) (lf 1007675))) (node (node (lf 828746454143238280) (lf 9150449835259330035736) (lf 1071961172301512766) (lf 828746454143238280)) (node (lf 105565801365676) (lf 8412580083304722071596) (lf 105565801365676) (lf 105565801365676)) (node (lf 140202833862875) (lf 8412697198885266473044) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244301) (lf 12349038680) (lf 3244301) (lf 3244301))) (node (node (lf 6644080675) (lf 12482723894) (lf 6644080675) (lf 6644080675)) (node (lf 55530505183301) (lf 1117004865827602484) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 137997836812296) (lf 15504007335) (lf 15504007335)) (node (lf 3391803) (lf 6494001586253917896712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 3375481) (lf 855785094336987158) (lf 352267)) (node (lf 11068532859376786243596) (lf 837764092583575592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101173905) (lf 8265006138411358617658) (lf 15101173905) (lf 15101173905)) (node (lf 2056439) (lf 1130511268944838682) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 10200989720) (lf 792724799788285990) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 116555346772008) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 8486421118188385828936) (lf 51133398278219) (lf 51133398278219)) (node (lf 2007261) (lf 1103489671985922086) (lf 2007261) (lf 2007261))) (node (node (lf 119859250970779) (lf 8486511163792654336024) (lf 119859250970779) (lf 119859250970779)) (node (lf 140200686117039) (lf 9150539918246993887276) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401323098144) (lf 9371954915616207143002) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293463) (lf 1130514570298343492) (lf 3293463) (lf 3293463))) (node (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 1144039658134208564) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757367775272) (lf 1130494775330652172) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178821) (lf 909801897425715208) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 7453178237092054122508) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 123158724870216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 105560230330422) (lf 1646789) (lf 1646789)) (node (lf 7315693613) (lf 1130491477332590612) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 3473791) (lf 828753601639006240) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 136347495333928) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 1103489671583268896) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 1008889885857480728) (lf 909820589123387434) (lf 10268893331)) (node (lf 12886417560) (lf 136347495776296) (lf 12886417560) (lf 12886417560)) (node (lf 9224362949183415074970) (lf 8486529204579442917448) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 93466743472170) (lf 2105599) (lf 2105599))) (node (node (lf 14966579355) (lf 17046683688) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 136347495350324) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430971973) (lf 134700912828448) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424553) (lf 134705073422430) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 76972793987084) (lf 10000343173)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860459299010) (lf 1117004865827602486) (lf 119860459299010) (lf 119860459299010)) (node (lf 13503584176538449985582) (lf 1130491477466808342) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715081) (lf 15033171979) (lf 1071944679627096096) (lf 10805715081)) (node (lf 16040452263) (lf 1008908577555300392) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1116994970223198266) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583272) (lf 1103478676735262756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84122774184073) (lf 1143997876691959832) (lf 104465953390654) (lf 84122774184073)) (node (lf 103916399583387) (lf 918828887084285996) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 8412724216084984234060) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1103503966308384816) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 12482723892) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 954873077803057204) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 6493974564656153624584) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 882786896731209748) (lf 79791760533807327459983364)) (node (lf 102266259734699) (lf 126459138850916) (lf 102266259734699) (lf 102266259734699)) (node (lf 13758931085) (lf 1035953265466703926) (lf 13758931085) (lf 13758931085)) (node (lf 1007715) (lf 134700241584150) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 119852807667723) (lf 101166076330020) (lf 14161191059)) (node (lf 12953460911) (lf 109958276907048) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865737) (lf 9371927879724791709760) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007725) (lf 1071946879522947108) (lf 1007725) (lf 1007725))) (node (node (lf 50031738740763) (lf 900803495471939608) (lf 999910174259609674) (lf 50031738740763)) (node (lf 69823350956087) (lf 8265042159511796252716) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070879) (lf 1008922871877861460) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 138004682702958) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 14227767350) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1026937269984591924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 1130534357481406472) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162431) (lf 747672311913824264) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9887652990688889487364) (lf 3473785) (lf 909809594007109654) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 981879282806915112) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843345) (lf 9150449853951027707962) (lf 1843345) (lf 1843345)) (node (lf 2056419) (lf 137999044902938) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235077) (lf 112160387203096) (lf 909828290939273254) (lf 117108257235077)) (node (lf 1387172460461703188) (lf 1035947767908483112) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909905947) (lf 8265096218100487585864) (lf 52232909905947) (lf 52232909905947)) (node (lf 1810621) (lf 137999850078246) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 1116976278525526040) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 1008900881645305900) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101304993) (lf 8486529217773582450784) (lf 15101304993) (lf 15101304993)) (node (lf 3244315) (lf 134703328591940) (lf 3244315) (lf 3244315))) (node (node (lf 55528894341157) (lf 12483117114) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 900822184887795766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084331) (lf 1130500272888872972) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457353) (lf 5534689831825006821388) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 6272559594774731063308) (lf 548869)) (node (lf 125905692565637) (lf 116561118134336) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1026922976333217846) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 1103492968776024076) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 3375485) (lf 828753601236353050) (lf 112711552835717)) (node (lf 103915728511117) (lf 1144008871808172072) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 8265042167208377647162) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1103473178908606496) (lf 1728691) (lf 1728691))) (node (node (lf 116558232961156) (lf 126454038577176) (lf 909818390100131878) (lf 116558232961156)) (node (lf 30239992635415) (lf 1035951066443415592) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584816600607743361050) (lf 9371900862525073948744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 1071947979034574886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228112411) (lf 12482723880) (lf 4228112411) (lf 4228112411)) (node (lf 1144019321196232862) (lf 9371972904725949218860) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181475939) (lf 1144037459111002208) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 1103503968053215306) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3162463) (lf 738667310608580620) (lf 872488965)) (node (lf 11678310562) (lf 139651399532616) (lf 11678310562) (lf 11678310562)) (node (lf 50033081294923) (lf 981894675969933366) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 134702523645972) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 442375) (lf 792721501253402656) (lf 1187857)) (node (lf 4228243495) (lf 116553870131240) (lf 4228243495) (lf 4228243495)) (node (lf 51132995624981) (lf 9150539925943575281722) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 137999447425056) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768341) (lf 774702702415675416) (lf 855785096081817648) (lf 18143619768341)) (node (lf 136352328261784) (lf 900814488306352172) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869901) (lf 9150620998433449492552) (lf 6241869901) (lf 6241869901)) (node (lf 17249018049) (lf 1130534359763107882) (lf 17249018049) (lf 17249018049))) (node (node (lf 1318945) (lf 109962706092076) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 1008908577555300404) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280612) (lf 138003608412254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260715) (lf 5460866824533992112136) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 693635712381304852) (lf 13221601413)) (node (lf 10920940892388331913224) (lf 123159932829786) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1679437) (lf 1117009263874179126) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1130496975025029142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450129) (lf 17046683659) (lf 747687705076613156) (lf 1450129)) (node (lf 35737416622121) (lf 954868679756480552) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653250196) (lf 9150485886046581620800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284664) (lf 1130507971080994852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954912905) (lf 1143997876691976216) (lf 107764488273988) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 7084387488397454164012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 1026932872340865100) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211529) (lf 1130534360165761072) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079192) (lf 14630469684) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1728707) (lf 1117002666804314164) (lf 1728707) (lf 1728707)) (node (lf 65427989127207) (lf 138001058430984) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522869) (lf 6272631650169745866760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 83572548509828) (lf 3482023) (lf 828750302432985110) (lf 83572548509828)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 136347495776310) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130493676758532122) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1144019866924613643) (lf 999889283538681892) (lf 14161240211)) (node (lf 864788446912544912) (lf 1026932871938015272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 9371981922920320254016) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056413) (lf 792724802137096230) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 8265096191712208519192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8412634126500250615852) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051161) (lf 1035944469642133588) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195157) (lf 138001460691006) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 868406) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1117012562409111604) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 1103466580496564236) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 792708307113869320) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7231790286609372577804) (lf 286739)) (node (lf 125355399856260) (lf 126456722931776) (lf 125355399856260) (lf 125355399856260)) (node (lf 15436677314) (lf 1144016568389681206) (lf 15436677314) (lf 15436677314)) (node (lf 109412288176133265261412394) (lf 1130525561656688652) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112161729937549) (lf 3473789) (lf 101165405241370) (lf 112161729937549)) (node (lf 8707655931444491223180) (lf 109955995041832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 9371846811632964010042) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 1103478676466827296) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 774702701744554008) (lf 1071947978161979430) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 1035953265466703912) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 981894677043822664) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 134702523826218) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375858207) (lf 14227767336) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 9372062976718496792620) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 9371981942711529554020) (lf 15369789635) (lf 15369789635)) (node (lf 3227941) (lf 1103512764146368586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 792710506137124876) (lf 1409392645)) (node (lf 126455515504802) (lf 125358016593996) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979639883) (lf 109958276907062) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 134700107235348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 12885426183) (lf 909828290536620064) (lf 2214731785)) (node (lf 11879702695) (lf 136347495350312) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 9371927876426256826426) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040055) (lf 137999447556128) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233367) (lf 8264916047727113371672) (lf 882802289893998640) (lf 48930482233367)) (node (lf 32439015923739) (lf 1026915279751774252) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 8486457149184428113996) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 1130507971886301232) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293649) (lf 123156845821996) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595480224) (lf 954868679756480564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 1103464381204840456) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457325) (lf 828743704423596040) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3342697) (lf 738671708655091732) (lf 73735)) (node (lf 90068884478223274941366282) (lf 136354072559706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 119853881704502) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941681) (lf 138001058545686) (lf 1941681) (lf 1941681))) (node (node (lf 3422724115) (lf 139646432772107) (lf 765702102512386084) (lf 3422724115)) (node (lf 35737416572945) (lf 105560230330408) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826967) (lf 8043735284817523802176) (lf 1826967) (lf 1826967)) (node (lf 1040507) (lf 134701180977188) (lf 1040507) (lf 1040507))) (node (node (lf 6789122479188201341064) (lf 9150422813661565763608) (lf 130854232637528) (lf 6789122479188201341064)) (node (lf 12953559227) (lf 837764095804915756) (lf 12953559227) (lf 12953559227)) (node (lf 12913288357932668928030) (lf 1117004865827848268) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326217) (lf 134703731900490) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 868404) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1008918473160097844) (lf 1613893) (lf 1613893)) (node (lf 13208364209916567371814) (lf 1130511267736879112) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3506487) (lf 738665111585325064) (lf 3506487) (lf 3506487)))) (node (node (node (lf 109961364504713) (lf 3473779) (lf 7453250300183650320406) (lf 109961364504713)) (node (lf 59926672416805) (lf 139654620758136) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679561) (lf 7527136375461634375738) (lf 1679561) (lf 1679561)) (node (lf 2007267) (lf 134702523695130) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 10200875032) (lf 7453250308979743342630) (lf 46732801155093)) (node (lf 3557187619) (lf 1008922871206674472) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 7822338331533634011208) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 138001058676774) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 9150539907251877609496) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 8265096202707324796972) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457348696) (lf 1144030862041235540) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211543) (lf 138001460822078) (lf 3211543) (lf 3211543))) (node (node (lf 29140078338083) (lf 109963645616186) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377215173) (lf 1117015860944044084) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 1103472078054785036) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506497) (lf 101164197412872) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 666609717644263436) (lf 1204357)) (node (lf 30239724216359) (lf 112163608428616) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1008911876090232886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 1103464382010146836) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 3383707) (lf 828752502127362080) (lf 647185)) (node (lf 1433647) (lf 123151745187880) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 8412634134196832010298) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 138001058627616) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856673923078) (lf 918817891967893528) (lf 7453340383171314171946) (lf 10256632915856673923078)) (node (lf 11437512780695877238806) (lf 126450951569448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 1008916274808094792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099733975230) (lf 1130511270018580522) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966595743) (lf 15435874344) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 125351036895284) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 1144050653250650218) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260711) (lf 16442523736) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 909804096448970764) (lf 4630683653)) (node (lf 26940786663433) (lf 139651667968076) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1008918473160097846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 1130534358286712852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 14630469639) (lf 882793493800976416) (lf 10805715085)) (node (lf 12819226795) (lf 918836583665713192) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726246480931749908) (lf 9371972912422530613306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 1130494776941264932) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 954846689523826712) (lf 1071953475720118320) (lf 48929945329673)) (node (lf 105016045559979) (lf 1144008871808237612) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 8412697194487219961932) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 134701986283568) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919787536) (lf 136350985551916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570601027) (lf 1035933474257109044) (lf 5570601027) (lf 5570601027)) (node (lf 1099004218327990436) (lf 1103472077786349576) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244337) (lf 675614716802023432) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134925950981) (lf 3457387) (lf 855785094202769428) (lf 40134925950981)) (node (lf 102816082649251) (lf 15033253984) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980237) (lf 123152416636982) (lf 13758980237) (lf 13758980237)) (node (lf 974947) (lf 134700241453078) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 139646432870411) (lf 792723701350400036) (lf 10134659219)) (node (lf 11215908654132681310224) (lf 1008916274136809512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 9150539929242110165056) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 134701181108260) (lf 2089211) (lf 2089211))) (node (node (lf 828750302635278472) (lf 9371810764144247308312) (lf 909834883848290372) (lf 828750302635278472)) (node (lf 1564735) (lf 9150449846254446313516) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9371927890719907987540) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 138003608961118) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 12885426230) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1144026463994478644) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 1130525561388253192) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 828753600028393480) (lf 3440955) (lf 3440955)))) (node (node (node (lf 614411) (lf 3408249) (lf 909828289865531414) (lf 614411)) (node (lf 97318390292645) (lf 864785690750451752) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679505) (lf 8412580091001303466042) (lf 1679505) (lf 1679505)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645284720658) (lf 102264782405656) (lf 792724800862027814) (lf 10182981059645284720658)) (node (lf 102266595197074) (lf 1117009263874179112) (lf 102266595197074) (lf 102266595197074)) (node (lf 51133398278171) (lf 918844282260521032) (lf 51133398278171) (lf 51133398278171)) (node (lf 2007229) (lf 1103492970520854566) (lf 2007229) (lf 2007229))) (node (node (lf 119859250946194) (lf 9150593950447406153752) (lf 119859250946194) (lf 119859250946194)) (node (lf 140200686117023) (lf 9371900847131911159852) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321437) (lf 1026940568922259546) (lf 15101321437) (lf 15101321437)) (node (lf 3326231) (lf 134703328460868) (lf 3326231) (lf 3326231))) (node (node (lf 29139809902597) (lf 123157785346106) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111747289221) (lf 139646433312820) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757233557544) (lf 1103475376589717516) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3195205) (lf 999873890375893000) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 693631314334793740) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 1116998268757737526) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 1103472078591655956) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 3506559) (lf 747685504979615776) (lf 1302673)) (node (lf 7449485359) (lf 139646432870440) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 9371864826031473524794) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 1130511269347491872) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671562903) (lf 1026904284635398168) (lf 909820590197129258) (lf 10671562903)) (node (lf 16644571321) (lf 1144050653250650152) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956382669815962) (lf 1026930673317609544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067233) (lf 138000118513706) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095703) (lf 11543150636) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 139646432886836) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430971941) (lf 137999850315814) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457321) (lf 138003608305758) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 1071933684510818316) (lf 11074084997)) (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (node (lf 13691871426) (lf 1008922871206674486) (lf 13691871426) (lf 13691871426)) (node (lf 13503584176538181550126) (lf 1103472078725873686) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 15301640203) (lf 6494001601647080685604) (lf 11879456905)) (node (lf 16040583343) (lf 1026922976333217832) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 1144016568390074426) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693419988264583256) (lf 1130500274499485732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 101715094462613) (lf 837753097467379736) (lf 999903583229689918) (lf 101715094462613)) (node (lf 105015911276715) (lf 981879282806997036) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 1008918473831350348) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 1130525564072607792) (lf 3449251) (lf 3449251))) (node (node (lf 106113677861009) (lf 12885426228) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624713411) (lf 981894675969933364) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616163) (lf 1130496974085505032) (lf 61029942616163) (lf 61029942616163)) (node (lf 3391797) (lf 828750301493461000) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 909808494495481876) (lf 79791760605864921497911300)) (node (lf 102266125508770) (lf 15301689444) (lf 102266125508770) (lf 102266125508770)) (node (lf 14832738445) (lf 125351439925302) (lf 14832738445) (lf 14832738445)) (node (lf 1007699) (lf 137998776467478) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 125351036895243) (lf 101166076461092) (lf 10403111059)) (node (lf 106114751766673) (lf 1117002666804314152) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972287513) (lf 8486511185782886891584) (lf 48933972287513) (lf 48933972287513)) (node (lf 893021) (lf 1130534359360454692) (lf 893021) (lf 893021))) (node (node (lf 50031738707987) (lf 9150485864056349065240) (lf 1071967769371279434) (lf 50031738707987)) (node (lf 69823350956063) (lf 8412616112101741101100) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 9150593983432754987092) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 1103489673596534846) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 14630469686) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 1035944469373550644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 666609718516678668) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211583) (lf 8781397851398063046664) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9887797105876965343236) (lf 3506553) (lf 999881586957287446) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 123158994157712) (lf 9371810782835944980538) (lf 123158994157712) (lf 123158994157712)) (node (lf 2056403) (lf 1071941381964808218) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 116558433779736) (lf 101166210547750) (lf 83572884127876)) (node (lf 11363716796102272647188) (lf 119853881704488) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 8412670170690432434248) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445858999802391134396) (lf 1130525563401519142) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 2214846487) (lf 9372062965723380514840) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287689390) (lf 9150593961442522431532) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 17248821409) (lf 1026943867457142880) (lf 17248821409) (lf 17248821409)) (node (lf 3277083) (lf 1103512763743715396) (lf 3277083) (lf 3277083))) (node (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 918836583665713206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930565173291) (lf 134702523580428) (lf 59930565173291) (lf 59930565173291)) (node (lf 3162443) (lf 5682263784414951669772) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p39751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc41b18332a60f02dc9154895912e225490353059cd6181c73b5303817a05040335195a32a36ca980c6d90dae462a97fc29905363b8a97ec467258d4bee0cd8386a5f302d494152f7816637b297ac6db070d4b1634992c4a5b34b6415f9222a5e7067c09152c585da4b12978c0530ec21e5c04e863704494bbe1279263813a498c3d152ed91061e8296cc2c3256d37c696c8df11bf14bae05a8066a5d30304973c42100dd4b96210920f8076483a971c6d9237e3c6a398c053053e02743ad87310f661b6c36b837f07120b5a970c02700fd4b7e4398794a5bb02c40568daaa5b708c411b8db8a5b309b41338ebaa5af030403352d5828a019a969c78725a321cc3a452cf8db246fc6e8523180a608dc918522d813a13fc3ad8eff0e62158c3c1922ca59b014408852cb8c0e3be2964c6d908d24b1e8df8ef88e6f014439b51738192034c8b952c585f647cc19952c3912e1f4a8b9d1731cd14b0636c91bea57f02cc0588db4a57b1a4c17d92050d794aee23681caa5731e8c94882d2a56f1b9437186529be309946f851b3807a46ca918c02900b51d4e4428752a41748c416951818cd21b848c088688e17482c38552b58d1a482c90347438e8622548fb52b38176493a958c8850f451eee3dd8794a55f014c95052ad82fa027403f92ab8eb6220c3a852a9815a09b416952a78ebe0272952c73d05a54a8e0e78260a543075c10f529f8db248fa94ec6d908d24a6e8df8f34801301d413380ad00114a668df8e76a52f1b6c36b8195070d4a5602d8003021d4a4e3a99291910a1ed2946d28d01394a3e4398770a51b1dc43ddc8730ebd1cde04e875f0e6e1dc408c42d5813a1d8c16a873d8e7a1eea004c29f0db20b4491987b3001201443988e470f4246fc127928b8c0e3952944c07300ea39aa943c04504112cc63178b30a50b220c3b652838076022292bc05124ad4a06028802b015e04b493fc05b245f02749178744a4fb0aec113527b90c21dfa93cc41d080149de36d86d7072e0dfa922d2450f2149d60c2810ea4e71cc43b68110a4e3220c3c8526789fe499a937c8850ef549b637486e50db60a4414a82b724d149ae14a926983b60982933c16324cb02743bd9263910a1d72930c1950db61b5c158839b0705497e3c181b2a4a7034c0289252a4bb02749178782a4b71ba437186db0dae0dfc1c382b10761496604f82e6a4af034c92ac09d24a71d7c928c7370ee204428b9c19b22e5493e0228088a49b035c091524b8ee621843cb5249821e016c923c76d248b220c3a252438f0a1d9e4428766a4831b6c109523f88ae110291ec73d0f31214e4458852a4771e6404e873d0ec548d636d86d92469084e15b825c8417082c00c8212a4731b6c36c8174a46f075c10e523581be05e2919c2d1246302743d9922f91061d6a916c565036948ae0218088a4531b642339227a37e3e42912c6e50dc6488c1588652a4471b6c36b83870346067c90f5221a42e3b7a90fc67f0cea135290ec6db0dae486e04f80a1070d486615d921783b2089a90ac01b24270084104521180824632907c0b500d548363518709241722543a18887910e1b828b9c6db0db205e21c0c69d22e50dfe1c080a306fd482638e86410e291f4634c83eb0a7212fa3a0c7410fa147ce8f987d283cb078c0f28688a40f1a748fb51eda3da1f4a902c8770f7f222c3df473f90f21cfc3f6838ea40703140e452018d2a1c8c36151ff83be008a8fec6a50e1547ee1c8831523f31fa43e4c8970f9147de367870a8f831f041c8873f0fd947d644a91f3912e1ef28f8c2fd235b1b848d687c08d7f1a3435f51ef8c461bfa436c86d0cd1203e43d880e841b0124106481d912e20728f6c89710e947ae34a86c2a3d31cfc3e68314a3cf1b6c1a3834905e6096a8efd1df0d11479643d87c0a3c70ebc8f0c2e505ba02928efc01d003e165a12cc2b704b1477615a825aa3b715bc41ac87910f620d28ecc6970b661be425f46c58e361b128ebc6a506ba0c4a8eac017003e0ffa8e9c1dd03b646e28e8c3472372076c8e7c2b704b547360ed827d04b1472e1b98346a393133c26480e8a38f02fc03351c58dde1bf429a81c7038a06541d551c381b603fa8e0c3c5087946fe1e284448d971c9436551bd85a646ee3c888830f650d2e36d8351069546e636d834a8d931abc36447dd91061f728dbc6d70e4246d61a986fea36702f40a38068a36321843b951af8dc221048d6c87b1119077e0ee81df0d1146ae35a840ea3531abc36151a7817a064c0a081c2a34b19dc34184d4a3471ab436451a1817a064c0a081c4a33f02f4413c14d00cd07364418826838f073404f81c6a33b2d5c1a88c7ca337028c0e451998dae1b6c65f5197817e01aa2bfc57f0afa1bfa2bcc5790aee1bfa8cacdd109fe375a8c9c4d50d6a464620e918f877a103a8c6c0c1084601aa8c5c1970af6158a8c4c421081d461e060842300d14616370838f1112222c3f551838a4e1b4c21686170a061b8440e9181912e221a8bfc2b904b945f634686bd0b4e45ee43b883f911620fa8bcc2730dc21ebc433888ea2ef14dc37f51758da6149c2168506a2e71af4384917190ea45be44b8894a2db039c0b9516b8d1a17c427186c0a2d31a3435086be892712442498022a2cf1a3435f865b05f5459636a82f106b20cc28b1c1e1056a08ba35dc68d0d75) (ReplayFast.packedGroup 6 0x46fc7664ebb845e3aea986d1bf1ec53aee9ad88db0322066c0bd80a30db2089c01084451d463d8c78d807505464a041208f8c845f4d6c46d815b0fa606440cd817b00ee08bc3038f131d1a0aac9108ebb2502090479152218146485a117d30d269a08bc2ec80a3244108be05186d7045e19240ec8edea69b01dc9ad88db0322066c0bd80a30dae238c7b98eb31e4e0a8c940530d8146089c11681d90bb23b7c1208fa491b748d40ce8e5b273a066c728842b1c8a4d6c72382a3032238f4057817b009e01d404e8763105e218c0ad87d301461b6470e8e610c0e3954222802111b616f41144e1d8146386636b88e38bb2192246dc7050c7d10ae0ad87d3032206740cd923502f6028c02786d90db6238c70e8e3d1ca2396c05782a7273a236c9d08e19013a37943ad875d0ebe009c441888510e61d443998795254608cc72093771c8e075c21552a381461b6c91b821d2546391a46dd2350336387472882a7032238f405788e3009e1ba437183af1c9608dc1c588db274d38760c880551c3a4c3405792bf1d214c3670e88e302b61f4c0c8819d02f6028c027930d046e08cc748938d273221849d7530d91c6064491a817b0db21b6c98682a724924d340969356a76b028c36d9237043a4d2e9518e8ca493013c94a882f0f3208740078005249138764718191033a05ec051804f0db64ed498682a71c3a4d2c755812d252a20bc3cc9237043a4a8c7905295809e1d343ba92949c3b4ed498682a711c606440bd80a3009e02bc0548ded261e4e0c70e8e8d0252032c91b924b021d4d2e9da930d054e238c0bd80a3009e1b5c9a588610ec21e5c10e8223001a16f404e8649276f11ac914534ba76a4c3447186d7275e4d2c55847bb8f76088a9a5c1910e0a1934759530d91c6066c0c8817b009e4c3474d80af025a4d2c02d53b581460644119823b1c56238c0ad87d3033a05ec02793ad273221840c893af1d5d4ece36c86d70db631441ad8c02a76346fc75153af8ee605ec027812d022d4eb676c93771e454eae43087e2a7533a349bb8e849c5702bc75748e38336238c1848e2b26b308ec7b748e38322066c91a804f0dd21b5c37186db1c7a394405782a726b20ebc9cd823707164e9c471836311cd4e9e91a81911c7a066c728838b033a396c9ce817b274702743ad88830f660b5a9acd23503221b6436d93a3269a4d629d2c64d1cc14e8e91a8e191bca009c0ce8e5b273a066c72882a7032238f4057817b009e028c9d0809d0eba2214399875b11061d143a8815b0fa61b6436d805b042a10ae0bb92350db2007c0648445002a3954215807e9c3348d40ce8e5b273a066c72882a7032238f4057817b009e028c9d0809d0eb6220c3a2930f1c3200a4099805b04664cf472053a180ea01c4723939fa70637929cec6d908ce46fc72a4e2b8322066c0278309261a3a6c057812d00b61d14441876d1c554d969b282609c57066c0c88e9b025a05ec027930f1c56032c088539b9e5e0c2472553998542075c03a86d70ec21e5c04e82250b7a18c432492291f414e5e36b86db05624bea9cac0d3030a01d4196830902c24dac9c9d28f0ef94e4698e8c7aa71f1d8c12687a9905e1ea29c6c6db1d7e49a4786538ba7163a029bbc1db26ed4e2e1968f26a713111479a538783b60a429c2c0d725e54e0e36d827b04b94aae955809ca703011413f937f83b608229bec75d01394c4605793111d114dee786832d1e5d4de636b86db06fd4dde36d827704bd4d36094934ca6eb4b4c0d84e599d4e39629b9c0d326e304b49a9536f809e02a403e805d26db4b443aa536b81a6043a9b4c32d04994d9e1588382a6cb00740bb536380ea0932911d22301394cc63469330a6c30d6c1c7535f8dd21b9436d935d852a0a4c1568260a6b71b6c99b5359a61638629abd30b1c394d5644c87d591161f529a9c04f015e05fc0d8810f26a34a3c3c3534f90c21e9a9a6c1331c794d2e3a288830eda045a9a4c04901fd4d1e3d49345905e1d629a1c19703914d06733933f81720a14173533d81720a14927533b90f21fb299cc23b1cf94cde0f082b504c14cd63d48015105e1cea999c2af044d4cb635e8b9b8dc221dc44588888f3f1f0c433879e8fa7279c3e98b9b06c61b5c536525da4ba06d2911c8610ec13a9e7538e3d027236c2753c131025e36d272cce591d4e04b46ea4d93855e485a3e9c7d317371b6c4fe47d38fa64cb491147d39b262e6c6d18d93133219b433e86cd0dca0bb419987d3112e1ef417d81eb03f216d462f53318d3a1af2996c2bf2449207e445881e9b27364c99686cd26621f2a996c2f10d4a1b3418a810b265a47f444c933191161f549844d9385e21b5c5fb869313321b3419987d3112e1ef4336867d0dae1b945fb82fb03d607e42da8d92a65f1a8435e831304720e3a996c53d243d4cae94787a4a6530b0c316865290f321ec43c53278ec60272992ce73246a3942406c88b10194c8e34982ed05f94c861308f12a63b0e2436d8c1d263a466298fc6db183a31ea675c0530db648dc10e92a31cd5307636b8c1d06b20d8c6754c1d8dae31a41ad8c1ca63b0d74605531b84a21e943d18873110a1e543da9319a46e0d7416b531785da0bea98acf6308d23dca989c417005a017a988c191247148d60cc9234a61f1b6436d930aa61b1b6436d80291c564c2e06c8176a613)) (q (ReplayFast.packedGroup 6 0x1b5c36d8e97072e3a4405883b91d6619242de82d70f6e21cc3ca821f25424d2a6d1c2611d190ee6748846b0e610c1e10a822f01464bfc1c683071ce64a5c731438d832e068c74d4307a5fe085c10a80a3060e08ec7b792971d5d0c1e051810b042a4bfc9a28389042e4de49d6830705360aa49d3939a861f103c208805e860f4eb418783072622034c02783b9043e1e6441792c11ec6119c1c643b981461b5c2de86491ee617147b7438d9b4601cc0bd804f0d9a1d8c39d809d01624c841c680150fd60ee41dd886b911621ac33453ada622034c0bd804f275a4e2410e53ad85360aa479793a78c9a3dca9c4c799105e1dd408c53459ed64a5c75552ff842e0854117830904421cd4761917324e54b1e03982a70146013c36d832d1e42098412e9383039e098c707821d0152009c03e93450f3149ce36b86db1562494e1ad8aa0a2e708ec7cf4ec386120a9c0cb80d302f6013c08c877310c21e5c9da8c1584763aba39ace7b032e398a1d9c35b13d5088629e810b243d085e10a822f01461b647348e89252e065c7798eff0442085c1b0c6d90dae1b6c9d9835906ba32ba110c2151d12065c77f92fd01464a5c779822f1cd201cc0bd804f0db21b6c1108ee304c209740108263088a3be427f82c705c23ba4058829d05a90b1e36c86d70db6305466e836318e5088610a8e89032e3bfc05192971de608bc73486d90db60cb4110821718e5088605182151d124a5c77982a3032e3bfc97e82211dd20e947774221845e39a4039817b013e013c05882d504c6099c1328df5249e3ada10bc4ff258d08561638361042a085c93b8eee842f0d84163821522e604b4057817b009e3ba4781824324e6018c20c8efc842b068c09680af045e05ec02786d904423b0c92987870f1221cc43087350e921dc43b092ff00b608dc10b82151cda3cfc03980d3013a005423383b327114bfe096817b009e000c08852539d8604b4057804f24a61db444187450f664e8402d8025004e00b497f829b05ad4bfe04f8dfd25fe3cca9d0c23726e708ec7a1525382f602bc09681b7034608bc02792531cf615ac73c525382f6034c0884ec3834604b4057822f02f6013c93b8e711eae034c9298ec324e64d4a929c22f1ce201cc09680af02f6013c9bb8f1124a60a8404e846725823d42110c22f02f64d049b98e6d1ce20e5c1105353809e08cc015805a86c30b1c096822f06c24e849a98e72a74305ec1b093a1058e04b405782a7249208ec9a9822f1cf94e861b0822f058e04b4734935381a64d4a970c32d06cd0d8697083611de54ce696887b686c34ce46fa822f1cd20b1c09680af02f6028c02786db0362236c3c48361065a218477187b904c209749c181db04c63ba475b823d05a14ce61178e6900e60b1c09680af02f6028c02786db0362236c3c4832d10c23b8c3ab929504b9236e069807324a10b1e36b86db07120b1c1bf88db25c30c24970822f1ce6034c09680af02f6013c990805d24e749cc3a25321813e0094013802d1c064bfc7b0531181461b6c0e781d726414b8620892e11ec210547b352e1845e39cc0698073025a02bc0bd809f009e04443b688830ea21e0c0d9856508fe111c22e92e11c054bfe22e808a91b70e2436d86d7058e0dfc779835906ba236a928c16124a21df246dc6d70db62802163c389025a02bc117817b009e0884734807326d61db43b9888310c21d443a2876111b602741638eb70056016c1208f02858f02bc04f804f058e016c01280271bea4cf40448ee904fe4bfa163c22f1cd201cc1c480af013e028c1638ee9267a0b9c6fa929584c63b66013807c91b71b6497e8eff03463bcc9d9931d085e4b1a110c12d015e08bc0bd934111b639b41108e6726ee39ac15093392491088609680af045e05ec051804f0dae08cc0e89249252a0aa44178e810f32088246dc17b2682236c09680af009e01cc9b5876d0ee6220c43087450ec21e5c76c8dfd2622009c119805aa68304b405782370536492276cc04f025a05ec9b5877310c21e5c3b688830e8a02bc05186d71db24d04924805b055200140159221044308849ccc5bd0c914d06119823b2759488679393771dbd3b66027812d02f64dac3b988610f4e1e5c3b08073015e027c05186d703ae0a8404e82250b7a0b9c3248263049e09349cc8631065a068c7b948db825a02bc0bd80a3009e236c039936b0eda1dcc44188610e8a1d843cb9221046e08cc11d9311267e3b62988c17b01461b5c9c681d705420274112929d0b7a19247a35221825a02bc0bd80a3009e1b5c924805b05360a84154800500564e3411093830b7a192479348db825a02bc117817b0146236c924829b054239b49c18e6a91b708bc051823704664d04736442b85460a64797422f91b610ac0c8819d033605ec36c822f1dfe3dac755935b1e4201d415192211daa4c4494088e391c64d968df8f8891c7028c36b846911c63e82988c22f033a10ac77f92211daa09047cf4e218c0e3e22117c42b01461b6436d822f1c424d947714e218856388497e88db03223a24096819b1de64c440ad87d302f6013c03a82a3013a1d6c441874525823be43038f091e06016c121930f8c9a3ba2710c029261e38829abc04f005a105c02e52fd8db24bf2117c0a30dae08bc23588e324514d361558f269d770e2c16b422f814608bc75d92170db2) (q (ReplayFast.packedGroup 6 0x239c05186d70eb219242de82210326067c10a800902f6013c9928e9b26223dac03980af1db24d641dc4ed98db2119c98648e78eb208840cf88e7054e0a6c3268f2e91cf1d64110819f1de60a7498747598442067c3ac878b8f160aa41558ef28f173c241538f728eb31d641108193033e0854117817b0146013c36d88e71e123a047598f731f4248a4039809d0eb6220c3a2878b1db23c9c130825d039e076c1318edf046600ac1dc805f040217847d24ed9845e3a04039817b009e48a404e875d110a1dec36c832d02c2059400184ff1f22110422392ad253e3852473c7590442067c10a822f0db2239c77f8f6b1cf63b64790832d2482493e2349364a4833b6479081d7045e39ec039817b009e1b6404e875d110a1e8c128923b8c0e4d9276cc22f1cf601cc0bd80a3009e1b6436d82610042073c0ed84451daa3e24119802b08d24a8a473c7590442064c0cf86e90db21b5c3718ed9075e48ec473924f24823a247798ef91dd21c149784cdd87163372920c0a3248208dc119938ca5e30e2c27f8cdca48311ac0bd804f00e602743ad88830f661b8c374819f03260ebc990870525e2490475184ff06c14c8605186db1e263cbc12e92ff84c60b4a978c70524820e2c9788360a48301cc23586d90dae337492092f189fe3cd2473c6e30dd208840cf8193075e11ac117817b0dae39a47398e631cda1c1411b838b11ce490291dc221033e064c76c846b045e05ec03a923b1cd239cc7318e6d046e0e2c9204ed988d61d6411786d91db21f4c73492f1237e4c12978c22f02f6028c02786db04c24e0c9bb8021039e37a47338071004e08cc951c09d061f0ee43ad85bd11061d141874ed988d61d640bd804f00e6027491d924f0ec22184416875b11061d44110819f01461b6c9788705254613fc78d825d2706098c76c8e08a5e301cc05186db1e2609749c182631db2380a951c17b0aa14a5e38284ff0aa1493e05186d90db61094222802104c24b8a91dc46b0eb205ec0278073013a1d8443087e30eba2214400877b0442067c36c91bf00e611ac0bd923b1ec613fc1b5c60706d548ee36c86cd0dae1b6c382832d195e0db465f84ff09fa13cc30285fd1df236948b9c30b06064602318c6d90db618c474d4ec38c0e32aa3acc2210326067c10a822f01461b6436d80af016202a47318e9b1d563acc7488ded27064a7c74686319d460c1e196860709fe32aa110c215001208bc0bd80a3009e1b6c71c8e451cb601cc110939d060e391c13081db1c8208cc3188e6105521d641dc80b101524e7c72547598b8a397a318c009045e38e410a8e5b0db6028c1838e4704c239140ed8e4104664e74110807302f6013c36b86490b7a1d641dc829b0c610ee691d821e860f002410a8e5b273a3914110822f1c7201cc0bd80a3009e1b5c15083b91cc219242de8307043e1e644178763013a1d6605886318c9a392a1dcc0091c8a0a8410a8e5b273a08bc71c807302f6028c02786d90dae4b0472a84ff0c0e35ec3828e51252e38f4057809d0eba22143bd880106d710e40088162842b00240d08e45042a0c1e11d8e5e842b00240d08e45034639440cb8e3d042a4c741b08221045e38e403982a7015e05ec02783070f3220bc3b1809d085e4b0472a4307854e1b5c36d821d06b2085e1ae8ac4842b00240d08e45044208bc71c80730346394415381971c7a02bc0bd80a3009e1b6436b8215043e16f418386491c9639848df8e5508d202743ad875d110622143a887a3042e391c196860704a10c1e110822f1c7201cc71e80af1ca205ec02786e90dc60b0c1d7931f2376398431892408443028c36d81cf03ae09847234215809e00240d081a31ca208bc71c8e45032e38f40578215054e1e4444187b304420b5c9cd4221834200240cb8e3d015e08bc71c80731c8a068c72882a702f6013c3cc882f0ec602743ca88730fc21e943ac82171c8e075c196836904a218cc9d24217845e068471c8073032e38f405780a30db609749c182631db2379210ac073054e05ec05186d90db64a8c3cc87910f2a20bc44188730ec61ecc3f0809d06ce0cb4723826104ba0084131844505a2395472584692749002610a8217060e00248b9830907720dac0858ec30442493a963c6d908d24ec2927c357045e1b6c0d28f571e7e0e949638bfaa2e7085410b830700120c241dc836b054e013c0588ceb04423b0c8b98fa09d870c241dc8ec306d545ce03982a70db645cc790832d154145ce0bd80a30db21b6c130825d0042098c222923308d23e22715c26304b933ae05186d70c9216f460a822286d70a9c117817b01461cd467587910f2a220c43987b30fc20dac3828e810c9a39b405882d6877308bc11d8e7d047608cc11b8309054e05ec051804f0dae1b6c03983b91d2238ac9d481d7065a303c1b387e10fc621cc430879525e208949cc8eb28773065c11091728013085c1dc9359045e0ee473982151d36085c08580a3071a4d1418393ad1e96002436c91bf1ec613fc56452418552013c05893a2801308bc7398073262205ec04f80a3009e1b6c1d2939b01620a6c8dd8f7308d648cc131825d1e2600241328e03249e3b1a8ddc29b01461b5c32485bd043e30568dd82d68773028c10a838d268a0c1c10b9297182a4de41dc829b05423a447468eaf85c249021dcc22f1cc601cc0bd80a3009e) (ReplayFast.packedGroup 6 0x76c1548ecd013a08cc015830e84d31b648df8269085201cc0278f890b8e0a5c15982bd057e0ae479f8eff1ed63c8405881d7046e061c473842f26364662473c04f013a0ee43ad85bd110646443a28f7b26263e7a2e3c2691f1210a403980090c9a3cfc4718f9f1e42171c0be8eab0f43031405245c78532090c05886d70c9216f40278e191dfe075c95083b90f2a10bc43987a504a1170611b8c15246d09a647382bf273e239c27984fd09fe10a403986d9237e0ae415e82b3052e013c3668da51e363cd477c80b103ae08dc3218f8d23223dd4016841700be1d1444187910f424a8410e824d0b8e1704181826882bf057c04e48e789fe002402786d70db6487c324864d0b7a238c4738f631e363cd47c6838301620a64121838905ae1edc43987952542386477c5267a4c23cd290fc4ff0012239c004864d11c60294781cf351e360d5c37486e30dca1b6c06280bb1d460ebc6d1ce0905222d1e1338b4691cf1b6490f48e38dd21b9436d825d04c202940ed88e2885310a46d182bf11ce3daa6d1c0090dae1b6c47383871ed510a60ae8073009e368c781829705660afc15c84291e263b6479780a9004e099c955807c9e07002436c8f03243f3a5c2204f038dae368c27f80090db63a7e1c38f6291cf002437486e50db60cb44738f209d2f11dc0524da380121ba437286db065a4e74473c2b904ba09840ed80a50c9a238e05d8294845f1b64222415f8ebe4b4402f4009845e057c05880a9001239b46f4929f0c9a4d12004c0090c63065c0c9921e88533dac70184ff1b4508567908df909fe4a7c78d400982be02c40578e91001249dc74b400982be02bc0548ded253e3a8c004935b1d1a085475986070db21b6c74d8631065a0ed46558e9f0852117464d463182be02bc0548ded253e3a8c004935b1d1a0854759860701623a4404a822f25123a6c318832d1d56068471e80d311c63a140ec8285250d238e027802b03a64cd4128421582be02bc933415f8012028c36c815f237e38649a2415f91ce08bc004935b251205ec051804f02be08540c98195032e3c0c471809d0eba22143bd816327464e6246dce611ee6034c1968166842b057c117800926b64a240bd80a3009e1b6436b86db2516068c0d08f03042a46fc46d93a30ef622143ae809d26424c541968caf19564bc43198eb2a747058c0b280d3065a394246dc0a30012068c781822f26b64a240bd804f271a236c04e530d9ca2395494cd30d08714a2e004928b042a028c9128f02a517085400488e711c6057c117935b251205ec027809d244a1d7444288010ef64a240bd86d902ca058c008854d065a3dcc8df84391ec515363b08861105a3c4c7468f211e4e1c142a6856b1e3d38863828e2082bf239c117800926b64a240bd80a3009e1b640af8193032a065c9cf8f03273a238c196809d0eba22143bd91bf253248ee72d84ff1ca948a67d084ff244d057e004817b01461b6491d81a303423c0c0af928b237e386498a832d26424bc491453219cc211a472a52f1809e4bc2945d35b1c324e32781cf0305460a9470c8f729e074d6c7898e192641057e91d81a1045e00249ad928902f6028c02786d9013a1d74442877b0f4646fc70c88db02be058400780d304a24a2c730415fa476236c3af88730ee2068c29e817b02be0cb47818e9a91b71d7c43987710eb6220c3c181a300124d6c78988db1d1948a69148eb2a71b4b8c2348f26a6974c849c6523b845e48ec0d28215244948ee00488e711c64d6c9ce822f251205ec02786d9033e4e7c19682a3013a1d74442877b0f4608540b0800f049a0944131934b24763e829a5c22f00124d6c944817b009e02743b088610fc6239c04f80a309fe489c382934b06d1238e36c864d276e238a913c6d9244d4e7e36c8f6b237e13fc7b1539da5c613fc790539981a6391a9c6cf13054a3dca781d3651e054de63828550a6cb013c0968110a69b035c083534b87120b9a9a2c00926b608bc982c7d3260a3a0221cc6070871236e117800926b639ac0bd804f0342391c096936b11b60d640d853258db21b5c38284ff14a14c86151934ca61f028c113530d85460cb4008801302ce10c412852f1825a236a914c46924514a8e36c9364a4531b64963846b24514a660698160861b09945a94305861a0c148c05229832e4d92134c26923013c0e7b581a11ca138763ad809c9b474a7c7b14b4787160cb45a348e78dc61b9410a86528eb310ac14e8f1284430274905875b11061ecc75d8f1304ca3b1a10ace1d001308bc0bd804f042a08840cf819311ce00247348e891de63bfc97e8073015e02743ad88830f661d647748ebb04863c0a3acc64d0eb1002605187590442064c10a804f0db600246d18eab015e48a43268f3f071646ec0e781d704c23c826d1c8e701461b5c3ac86490b7a08840c9822f02f6013c36c86db2452368c73180af24824a641308021039e11141dc80771ced4a669448e6b03ae0ee2920c6d908ce4a626d1d22911ce028c36b87590c9216f4110819302f6013c36c80732482368c93383b908ce4ec2933c0b10c9a3a426d1c0a30db6073c0eb8da2a48301cc914800911ce028c36b87590c9216f40bd804f0db21b6c05791bf2482073c00781d704c24b8c2339266a4830ee410f84670f22220c32687b31d763cd2914c759046e08ec3268f428013)))) (q (q (ReplayFast.packedGroup 6 0x19342b291bf099e4c841b08c9925920c246288633189d326602a86d90dae32647cd918b0eda3a9c75988832749493e36c864d276e493c7d04e21830e01cc0278e210c9a1e2c04e875f10e61dc49788e21030e01cc027800904d219343c5809d0eb6220c3c186d90dae158c2b28055061e462c2678e3d1cb20d840db521f827206ca710c18700e6013c326878b013a1d84430882d04d21b6436b86db237e487c9d8832d1956388465753b180124ebc0c3826926f14ebe9c18f20a43f061c039804f013a1d74442877b04d2487c9d6c32d02c94ea64428800a74f0ab40525383855a4e0a9c6c04f013a1d6c441874500be00141dc53838db609749a2c2e30149320677187511be9305670187511e2509a600482691902305405380af01624cd491082b10149305600486d70db64d1460a9382a68b4e34316922526894e963c181b6a747034c9b253a185620e1a9a2d38d0c5a320436c9345273346fc98a538d99024e0c39892f58dae0afc00492f4a70709a464086d90dae00242b1856500aa3d9c99a84cf23163a9c0be8e5101a64d949b8c76d1106497a9a2c78b04d23204039804f099e39447b380d3030a04c492a53358db21b5c8c58e9a990309a400486d90dae1b6c64080a7015e02c405492211f0a0cb476a92c123163a8c74484cf193e38f4759931b861249463038c0aa4431b6436b918b1d213e1636c86d723163a343a88dec9e873c9c3a88e148b971dec3d185ca990309a464086d90dae00242b18e2d88e61102640ce2d065a061c1348073009e32042678e551f0a034c0989250990309a47168c810db21b5c0048563065a1b6c213842f08e6326a64fc2b31b49320671682a3030e09a4039804f013a1d743af888510e61dec3d187711902172c2678e5501a604440988f84990338b41518073030e013c04e875f10e61dc41348c991c324bc4640830f099e395264cc04f250e034c08881311f35320636c82690dae00242b18e2d054601cc0c3804f013a1d7c43987950ee21d7444287a3065a0d5c374866d0cea1b8c36d92f103ae0944216830f250e488497f918b08e611e41d786c3193e32646408c6f193a0d742f29237046e3d0a97fc04f0b7a4e841dc522185664882943c4cf1cc10c3e0c38073061d48860048da48b970cb4151818700e6181c2e54e2d8db246fc0c3826900121b6436b9199244238b4234938d099e4d6c990918b25920c24751934124ce3cd2716d2210556061c1348073009e02743af88730ee238b49ad8f1f899e391c069811102623c7a716d22104d232e49438269030e0aac039804f013a1d7c43987711c5a4bc602784cf1c8a034c08881311df938b6155804f013a1d7c43987710eb6220c3d983570db6133c94a82371c5a390697f825e9c5b1d7c43987950eb6220c3a2804f0042073c0ed821f043a16f4184840f1c8210447165295809e4e6c79d8e4b0262045a945c12502454a1e0049267855a369265cc2ab00e6061c77184cf1971488613491990db21b5c7938f9126b63c24910842f099e39848c5931d01a60c249b88eb2a4433c9c9ad8f0906ae1e2c0c38073099e0c3c730521f8ebe21cc3ca875b11061d14793935b1e120d5c3c58009009e1b6c91082ad046607449a98261043a049400e8309024639828ccd1991c330af470c51998012061c3268f9f099e17247718f1f1e1a391c098823722e70c249244f9f853a0a9c7744f75830e01cc26785c91dc632e61878e468b930ae4471430f81a60c2439b42698db246fc134830f1f4200247c485c9014e02bc05880a91d563cfc70792611ed61d447908607065a32e476ac2af014932e67d08eff197217147cf4cb98cfa19d436d85dd19711d4615693828b9309a41878f890b9248947b545c984d20c3c7d0846900e6013c0c382ab013a1d74442877b0f4617249ad8f210c0e0cb42e5c251001e05822e4c269061e3e842348073030e013c155809d0eba22143d18eff0b923c84303832d03ae09422e4c30f1dfe09a47d0846900e6061c02782ab013a13e428087511e7e08dc155809d0ebe21cc3ca8da70d9a1b6c905826304be073c0ed83b9043a3b542e585c9060609bc8c047518eb6220c3a8830f00e61b6c156938304ba4a547074f7380123c0e1578da49c5b00ac02f4da5818e029260ac2bb070d1cc69128f72861f1b648df830e8a9f029c0524429804e0202187c4ff04d24edc0c480731f220c3c2a78f6305760ac439884288a9f13fc60a8f1b061e0a5c05082691f22369427984fd276e06240398009009e1b3436b86db065a1c1465f85fd0c0a38b41578f35016202743b088610fc620b41b6836907120e2c7518f51060a48ec0a181cb0aca153a716c26909fe3e443828c151e360cb41878297276e06240398009009e1b5c36d8ef91d3e02740578ea31e060c2491d8f510286254409180d71f0a04dc7164f038dae1b6c6074e9f89fe3be436b87050db60cb465f86050bfa369427984fd03121b343b088610fc645cc1b64c1584d24edc0398189061e0a5c02784ff055a3cd4058935b1df23e4415b8f630e0a239c2e28f8c91cf02743b1882f10c618fa187c4ff00121b5c36d830f0b8e3a7a398c0af0162499c75145c7814a031c781430f84d213fc7c893b7031201cc18780b101523cd49c18e0888533be479a82370e610c3e02786db26b6098477c8021039e) (q (ReplayFast.packedGroup 6 0x8dc0588007009e1b6c04e875b0ebe220c43987450f661e540048e390612493c10e4009846e02c436d8009003a3902004c007009e00249a9805b1cce009401681db00460ef473a400980124a2a640d35b15921db22e0c5c11cc1182679a8f0d0c0e3d1a278ce19182a002491c84f08c0329dc53a835b150d13ee184811889e33e7c0038e6d1cee39a4058823709e2133c71c8e7903160c24098924889e3001c00485c91cd6075c3e986010c1201dc73682370162366402786d90d9a1b5c36d836b1cf649041dc809d252a1d7c4398795241648dc12586a7060632bc27d84f12301305636c91bf0c9a002491c800927061db2564c00924711db600393048b83181c723442b854e3b8a1b5c18b031e396c91a8e7a82cb3c6c9bb8ecc800f002400380a702ca4894134c2bf0149059600380b1015e09a40b2836b085648847b98f3e8857002400380a71daa0dac13480070152059436c842b1c061cc4779929f1ec6181c9ac8afe88570dac1248269000e059405786d90dae1b6c1968cab237e10ac78f86071d4e462c751442b8db21b6c134836b065a05947848abb02ca08ec7d2436b84d2001c0588165015e1b6436b842b24423cbc7a38f0d1e7e4d6c3828ee906d62c0a215c009000e02a460a8f03000e02a464080af1f0a05947a1800904d2029c36c86d7275e1c1405282ad160608ec7914165800e02c4053826900121b6436d864d02ca3cbc19680a5057a3ba455d836b800e02c49b94007800e489497a8007800e0dac13486e90db21b5c37186db085617049db84370eda0cb46558caf0c663e848c583af1d6620061c58c728edb001c2e086d92731170670c88010856001c04c809b009e015436c86d70b823b647798f6b046e4cd48c584cf1ca2396406993650eda1dcc44188610e8a1e5c02d92a1005a16f465c45c186d609a437486d90dae1b8c2e08ac90db61b64134842b065a200477f823715752b26003880125fa08dc215832d0db609a436c8aba91b7099c5a5480186d63cbc00382690dd21b6436b86e32536119c79f85c1a3160d861d782c786c20b1a215c00706d609a437486d90dae1b8c21593b7086e170423492a323160ebc96391bf1ec61d661c582c68b831ba436c86d70dc61cc47938fa126b6462c78483af1d6608dc1c58ac8886f4a747a3442b800e0dac00485c91e264b8c23391991e4105962e48f0c800f001c91292f5000d023e02785c0800f05941b5826900e6013c36c8e21000e4d6c3ac809d0eba22143bd87a3100210ac46d8cdd0e6246fc7b18607087210dc0098447049e098c1338e030176023a66ec7591c4201cc1968167001e0334069824d04c6099c13292c119ba4c3478f84cf1d4d337671b8e151dbe012498948db88563884039804f02ca0dac003935b0eb202743b08861105a1d7c43987711e263c9c1348ec326f23a9a215ce19000f38840b2826900e6013c36c842b0f1602743ad875d0ebe220c44288730e8a1ecc3bd88010f2a001c46d8ef30e6246fc11b8f63254210e42de83b5197346447b048db84d21e2c36c86db065a32ac96088db25963c2246dce2100e609a419681670006032436d86d90dae32bc004804f046e4a8402d8cdd024a048c46d40079c4201cc027842b0f1602743ad88830e8a05940038ef31e2608dc94c86db0b7a4bfa003ce2100e6013c215878b013a1d84430882d0ebe21cc3b88269000e3c249788eb6800f3884039804f08561e2c04e875b11061ecc0b282690db21b5c11b8cb9263216f40038b0319bb1b6436d862f19560d6c16b400782ca08dc039804f013a1d6c4418745244e001c8c8805f1f0210547cd4cb9885605941b5826900121ba436c86d70dc60b047938cb91d4e1c1405280c5075e33747465319813a1d6c44187b30db60ee40e7836104be098c16853138176022297fc3b9249f073c12f826324153ade9bc8efe885738840b2836b00e6013c927842b013a1d6c44187451d6e3bcc11b81d725fe4a668c88f6126263dba75bc073009e02743ae88850f461dec0b282690db21b5c36d832d195e059c007824d04c6099c1328eb7252b013c04e875f10e61e543ad88830f6608dc98c524f86d6002492785c91e25493e710816506d609a4039804f053a02743ad88830f66493c771823706c20b5a710c18702fa4cd47104eb79bea4acc75b416582ca489497a816586d609a4039804f1e5e061c0b28f47055602743ae875f0ec2221443988610ef61e8c4008771105a4a6c94a935b25323c3294acf2f1e8e061c1348ee9252a4de479f41659c320dac797818704d201cc004804f1f3e02743ae88850ef617249bd8164a7430cb41848c02a5371b6494d400780e6013c04e875d110a20041348025000e009c21993a11c2a111c1318090a747097478953a180e6013c134823706c248ca94ac4cf2529493e00485c89ee73cbc78f8f4686d73dcc1b54f1f8db21b5c36d832d0e0a32ba761c04f1e3d3a9e36c86db1e423e848df832d1d863e22710c18703123daa1b5c0090dae1b6c9d0836a8f771eec04e4c99854248da1b5c6d919320dac326939886d73264039804f06d63dac99a817d0c9a1e2c04e875f099e21cc728877127450dae64c80c704d201cc004804f0db20624326878b0e6202743ae88850ef620048df8f63014a0ab41b58f12993309a400486d90dae061c710924f0ac6) (ReplayFast.packedGroup 6 0xe2c05988e118f631cc217922c836b1b8c374807b075e3e7c03986d90dae1b6c02981650ac6159471080bb036a0cb40eb8c1d1cc20b1c72787351cb60b34167824d0f4a21cc3ca82170439398600386d90db636d495f838b18f631cc2178cab861e133c6d84c1d80f6014c0b28f9f0dc61ba41d786d90dae158c2b28e21036a0cb405d80071b863a4401d82c71c9e307472d81ab1e564e546558e4a9cb71b6c63d842d08e631ba727c6db085e4e4260ec0071b861cd60eb832d00a6061c0398734836b1b6436b85630aca1b8c37483af1f3e1b6c7868e8d071602cc16381b518f610bc7ba41b5830e01cc0da878910c21d8404e842f183938860298e21065a1b5c36d8e59140138de1ae89d49c43061c03986d91e1a37e474680ad071620060da8a1114121e242179222842b1d8404e416580a61b8c374807b075e3e7c0c380730db620040b2803b042a0cb4707836109fe3aac1c580b318f610bc04e876110c21f8c970843119563d5a1b0c6e30dd20d82707cf3f19bb13fc163421580f21b8c37483af1e1a3a3410a87589957051497541658dd21b9436d829119560cb40b28cdd09fe3aac5a38e0e99bb1b6436d8c7316960e2c1338dec82cb1b6436d81651e7d32ae36c8f0d1d1a3c841c58c0f89fe2822400c0070db21b6c6df8dc31b6a465419688009817467c3a847358e6a02723c5c6e90dca0a4436c86db1bfa383c27f8b4b1be21d443b9c03f233d1d4637486e307560b1a39ac75d110a1e8c126838d84c64a0a0b2c4ff13e901ee33a86db0cfe01ec051817b02ca39cc73b8e6900ee014c153864d260a3a049bb875104ba09842348e671bd2098c00c8031071a153405587351cc614f40c984d4871b001c6d9844b231a39d20b2c07b0146001c33e86750db605946e5864d071a3c4c130802119550e360b2864d262a1cc43c5807b1de64c447b180071b9605ec04f86070ee6302c1c684211c6e014c0038dcb00e6380c055809d0eba22143d1806b049e00fc1358ec69817001c6e581a51e9605341d2831c8ee70684215416580f6028c32687731df2337472a8309181605947c64c0b9f2219f433a86d70db60cb46078c0b0c5e17746044cdd8ee6001c6e88f51028a4ba23b9c64d0f1601ec051867d0cea1b6c7108773032e33749bb875104c200846558073000e1b646de8db11bba36d46dc8dab00a60c2423480310156279c956842d13bd3376710864d19b93686303939099bb1b6c66e832d1c9e1b6c7848e610612275266ec6d90d9a1b5c36d8f271b423b8c723830913be27544f38c8113d51dce33a8e210c9a01ec051867d0db606943b982610042300c655c5dd2311300e00386d90dae36f46d88ddd232a375c1848caa8ee733741968773180533767938ee31c8e0c2466e4e218c9a01ec05186db034238842108e5b0032098471c4e5b813e01aa71cc6d90db638e419689f50db648a4727c60713f9300e36c86db1816300c720c607245138e679393251e4138860038ddd264a375a0b2c6db1e36059412e823505c249cc55148d98612034c153805303ae23623afc32d24a101ee933807a8e0702fc3af432b86561c0c8c04de58dae1b6c4f589d506b6275a3afc01925a91536955808080f701ec710875f1ce501ee94480070dd21b942a6864d260a38e403d8dcb1ec61cc405f8607084201ac01f803b05263b1c701826b136910ae36c939f149901ee21586d70db60cb403d8ef91caa3e4402981d701a60c246078c0b0c5e23669c4822480f710ac1968e41017e01ec36d88d91e12391477e86070b960144069931d110a3bbc63d876f074a04440978e8891b302fc19686db00a60c2473085c12642393c2e5931d110a31ec3ae83a5013a38f421080ab00d600ec6f2477388623a9c1638f1f074a3d72218c4ff24760c2477f407b865a1b6436d88d91806302c21785c10c0e10c40698f0903ae0c3c08c877310c21ce43d38015049a009403d82630112385272cc9d506ba27b2720c0070db636f46d8931b1bb938e632693050a9a10ac00386d90dae36fc7898f1b1dc6391c79380bf061211a466e830f2316108474680ab1bf238de01d806a99bb1b6436b8f21273a32ae3828c5099030cac28084f90e06180c2fd918091cb001c36c86db1b7a36c46e59195274115362a6864d260a38e471b854d0c9a4c142678e3908561b644728f63273e1cc43038a4c91cb133c98292891c82239477c8ea32546014c9db8f1f1d3e108404e8c8101563822472c32d099e1b6436d84690c0e239465584ff0b963aac442875d013a02ac66e8e0e9c830cb426786d90db648a44fa4e37828238da71cc0070db21b6c6e58dd11bba0cb43038cab099e465271bc123002e4c0a6ccc77b09fe001c9d68dca8a9b15340038dbf028202fc9734c158ec221844168c15099e3c8260acf1b1e4e11a460a8e6a8a9b3c6c3268f2708d23b8c02980071b7e39ac21592891d1a153404e80ab1bf233762108c80997304f40334c818076465a2a6c4cf1e4e11a479084ff0a99305694b8f12959300ec975442b88560a8c1508ef2885710ac789476d9ea21dae27f8f5689e3093400781d702ce3be427f8efe800f001c91292f5000d0026430876a800f001c0048ac91ce5002636c91bf09e23204278878b182a2b240038e810eda39b473b8e6900ee11a4004875f83160dac2678e388013))) (q (ReplayFast.packedGroup 6 0xb3478f42178dc601ec37483ab02ca044c372809f0326085c6018773051a4a0a160c07b02260594046825d02ca11a418280b7022601ec16080a4860b014c03d8165011a044c7cf818700e6085c3c58df9015a305404e425d800e1ba436c86e50db63774793938b1f421dcc27f828d1dbe09945a5408d811a3c320b2c11300f63e7c0c380730dd21b5c37186db075e0e3405181651df23cd47c88ea300a60e2c05984311f12068472a931f06122fec610832d0c663c6c71582d482cb0e3405186e30dd201ec1d781130db6109c0d0816504ba0b3c13f83051d12366c7488eb31c7a3a14184823124e60c3a182c263058e13e42808f9f030e01cc366832b071602cc98f842f09e2180c2fd84fb1b3e3914182830e89f7014c16a44f19e123b7c029823124650cae774939b1bc90c3e16384f90a021b3436b86db06564c7a0b2c6e30dd20ebc7cf86db02ca0c3c7448e8d1d6638f4184875e861f0b1c0c38073071602cc98f842f0b82014404e876110c21f8c2788607061e3b8a278c1871e123c9c18492e0884f1b8c374807b075e109c70744378db21b6c6398e4118f50e3637186e900f60ebc0898f9f030e0e3477c8f351f223a8c029838b08623e2479a8ea3016601cc36c86d7142a28442b186330aca4972218cf910dae1c1450a438d8dc61ba403d83af0226001c1c68427086210dc9728db48657180c2fd8bfb0656308221bcf9f030e01cc00386d90dae0e2c05984f11e1236f49648563086e1e244308761013a01442678e4489e302cc1c5818700e61b6436b805309e211a404e875b11061e0c27d84370ac513ee0598469000e32aa278c05301660e2c0c380070db21b5c6ee8563086e1e1c4398771250e034c27d44378aca02d401d81b7024a022c236806888633e7c36c86d70ac615942188e891d664b1c6f680ad061e133c71e4431830e01cc1c580b3115e1b64400442780f6044c37186e9075e109c75993251d55109e36c86cd0dae1b6c1c5842719ba369c50489ed142a320450844278db2303c7d0438d8dc61ba41d78f9f000e370c7748e91086e337479f92e51bfa02ac18784cf1c950b3e37486e50db649ac12e41658db618249bd939082270594318811282cb1b94374807b02ca0ae436d825d04c2076c14a8113036b02dc052411382ca1b6c15c826103b6073c03d81131df23cd47668ea300a608c41c580b323761722089c07b02ca0ae436d825d04c2076c0e7801904c61b5c2e4809f0c9206d40d0811306c2001c6de8db5257e4b6c029838b2375044e2de81cf00323e7c0c380071b863ba4725939b00a6034c1128799084220bc0348775024a044a0dac09f0dc61ba41d780191f3e061c03981a51c1e06d4210811f00d106d60038dd708ce001c6de8db5257e4b6c029838b246505960c3807b0dae06d405186490b7a059477c8f1b059e064c46c8e54859f3c6c0eb80531e6a3a8c1c580b3237608e47c64165836a19d433f8165049b064c0cb84d4842f01ec10b878b0119085e37486e50522001c36c8dbf1e1a3b8c7908e4709fe0c243a88b3f0ee637c20b2c1b5013e01ec37486e3075e05940d0824d042e0cb4167803b06c3108403542cf800e1b6c6de8dc31b6a36c41c5830917f5085e0d08216849b1b8c374807b075e06d436b80a30c9205940d082c70b7a3e7c0c380730dca1b6c1488217065a0b3c1268e89168e37d2126c05303ae0934950822504720c2472f424d83ae014c3cc8795105e21cc3b187a504a20934217826725ee0272167c6db1dd24e6c4ea42179f3e3c347718e8d1c8e3c8c029838b01660c2411c8cea82cb01ec0b28eff09fe0d820dac07b1f3e061c0398007036a374477c8f1b00a6075c1968217059e00ec8cf8f50859f3c6c79a86e90db21b5c37286db0522382413380ad169609345a987a3110a1d7404e854523163e2210bcf1b065a001c6e88f350dd21b6436b86e3075e3a8c1c58217016a00ec167856308f201aa167c6d90db631cc36b8c7f0dce1b8c7c485410b0231d210bcf1b1e6a1ba437286db1b4506d603d86d90dae06d48c58217011a1e2c468803b18160b3601d808d065a031436c86d723163e7c0c380730dd21b9436d84ff1dfe014c1c688850eba1e4c3ef8427013a13c421882cd059e3d5c91b877306ba0a345a94431865a031436c86d72316061c36d8c7b25c210b42188c6f02824aec03444f1818a1ba437188270755109e36c86d723163e54373866d0db619fc21784271936108422e91b31ef6131471884ad19490e36039877b0f460e3427848d18db21b5c8c5807b1f3e061c03980071b7a23948ca8dd700a6075c3a884671b32050c442875d013a0cb40c380730db21b6c09180c902ce1dfc43087a7049a0b2c55d478b865a01ec7cf818700e61ba436c86e50db60a4446d878b04ce02b45a588d1169e13fc2178eff013a075c9c748db800e1b6436d919511b636aa046c32d018a1b6436b918b000e1ba437286db0cfe370c79f84ff0ea205343b9828d1d7e2d2c1358dfd007602349838069230e1f447128f331e7612b465042178db21b5c8c58f9f030e001c6df8f0d1dc63c84029846709fe1d4410b87358076467a10bc0071b7e053436c86d723163c8406280731bf202b404e876110c220b40e285650a9106d603d8f9f030e01cc37486d90dae1b8c36d83af036a3b8c7748e89065a) (q (ReplayFast.packedGroup 6 0x147228bc6d90a2d16ce34b85b28b771a5c2dd45b78d2e16da2dcc6970b71131e34c84c689871a6426144bf8d3212fa262c69909891b1e34a86c6869b1b6c1a643498db60d221a2c6db0689147e36c851e871b10941c64795800e4b3a3c8c13f27091e2e35692008f0700fc8cb477f800e37523bdc0071ba11de60038dc28ee3001c6df476d800e36f23b5c0071b711d8e0038db48ec3001c6d8475f800e36ca3aec0071bb51d6e38f86fe8eb3189c37f47518326050c0914749a6ea016a39ac19302764932398c74910e61edc16b47038f861b8e43387ae8d9b08dc75d46c3816248c2318c4610afd18261a9828c8c0718ac1464601853a02cc1c582d08b974a443d145c984620b4a2e3c18700a60c249b545c1808603fa280d34f0efd13ee41787e4886f0a9c029818725c210dc91b44f98dde1bf41d544f1854e061c196923706da10de3ca88730fc110c687e830920ed0e3603d939700f61b5c36d837f1d5e0e343e9807b056249dc36c8a4d00f61b5c36d838703461daa1c6c07b24ee39c403d838d24ee1b5c36d837f0db23c4417089f5049626b21c6c07b05621b5c36d8387034649dc3b5436b807e471a195c03d19710b364418778858f01c4056826d006201f2110c0071b8d01ee088807a842f03640114111a46a19d433f9239033a135203dc07b26b6044470c93048223085c7a5821700f604441638f2f000e372c05e935b1e263d8c37486e70dca05343b980671d8e0a3401d804104ca380c1108f60858f001c6e580bd26b61ba43728d93071a0a4c01d8067029a3d2a10bc111059a085c19582c726021db2195c66d0cea1b8c0a686c3064d085e08882cd042e1ba437183ab029a19b433a86e30d860c8a166c32b065a085c088807b26b60dac166442b83b2109a1b5c07b084e00649ad836b016e1ba4372842703b20a340444427857a089a1b5c0071b861ba436c86d70dca0a448c588da8657044403d935b042e3c440038dbf017a3c6c78686e90dce1b940a6877300ce0a3401d80411bf237c478b822188ca112c4d44217822201ec9ad86e90dca030c32682210656364c1c682930076019c0a68f5d06d6085c7a8436b80f60444326935b06561ba46c986e5071a0a4c01d836a871b030c15782e7060a0daa195d35b059b001c36c86d71bba462c16642218222030c03d935b000e36fc195803b04410cae03d811126b6364c06182af0dd21b94195807b26b604441d28f1086d7030c03381b91da90cae14982e6860b0064999425d83260292110c067029a3c42088c6e3022201ec3728e190ca5044603d8007055e0444110825d1b950886088807b055e001c110825d1ba10886326811100f60abc110825d817e1b9c372842100d600ec0208da508ca156423f4221a6b64d2c15780070cda19f437286db1bba36fc2348607065a172c442885f0c76376c2de8229232207646e785b31b72168465a411180f64d6c0888f631e26193439886070855027604e876110c220b42a4411180f60abc9ad8007022237442e38f51034a1c0c999411180f619349ad8e38811b498c128407b82224c04088808d1cee01dc03d8e731cd23e7c1108e711cda001c6d986e90dae1b9436d877304ba399c735828d0462099430042219ce60dac73680531cf649040038db30dd21b8c1c483ab0ee6399c11883050e6a37a2088c08d1cee01ec7398f9f1cda1ba437183af1cc639cc73487d3022210bc3ac411180ee02cc0c08053013a1d6c44187b31d7608e473e408d80f61b6436b808d1ec604448c58ef31ed613fc1108f4a858301048c342219e5e001c6e587731d8e08c412e8f2f1d8e1ba436c86e51e260a341328a7c8223023403d8f63256e3d2c7978e9b01663bcc14d8053000e372c36b86db0442030421082c1061a3b1c0e88111014619242de821f0f22220c3d982d304c609949d1430f85721922088c0b302fa1b6436b8563099e15947b38e5101a604bc9b88110861b00fc03542c1800e372c118806b007e3b1a110ce9b02fa001c6e580730db63dac23380c104420ae413088e3084200640d2814500d108860038dcb01823cbc059805305363dbc11c822102cb00fc1b0408d8db21b5c0b2918b0119085e36d832d1b41044e28084f9230102360b2811300f6001c0468dd11f223e24382821704ba3d4210bc0071ba2085c3b98f50811b02340b28007058233746eb8f5704bb02f436d814d0ee6097403342c182260234160830d1e420cb4303931d086d0c360468cdc859b001c6df91951e3e375a160ccdd1f4102360b2811300f63e7c0c38073000e1ba43718389075602346e88ef91e6a3e243b98053276e3b3411883050e6a382210bcecd1e6a1ba436b86e50db63c6c146832d06190236371807b0dd20eac0b28113000e1b6436b808d0582085c6de8eff09fe1c1447587350599085e160821700a60b3439a8007232a375c38286d90dae2c0c9c092da859b11a410b8f9f030e01cc37486e50db60b3c05082cd029a1dcc14a825f0032019a182c26d015a48ca166c007232a375c96e809d0ec2218441693788583085c1c48f9f030e01cc0038ddd1f4205343b993b705822b2470a42c19dbe02b413684f0842f001c36d8dc3017a05343b9821704bb006401d935f04bd085e00380671b850236371807b0dd20eac0b28113000e023412e8217058236f47718eff0f16) (ReplayFast.packedGroup 6 0x47949914f618a7a14627aec3ef23b13d5e2c880229ea3204c43f86be9e8f1a7435f4f4390ee1afa79fc72b0dfd3cee2c8858f00453cd624785169e67125428c4f2f85b64d12795c3510dfd3b8e2928ee29e4f19140524f23a6760e42790c3390dfd3c7e35987169e37215c4134f178dc2195435f4f138ab61c5a788cb9b0d750cd617683349e1b0ae4784c1db04b53bfe03b80751dd13bf65cd86be9043208477cc8790d7d3bce23e80a49dd3161c3084ee38906141a76fc2b706864bea76cc6b30e313b3603b846910713b1e00b82089be314cc28e41b1836237c403e4ec3808e022a75fc32d06d938960628e249d77065c3d04eb78d2e083a759c02d0162090c20b805e9d5f00ec0454eab892a145a753c19901be05c2751c51122d93a7e35987149d3701f46f881b29d231a240ef80230b1e0842746c38b03021d22087c18b0612043a744c4950a5e154c28b4e8581b206440b84e81a54a1dd25a5c265169539f62e985d70d1139ee2cb86889cf3028c0e143c787920f1c344408d80ea0a8c196808c9cef491410f45c78612171c925821c886310c489d4e7587860ffa1d4c3a907461bfa739c48d097d39c699582509cdb120c2814e6b8326070a734c1d126a6491410e4e678e560eb2731d1ad05fd398604f837c9cbf067c0524e5b873e1bfa72ac6b30e3e155c38b4e5180ba393e9b6807e9c9715ec0e54e47a3f20e3a722c523101539060a2836a9c7b1e9494785c69c73194432786fe9c6313bc0b34e258af60722710c7210e29387629c86fe9c330cb40c381609c2b0dc40524dfd856237f2707c1a304d11e3e0e9824f0f1e0802704c1b30f121ce2701c48d0fa137f60d18da49bf301341ff4df5833e09a26f8c7530f0937b61e184029bd314b43704de58536171431d4ddd8ed21d526edd15f08d645726ebc2ed06613756060830c9ba314e42604dcf82860c726e5c7451b8f4a146404dc385f61efc3f5838e9b7f46c439c4dbd817636e622f808a9b6b0ef41ff4db3a6a24b326d8c29b0b8a46f410f4dab9072497a6d3c4ad01e9368e966939302c53296652837c9b43002439c4d9f865e46026cdc1df0421366602f92450fc533ae0c28a7c99bb1a541904cb9807e019a655c37f06fa1acc652c2bf0e2518c60458631039132862bf81ca99330e6418e4c81830a034c966428f8b0a45f2145c28f0df60a2a63fc045016e0a240444c7b8e220afc1c24c73a35e16aa610c81d0a053076194838906f930560be80290e91303e1de84029817010c9894c03807e4b5a5a5c29903a64ae41274b478dc21fc41c843c387860f043444abb8e3e1acc2ab871294fb1d1494292cc949b1f243de478f8f1e1e92475c14711cb00f403348e390be238641b856e91b7031423f48d99012217a468c79723620462457c13f01fd225e09687de91274a3c08c489181a604622a6c0710a990ee602983b88f77014c3dd470b8d9e1c2a047c29b011d223e0bf9280911b46ac26a44f180a613c2445c07526d1222614e8eba887301dc21c48858d9e4ad2441c07126dd0e0636783808d931a54364487b8db64742439c17f26c921c60bf9340885301c4214486f8daa4b12436c6d5261121a6003919490cf012410448658d9e47f2431c6db2395017e027805e80b7013c02d4061809e018202ec04f00b9018e02780628c1f1b4430746118da21842306c6d10c19182e368860a8a0b1b4c28245038da6140a2d4c68f0b5116ae34785aa82c301cc0b0421d80a60872040c0710101093e03a824e82c701cc0b1416780e6059a03ec07100f910d603b8434844b014c112421f80a6087a111c053044504660288118822b014408a411780a2045a087c051021d10ce03b843280ff01c403f42ff8d260bfa17ec69305f90c063498300896b1a4425a44b98d2212e225bc691096d12ce34884b285f71a4c17d425180ea094235ec68d0d791c1e367870686631b5419845078da6141a19ac6d506690cce36a83328d831a3436044b18d2212c2384c6cf0e1116b634785ac8b4b1a3c2d245a78d1e169a430c6952351217643d886c8f9b21ec3e6479d90f61e72420c87b108120ee445883a900b222c40247ad91161eb23c7c8730f1d1da643987688d53220c354458b9106162a41cc8831c391cbe441872e8fff220c42e47f391061ffa3f8c7f30fe11f6e3f987da8f8f1fcc3e347b18fe61ec241bc839106d209641c8824902720e440948099072202242bc86710ad212e433884a900f219c40347fd90ce1ff2421c86710851cee44b873a90a3225c4284849912e21223f3c7e710c9213e3f3884e90631f9c418481b8fce206a3fdc7e70ff520be4178862909b20bc426448b90c2122a416c8611059206643088188f1321843c44733910a1cca3fbc8850fed1e36442878c8dc3224c370485f91221b8241dc8890dc1209e44786e09017223437046a990e21aa2334c86f0cd11cee43486688b1720ec2c5448b9016122a00ac73b00291ce639c80148e671ccc00a472f8e5e00523a4c0af009e1d22400c32d030e0a8c1b347e5856e0dcc13047e380a632623efc0d300a249d23e9c693262d1ebe36b92088d8b1a5436246cb8d2a1b2a3d1c69523451e6602491c28b6b1a5c2da47198dae1c6238ac6d70e290d1e36d83468e271b5c38947178dae1c5a260c6990981146636c85188a371b6428d451d8db2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc91054058e3a1bfaa01c17f2803032c96653e5846e0a6c9f253ff83164f3203fc02f015601fa9fec02f01e94fee3b4877ca7f300bc0558ddca7ef1a0c2624871861221c2040c26d01014fd643e86c09cb715244188776874f0e9c72d53f3855215329f8c24b22c94fbe3e38300a7db1af490282fca7d702c411b829b27d320e491087450006016a9f3c1d707714abe15092ae9cd308cc73453e5831645ca9f1c89526614f8696f821ea71708c49c553df891a46629eec6ab23d54f6e9519302871b0e343bd51178a4a445a986d30d26454f6629c8e72a7af196c17e53d590ee1efc98153d38d5e1c948f553d18b0e18542d34fdd8b1a16d27e4cfc91fb94f3e7668744a79b0a9c8b953cb8e564d7a9e4c7bf06014f1e29c8f6aa78b009c93f44078d2e101a9e1c48d1f0314e47c053c18d3a1c1a9dfc35b240d495e0c29256a77b21dc9ddc7bf05f54ee60fc87d2a76f07f430e85ac9bbb01fc6ee80f4a76b18842d943dd87ba4ece3fb8746a76318a437f53af81de12e26e1c2eb1b854eb611882331fcd4e9698282faa7474ce416952018d5e48029d0cfed025e3ed29cfc1271f6946f68de812d0266410a8ded0490252419a468c8d1044920ce8de8832a73b0d74432838f1fd31fc44504fc984623fa27dec2391f913eee7dd82391f79426e11d824321354e6e1b99399869e0eba9cbd2e726454e5602c8fbe8d8b1aac3625391846e08cc8684eb78dee3ada9c7c0670032089a9c5c29b077147ee0c2818723f542a61a8834680d30744154821e807700ec05a8068a14342a411b90a0a47302843888648887b0efc21e4803819a058a288c51102f11d5e0f28226886b10d431d882f1005058619682670eae0584001800f24711d5e3c0927b0f521d5c445800500f94e2627f8166a4730a6491c4891830a22429c2c39907420d129c1c0b701114e0624b83cd0d114dee1508224a6f3062c08c52ff830a034c0938da2859701dc30381d70596087c97f879a85970b2c3d5c24f0f564bfe3f3863a85970b2c97f863aa6ef0fec02485b8a6eb3c8c3605373879a10fa98cc71f26024aec39a9318a6df209c42b860aa6d721443de5369939624140778a3ca6cb21dc41f85a4a6bf1b6c1a786fea6b319043588712a36b1a7c35d4fa58c3e113240ac72d236912d61eb8815096a198c33385ab260a0bf240ac811102a210c3e38fa4a6a30f5c9a7c5870b494ba632c865b25d14d2e24a915d0a2d4d1e0ca9228a68b1a7435d53418b1a16ca1f9c5230a82140a1f1c3e307e6008a99ac35d07214bde34992f6a65743b487e860722094c968f282fa9cef39dc02f53218d4e16248c047af8d621eba98fc3570e294c76294869105e20d8c94e52eb8c2e4baa98dc5850d1e460298cc48d0aae1acc26a5317902612c298ac8770f7e4c8a988c2fd261b1f1c44086bea61318b438a53078b4e4c1642187c2a6070bac17e53018a6a3daa473c46911cd4bfe4179326a5fb1a341b18380a5f7070419152f7a35a1f4a97ac8770f7e1f4a978c5870b4d445e24184b2a1df1c9c430506f849610b488b906f061243ba975c587049610b430852e989660bf4973c7c710294b8e013805a9d6f3adc14952e190ae1f6296ec8271086169296bc6fd0dde13e40a183aea5ab215c3064f1b9e361832967d2c10d794b2e24a855b0a3d4b2636a883aa53b1b5494e52c78d424b1a8f4d1e911354a8e3e392a2a58f0c54962c6bf25831d0444052bb8aae160295cc2ed23e14ade24a851ca56b009c02e936d0851293635082f105fa293418a52ad8d420bc41ac91faa5570d4c17083b09f2b3e5425852a58dfa0ec2951c8810d794a8620b82410b422b6294cc2af2531483636786190c5e483294ec6190496221c961833083cf079c0f48688a53701d414c9326a5330764114529781860e941735295887e11142998f32a52301dc2338838a517090c8815289854e063c953528783ce038419f82f6a507066c1a18170a5031a8c3845275818649ce0ca80a4a4d7030c931c1970149497e36a832f10d532e605e8cb8a4bb00fc0344895912a21d28bdd17b0d79495624b84cd07921a22928c5870b55493e3468b9b22d1491680981311ff90c763578319863a1b1a188c3110cb60c62920c4ff086548e61339238a4770124082523980fa4d1c9b15237830a034c0b0523385620df2918c2b105cd369e01b8da6a45b181c31e5229856e0292913c0cb01a63ffa399c3b50e661d1a912c7eb0721488e3a3875300f948860289254a413074c1359362a3fb1c7c38951f98aae0dfa8ecc2df06a618ac04282908b970a6416885cb26c547460cd8343056e0df28e5c34304b1471e306835704920d128e1d1e50fd946f68b78706a37716142d3489f906e227a8d4c7270dfd468e29a86fea33314d425f410981b205c2081c109002e040a8cbc3cf0961465624787d0a31b0adc1c25187891e12fa8aec3c5081d41de42088549f4b0bfc33285aa880f188437f43fd87fa006c2034fa18e461bfa7cfd1eb0cee16d27cdc2eb0f8e0bea7cac81310bd3e462a085230ae13e36298848f09813bfe30a8efe9f13203441f85a50cc612c27c2c48f09893e061fa84c48c1f186444388510c1d3dee1f78f75891a130a7b9c2eb06ba0c527b7c82710ae18421e0c6830b6a16cc02683c107fd3dae24684c09ecf0fd42dc4f638fae) (q (ReplayFast.packedGroup 6 0x18748b3550b89ba13642378a1ca92311bc4d344a1aa0e532c28a84732922161c36886912a16136452d89af13c21a740fe82eb29ee1f0c3de88430e761284928550b8c2a1b448b3852914b626bc34e81fd0d7e21dc41f87bf24a212bc18054918da21a445298a63136214a4a485507939e532c28a89cb08e6267ca8395098a522722a83c6912a0e07d44c15507a98e17ac23789c0aa0b1a549e555038d0e0d32598cb31166d524634e8619292154061618652a9a31a7ca6854ff808a0242420c2eb23ad16ae348880b108216ac2c2878b14c953f63488a6914b61a7ca4854fb89b25332a7cc1fd29ef0bac17d53efa7de1b82a7ac82710ae53c2a79c1eb1fb946a61a791a8a8c71854a3143cd8042006c1e654f18b1218bc30554ef8c32185c5944f9b855e0b9e06382e697073e6c3704b699706187430d8b6897072e0c30f8d46a8c7186430b8b66a817518c12d43cd879a0efca0554eda9da28a42958a3aa9db14b42948a2ca9d7011404554dd81760a42a6ac2eb29a90bfe42288470f8e204ca6e82fe8a2b1454a6554e985860a32a73c4d913c14ba626c84b2a36b177c8da44b3a5d212caa72c28d0522538e022944ca9c31a844f5548d86ba5232a6fc62f2941537633384b69a7b185c30a8d3ca9b7185c30a8d48a2cf1a44370885f10763bf43e3881310ee196434e86c122ce12c42d08a62a9b3185c30a8a2ea9af481435d54d583d60beaa4dd49b087d534e24e816f0a31218e33d8862a9a3177c35e54cf8c364282a66c6931df9521e30b9486a9970f1421f54c9941a0f5c50145158a2a46faa22c48323e5145628a853306a251140b68f2f08ae0a42a63c6d10b0e1854a62d1af0b4d530e17593bca6df1b442c3861526dd53062c694bf8d6a1a22a5ec53908a212fc248848f08893cae36d8f2aa96f1b5ca5b54bb8be2179458754b9a7921afa10bc4bf09820efc10b54b78d661a22a5ad07724a13be63eb869d1df152ce1a991a8a963036407f54af8d1a1a3c5f954ad9d0a160278fc71d1e3d517e1ac94788e371c6ca2f54ab86ba51e2a54c0c100d5529e07582fc9dd3185477454a5864e3b02a51c66705f55286352835d0e11522e35086bca3e71b442c4869f10d6522a6ebd1f31bad4ae636a86932571527e991920526615276222949b879a0efc2d95463855a518a0f4c1e903b616d2410c69d09b220841f9549989b2137468b5497823a008aa4ac3ed2681524e0cc80df02e5524626c8efc89671afc43b87bf101a12caa47d3bd0d8152363e09302a8d71b3ca35548b90ee1af2a1fc69d287e21529ebc83b101621dc8f293d70d795226077890ca90f16247b753c9a79221da1f9c48307e5521601182f52907126434445158a2a46fa7d0c6951f41520600d820ea3531a548d44335866a47cc3e9547f9e5e0a5228ac5330a2a3ccaa3ec8950d7d51ee3e382fca7ab4f548b454799e4645a2a3bc3f928eb081c2dc54738d1a1a445f0547183220292a37c58d08a216caa36c04d052951ae41d8877266151a62f28d7c9edf1b447b754678d9e20ec43b9344a8cb135c26c8a24a8b7135c26c8d20a5cf21dc35d44b989724b9c18054598d1e516228ad45b1d4e145421d846f1119518e15c8652a8c3028404f8261003a05c2a2fc6ab0e2d517606c8106a8b711dc129816d01495166368861528b112ce259866705f951662c38f6ea8af1b3c34e8efca8ab2e6c36054538d3a1a845cf542d863e3d4a9b2c4d709b22f1a5fbc6cf0da22fda21ac4690869058614e81609d3702ac74d408d830e023244bc0af112d42862ef93649d6f1bcc75b509ba1364282944c0532511487e057921e9d7f0a8c75f45c7854e171a6d8c2391b61023e058808e874b030c1d253fd8c2a50b2040c0cd27f900c60188080a71f0abc9c7538983124e229a8c61526a149d61589274a5771c7c95d4c1582663052445c2a3111522260598888a8a311a421c4883804e220a1c0c68d070150860ce9420a5571cac95552518c2a4942a27c35d10c931ee0d18c7aa89b02ec0454e25832e38926dcc0b71b7110a6054842890c70d3c4314511833a144219bc2b7066d512e38d93dca6b31c749ac4ea3833a3a8a6dec0431b795126220843f091e0efc26254478b121842a22c5190d0e46e2a21c07300ea0cd2869c2b901493f967f28fcd046e434a7f2c23104663f92a20c6930daa209aa1fc8790d79183e368860ea87b0abc116543b803a005c1074e218d6638821d2c3a5039150e60ec822aa86f04b49e65435826600a4746460184ca1802a19c1a30e22158a9bdc1d726f550c62ad8f32a85f0124083542b8a4a50aaa16c3d924a150ae2968a2aa853459c4e954278a6a1302911c0272445144607385109d5f492c08b40b5816a3aba080c03d01ae04f40805425833a0422a11c59500454dc61c38385069e46e28eec1e123b9488e054922300b5225e0c2812d26e2225aa10c5130ac5507ea0f9421133e07e44d8542183e607d44e5541f930226540fe8982a83b006c07f541ba726059aa0cc1c5102a070aa0bc61b0b494d9634f858526ca1af2a0ac2eb2301504e30d917ca82316142ef86bd10ee20fc43586dd0b49503e29c84c4a81b149424184b0a71707449c551cd81d64c0219bc3372399501e0bf9406a81708242dc4db39b6606caa04c53302e536ce0bf80cb1b6506c605581b0a80f) (ReplayFast.packedGroup 6 0x2cca78bc48322e934fe00c802107fd2086216882096fb3c5c3e382fb0cc2196c77e4b6596fa185c30c8b6496fb34fc30f8b7cab0f561c2f285e715a9346668c895eab13136426e84e112b5561e68085f115e55616350869f1885346626d84df1a3135866b084e31a0d560e6b084e712e1560662c84d7186155fe17586a1062555f639a9192aaf755ec668536585920e3a5f0d365178e2fbc26b8be0a6cb55f49b284e3177955f65e084dd17b555ee2718cc292df30fc26e8c2892bf25dc4af84d712dd55e6ab98344a8ab1a34a2a4bd38c3e2f4a5e6c52b0a462f32abbd573068d55d624694b6aae70bcc17a8022aae30e2c85c51e7868e19ec8f351f18d2647c2431c8632ad53c5e4408f16aadf0ab412d51e78e420dcc8f383492adb0ae438a524381ea490c0d9556b8e420dcc38b5569910e20748ba54058d2e1884a02556787ea54c2ab2c69d2621558e34b86db05e616443444d519aa2185c30c8b6c9aa32e3430f8d50a38f162431791c72501557eaaf86170c322daaaafcb8b0c3e353a240c4810cce557aab0c1f305f552563139494aabf529c262555d83d64af2aadc1df041155660f994f6aaaf1a84a6654298da650a21c9c83b0fd60e4aaaad3312aa745f443b86652775554632d93a4a7934f24360554f8a7212faaa6c1f91331552e0758f6aaa93189479555478c4216eaaa2d3052375550630e9540aa87297c30e89b4aa4f07f40fc8a7ea30f14c48c34d73855e194a69ccd390a4e148c6a04d399ae614ac69c4217842e549c220554183fa2e0a2cac5950d1154fe0fe81f9150954f652c8523149d473e5e7852717c9350e8dc91cf068d34ee6a185230a5634eaa9dc6990c4614e49e54d758d1a3bf26a1cd430a4e35d2a9cca090a46282a788c68d1e2154de298848f097e3e341df953580961002a1fc5e5287e53c2a99c0eb260554c61df843eaa571a74a95552f87ea12faa96c621268154ae34f8a68aa5307ac2da424783e62c1210bc247091e14c428c82172a4f52f412355258c2a18644d84217887e008400d8216aa4728d42958a58aa430d748b494ab10ea15a48b78864aa3f294c2958a2eaa3b03ac7c65519aa324c0aa8dc52b1409546607584c0aa2f296c2958a36aa2b272429589c2aa2714c4247804d009213121e6c62107992e0e3498b82aa230d748c24f2183fa3c82a87d50f14711cfe39f86bcaa1f148c51d550d86ba370a8bdc61522f64d3aa83c61d10754c5e1eb934f108b4c5c4224a7783fa07e453b5505a35e4d3aa7ec61b07b216aaa69c4d707ae12c2a64c04d080551be34f94cc8e0f18bc3518706a853120c2d54f4385d621ac7a1538f87b23e22928c1f522f9091e12391bea35314942948a469f2b007412d4f5789b2314a790c1f315e13a4605f938e848f091c31194ca90b70baca0f82fa909307e454342758a5a209a123d4cb048e14cc38e884904ea191474b484982da0dec28c86790e2d1ec629489e08f3b212443a451585d61a9c39d42758e3a1b6c76c87130cf219ac790851884df13645f64247a99614cca6985150db609bc7ab869708de4f2c50c8a07148a29044d58619138a1a5c21d8447084a228c0f584510b664d0434186850cee28fc74894f1004a215442d898f23ca1e743f887b1059217a413a830105f6091c1c980cf015e01646ee4f57a40209bc520851504de532c4e289ab0c32291451e8a4303fa161c34e917d0bd611bc50c48a38b7616d41fc8f5689431b3c34e94cc84df532c23985152996128429994d30d2e4f2c348843b0db610941378a0b142228544d285290da21864413885729e212547ca8a0e84df48048d4851529961284237842524a209bc36f8529143a296452b84dd0d3a1afc43b87bf10a653c452a8fdd03d653dc4f0426f914609bc26e935189b22872451c6cf0d22109453589b70c321b8441387c710ae53c45338fdd03d653dc4f4426f8d3a1afc44087f110ee1efc36794cd114618644f3835d29ee09bc1c748a38d3a1afc44087f110ea1f248b788770f7e26d445189af13420bac1ae95072955494634889b914b6289c5378a6d0a52135c36886190dc2202ca7e87c710f23f740f59428a353532c2508bf713a611cc28a94cb133e273c30c8691084a2724294882710ae53c4a3789cc9f2b16347ee86b50b66077c1fc80228943532c23984a08b571a447ca44a18942532c299851526a254142d585332a0a185436886912a1a46a40fe950f0d2a4f2c5058529104e210c23794c924a1543e34884251426296439593cb0a5219c49b785190c5a05b48f08652a3531b6c4db91a91349543636d89d1235226faa82ca0d2a0a29829a8c4a1299614549a88a5f0b57273c52b8a6d136a29ac29486cf03fa18742d583d708de288a9a8d4cb0a2a5434a87935103fa54442948a5b13c2161c368869105d61a94a7b87c30f7a210c39d84a524a154460fe86150da21a4437088270f8e210ca7b925107ae11bc4ec549188de28929a8c6150da21a444d78529104e210ca4893510bde2602a87c6150da21a444e48529104e210c23789c126a217bc4c1550d8da21a444e58a5314c622fc4d885290c321b8444387f10f8e1d048b789e305d61a941ae93352a0f528418a82fd071e06b48b3c6350c66032ca0344a1a9961454a8384a108e6459c52f54c3a98645a28b3ca5714da26d429484d90d9e))) (q (ReplayFast.packedGroup 6 0x4d3a7b3c6271ecd00c60568030a73f14bc9cf562f8c5258ba64ac6cf192959063678ca8a95f1a4ca5754158d265052990c6d12641044e36981128c6302ec318532f8d1a4cbaa08c68f2821239e03b88e6a3f705f48fd4ddd805e3772b1fc7970e96016c002821ea4af01cc92b563d88e610faacfc03f23fd541e3479506913f15bc44f91f685b30b7c16c80a4aadb149c40553198a6a4c62323c6b10c8e1c52a4cc715057255b41a480e502e53c8e79186bca4d70acc93553cd86ee0dd40525345ab3e57f28e7c5531abb526468184e31ab9424682c8fed025241e244ac895268942262a08864a10b01040364fb99f724214848908920ca08cc9e64bcd979a473ab1dc58f07d216ca0b0c0ad02c158e62dd85b50b1e0ffa5d5c5e5175550a62929428ac6f498403d5635a4de1d1ab19c53d0b0124fe1ad893e988f047c0ab496f92de311ab18c44300f558be2c882050b6907a60f48260abff190c1304cedabfe33b2b16d61104c158ae220807aac531644a794cc79fda4374663823321fd589e1258272a73f154c799536b951e138c54b51bda37a3efc9cf8faea5b3092cafa936b0c1932fe96c8778995f0bb4b0f4ca98daa1b4465f4c958da61b546574c93992632a42938c949937187c30c8c9a9927148c2958c92abf7196c8fb54838d6a520a46cc35b2bf520462948811089a197c46c5625a22a44ac1339030ac47068c1a356218de2194a867d0cf222640bc13590d4a19f433c132826d2059433e8138267219d587e1ad8332ac3b50345d8561b879a10fab0cc09f08fd585e02685b2ab0f561c26c84dd1a2a179c56b525981464962b0ac1db04bd566e34281dd2b35584e0cc80df02455846050847eac1f066c0bc4ec7803a3b1ab06d1d50b65582e8838ff5046e44c2afbc3bf0045321eafb8c8709ba328aafbc4d92bed519e3469466ac130b8414a494b89b2252aa4bd49702a1581e39582e1051a0ebc618c2b704c108be117807a92df25bc2718c3095cb187c57247c18f820bea631d1f710ca318ab02c1a102a113f63ea886b09fa0ccaa39c69328e5580e15f8648ac031a947b955ff99820d6463555fd86b60e42afdd36523861f4aaf5c0d3280d30c66128c2909b230c29c8cadf15ee135c585495fabd6257a929cbc9298630ca906c35b17f910d6303843495671a449064aa39566494c5514fe39fc63f2c9c890c0abf30bb494e424583e60912afbc4e3190557d60f987d296072be4a068b02a41b0d6c90655f3a25643741329114a88b1a34a2255f196ba13645ad4efd8d1a54ac77e557b96c22dfc26b8b74a3e71a348f94fe3aaf63f8a559c35d06c62aca67ec2bd0451256e4ad895909ce33f24adc4e109b2256aacbc69d2b2d0b2e15482caabdf14a43e9861723594fae02993ea9a3319642584c7d8a5615d24afcc7d06c6307a272cd1912be13946af558189a20542abdc23d04623f5a6b0c31f2299346e7f7912d046e440a670c5e5151d335eaf78d1b1ac1331e7f692232061311eac08c46980313646004cc5998a331c66b84d719c13316abd84dd09b23312af7cd2b1ae2135c6c44d1b89ba136468d4c638d46318aaf4d4a12bd21c22af6d13d22560e2c858495186b225427f1d0f127223f8a638c2f70785304e6388363182557ae1ae95e986b63032af3c0db01ba1a22aefd5df21e208ec7f14dd78fa60d6c6eb55e585da0bac60255e3a5ea4cc2ad5d5ab2941578610c91d69b870d646e155df8472090c7eb4e1586de3852494d5df09ba138449455df96b613a449655ddabba1374270895cabbb340c274896c896f0be425b55db8d6a1772aaac1fd2aa92fa65eb852717d15766050809f0709438686790e50c0e43a286dd0cb21c2181c86d55d78b0e182aaeac53d289d574e1588384aba31b3c3688d6eab9f0d741c755cd879e4282ae3c3d92b8d572e2ab9358ab933fa438455c787ae33e2678c3d919e157161bc86450e2933c61eb8cf0aadb0de4ab6834488eb11d405255c38e560ebaae0c2eb2b821302ab4c6d10a4e55a2ae0c0eb23e15546aa885a6a8471ad434485938b26508aadfc4e11239494635085870c2a4942a3ec69d28f94fd69fa85a6ab7b01346cd55bb86ae2d1a928c5ed24a12e2e30e8615171556e638e864126b256de6fe8652ab6b1c7438a53f590864fd2ad9c5df0bda2c1aad8c6d32aad3d0e3508f42a3df1c748f74c21984220f2ad7c24729ed2126572852715f520ce0fe8849166d15c64198570ab5b513cad5d1f529ed3e863118fa0ab53161c30655a78d261c2c32d91f0a5e307e497855058da25412488c1f51221569626b83d728194bc6a7b930525e12de636986d116f1568e0fe93a5a74a4bc2ad0c6d30da235da96ac8270b0e4b52acfd1c305f9531e10c85cca8c710b4226531789ae4c5a5b4d46316d14ff634794c6a35f1b4434891af27f956762b184d4820b010c082559b8b6656660268208ab2f1afc8b8870889cb13946825595892e52daa2bc68d28ad564e3339560a427484c1ff518da37246341a351e786e6479aac8c6cf0da2365aac7c53d110e45bc9e0558d85d647c2ab7c1db2add16de2c685b6ab1718847ee54f38c4216d2a77c6b32ad5204626b83d3096211344038810a2eb1b44aab4d318d423d44a064bd38c4253ca5b9d1db0d7d2d8e5b1861f0c2e2dca5b1cd310c322d8a599d4ef17a6) (q (ReplayFast.packedGroup 6 0xa3c0928d690842483c7088e5d0156030423f80cb088e37724aec697007e083c0ed820b0dee1bcc90787830521205e6b4856512ba3ab4060828f024a205c186920f00d63b046f78025028a02ac9218e3e92bb15941478d69006a3ab440b920f024a3d6470881450156490c72e4817851e04946b4841109d63d6440b8145250a500c72e493783f22dc2147cd69051e04d47568d690dee1bcc4ae8ac9197202f449b824d0386258c16c829492c71a5ca0f495d9ad20a3c09b8dd8926f32e476b428f851e1a54485428f9ad21a641478937095a1374b828934851f35a4b88895d0d3224640fc86f5257a0f3c147896b0816256427183d52ca211cc4b1428f8d320a3c30a896ca57b1a6448c81f92e1e25ac34f82f90cce4af2b87c699081625642718967282225c434e917b12d9257626e84ad2e2235a4b89970f0d3a45ec4ae5713895a35a4b8257118d2e1a649b4570f8d32256ca08896097372e6ca6856d18c3a5b42a08c6f51caa2aec95d82bf0b5309343d042f98b0a1a7c35e941110ee0be441f85a8ae1b395495d837506ee1e82b85c08505295c2605d970788ba3b0ab82c41d1ef95bbe34b86952dde2982b81c6970d2a2982a00c18b28014b762c292dcae031bd437596ff837615642c056fd842e145aa82c6152a093c8e3508f22a8b71a5434c8be10d2e55ec0fe8d819aca516c6c056f989ba5be2b7dc6970d2a1a64689cd1328b633fab7cc4e31ab15bde0208c0eadeb1a5c34c8c0e849b19ac338824cade7356c273896a92eb13642708974ade3290c07789d0addf1a5c34c8a3d09b2294ab76c6430bb935a66b18d692dda13744c58697132a177c2058996addb35a434a899a9ad335a42f185ed0bde5ba434a96eb8816299ab74c69514495b9e32187a0adcb190c3294d699ac61a5c34a8d6909ba29826b4c6970d2a29842f396e5081635a2b72c697143d35a634b86950d3211e4b434d638d2e1a5434c96e51ad235942f385f11ac535a634a86990bc617b42f78d6908163412b72c6970d2a1a645788af70bd6177c56a840b15e5358e34b869919fe102c6b156e383f2578aa63c6a7298d1e7eb40943d0ca509163cf8244adc3065c0c88862a9d30d648b2838f049253a2287c6d523090f2e1e5850f08895b7eaf38022adbb37c4b6dd4250a2d5b660f3825aa63f18b498f56d183fa5542b28d65109ba5b427c4cf8925cd5afeb5f8f6aadaf0aec3ab56d583f25542b69c6290b6954be29c952eada312fc4b3565189ba12344b356238d66158438b52c186c61a842f38fd125824cc287bc19d2c45435e29985169fa30864b284fc9a18e3f247e850c7a18e08dc11990d6a18f431c11e90f6ad9f013c05896cd85320852168d6a1047a0b42aaac69d0c3a5552b65c6990db214c437f56c98a824f02b63c02f015601f430f807ea487032c0bf9242ad8b1be437e829096472d3459181f914e90efe11783bf00f522be2468f6b115e12fa698c4d91a615b0e34e917a98431494241858707b2505c2168c20ad834c0429a96bf809612fab5ec36305e20cc2b5dc6270b755ae622b80430121339e06c80dd0a3131e615c87a084470a9c1114c1b99ce31e41b18c1a87bb00b41da844b07ba5ade054805ead6b0ae413053358d4e0864b24512da66a437c896823122054cd699a823f046a43c299ad0d1047243027f4cfe926695ace0628580ad63006c03556af96262a740fe8a8497e707cc0fa8bf2ad5b5ab45cb81f316815ab60fc81f516415aae01f955aad4300acb5056a98486018ab53c02b00b94e869d08139025a41e2b1fc2372c7d5a96013807c915f035c02588aead47133c2c042d1a6720b427dcc1e51f715a8611e805aad3f009c02e5697802e5a5ab4ec2f106655a6e0ce8170ad331cf444455a78d9e569a108c04d00460fa410845cb83a609942e55697803e1002638c021003e31c2b4ac29905ad5a4e01f820f04125a4631485b2ad1f295448381ad141d5a360c981caad1727844c9821914a95a260f082b5044d5a1e6be8d6309b23632b42c5c500d21e6c42785f2ad0711ac2b7567d80a2014c18b46098c4a18226dfc3172cfa01446df565d8bfe5972b40c2bd0459554e2989430aaa3554c32b9550aaa7554c35e428f8d3e0a3a9d1c0b12746017a7a1c6931e8508460268210acff1a0c9b9851cacfb0c4c18b818b259924be343867b09a924b6b3e892f09b224b25bfcb7516fe136c499567d89ce13845b7567b8a92058c9378828acf30d3c1a483af03221e82b23c5871086215cb2385a6ab870d4c17095c2abef0134afb52d58d1e4b52b3bc625279547a635291e910c959d66c88d4f8c36353ab39c3b500721ce20afc04f02bd59c60f2822aacdf0634a00566d818259ae0d180a4acd30ad40525667819a05f40b14e51882a112c72856658ad6060c90f56638326050c0e24395873a0e5437f5655acaa1faab30c625236d597e3a5805cacbb166c3c7556585da55928fad1f52645596e18f913cacb30d64b2956578a5620eab2ac7d52ca70bb4199565185e20c4ab27c15b10d959361f793b4ac971efc36a82ed0e7620ec2908480ac930bc41ac8312ac8f543c0f5824905195916312872b05c2194ab21c6212baf0fbc9a04ebf830e3afaa01c1272805571638e95c4ab531854aeb550f8c2a56a2a02c6d7280946a68d4950ea8ef18aca3b534f8c2a) (ReplayFast.packedGroup 6 0x10a602181068727013c16d82e1085210d47418e9d267e09dc0168eb71d163a943268eb1054a37ac7568e9d1b3a5bac34a86990d160b84161854d19d611cc66296fb1ac61674254839299d710fc750844b0c0e33da2a6c64d1d62098c237843f1e5e3a840bd84690896153221ac4292dd61934337866b05b60b843128263086a17747978ceb1d923ddc99f813911063812675c17b009e00b4675827b050a3ae476d8ecf054a5c8409c8ecb279e0172675cd9319d537ce0168e5099d71bdcb448292886b013c16d8435253208a48b18021039e3ae4207864d1db60a9403a826308de10fc7978ecb02f6181c23492ee886b10a4b75864d05b60b84675933f04ee3adc207864d2dd610a4675827705c20b6c99f8eb7009e19cc37b826308f211bc21f8f2f02f60d2c21a8f7d1f4638447c58f01005a112c23493f2886b1a5421a8f7f1e0a384c7c7823b07ba112c73585df15d910d67378e6b04763bd46f98ee11dee0a941da844b086939be02785c51df637cc7708ef702725a7c15293ce9cd71a643458af315362c5c5838ae915821b44af74ceb8d2e1a6476b8edb1d6a3b242e2823b161e2b6c579846f07b22ba2214c6970d3210a420e83fc8eab0aa411d938c88535bac170862504c6111c237845d2dea09dc76b8def004e10a43aa92d12e3d046e34a82e1063e046c34c8ceb024a040a675d72905b6007408d80d70d2e50ec76080d91cde39ac93a8e93015e39340648ceb2d4d39ae7268f49044e3bac11981d10b8d046e735869505c2046c193869728763b04b9786970d324da447981f911dd39aeb9482e10d2a046c193972f05c604a40998e4d1cd63a4a08dd72900aa19cc34a867105c23cbc08d80e903220c7c0a756a7add65a9aa16c69528595cbe34a83271c4d5cae1268e26ae530b8cb959728ae5b066c074572b802e0d82b94c2e12e495c9e6e9824d1b595c9634a831f1b895c8e08d80e8ae3f1a5402e805f024a0904a5256f58d2e1bdc34c82931d6e5322b75d71f082219bc335869505b60b84326831f1e9a5bd48c880192dd55c7e170971f082e3772b8fc69505c20c7cb8f8dc4ae43115ca654ddd8d2a377275bc02100363adab8fc41105c601ac31286f7241e2574149801b0cde19ac326840f2d121772916c0472de9426e152922c9fdf426c86f910304663fba84dd09b047608d47e5509ba18209047eb434b8696066c1a24fc38376160268dd5df1a3525060ce850b02e924fe49f894086331c8c18c4fbba1363eec7e15489a912274ab8ed59b04155c6e11a823b1fa53f567ea88ee980b0d6c1ae8c04ae3314a44c74fd5932606b44c44fc981ca05c27decfc91faa42fc7de520d86ba4832b8bca8d14ee2b2a7eacfc9047e090411a8fd496b3186c5ac5715817e5c4e020806aae2302fc03755698c2e55a2b77c6412ddd52fe24694beae1f10742d951eda2d247b48b2570d885a51627f4cfe9289d5c0e1f78e72addf1ac42c685dd0f5e4864ac5536f8d1e4dbab75c2270bb95b560949056a68b0bb49a250bf8476090c12090bead471efca7b569b8c42194ab2ac62506a20a427e2d0030b42403a7decfbd1f89594624a851e9147189c45155c98c4e16caa93c0fb023a05529fbc53907ea4fdc7b352f18c2a4bc22cac6d70d621652a3dd34f22f6211c32d947aa9cf27dc29489f2a8eb007c24d8df12d36145a9ddca430a5229629b6c6df259f17b4b6a52bd8a5228f2921c9f50a4a27ca3adc6d70eb5478e4fa852313ed3db6011816f2aed397629589f69ad318a41fd947496e30a4c05c808a92d716441028f66874b0d6cae495fc85f30d6cb2a95fc851f4db4214424d9ad23d645b882f9051e09341d249378c365542147c2f9051e053449b896b024a35a434a8dd91cba3d0401480b100ba1d1494294011eda0e6418f493792d62dc417c828f1ad219bc33586eb0d2a1a64379841117c2093449b814d1bb210547be80c523225b9c3298f219daa177249bc0eb0dee1bcc0aa80bd241e25740358ec100823d34256947f126d38fe35092a329ed377618f8f5896e325ac17c866b0ce215ec26a496b85f20a3c0a18d691eb10be66b486970d3225ac25682f908f23df423983fc902f2a5c5f581f516590be617c896b0d2a272426c89d0848f549c1238b7a85f30be414780eb102e054434a8159063e25ac6b486f50dd6377471f84dd1e421604b868b710a7a0d5c9f18479144d3c8679096ef03f2264a71fc6951c7e5c0a790c6950aca1364b778e3f83f2266a6eec0eb02a20bac34a810b1bba1364a3293bb0f9638fc35396ea9c7f1a544cd831704325baa6eec2eb01d6054408581591c7e0bac34a831f02161bd43758a590b025c345b8853d1bba29ba71fc6a1259e0c541ab8b7085f325ac14788171ad20be25b8c6eb0dee1a5418f83af023e478217cc69505f215945b846658cca0bea17cc0eb02a21bd437596a3094612b434b86950d3225bc6298c5905f230fe2058c5496e3539c4f4493796e21a5c34c893714f52dc634b86991e4125ae4b5828f01d6205c0a8810b02b235a437b86eb0d2a1a645b8811f063e38fc6af8bdb187e1a8417592cf062a0d5c8f14e3f9d5a15ac7ce4ddd86ae47a25b8c28f01d6205c4b6c4cf02a125ae14780eb102e054437586f52d45205e6b48817095a48447be48179ad23ab440b828f1ad225ac0a28f5892d7)))) (q (q (ReplayFast.packedGroup 6 0x6967d38361015e04b498781d9200600ac02d8745250a06940bd8f049ec7489c9664f19869a0cb44c34de58146399411343618146089c00c809f06c23792782d2cd0336489a6f2d0171bca3e9a6c2d0030482405a447c88f2002064c922488f8272404a0d2d017034a2dfc80c41a59f4e02bc80680a3034a402412188890f6e485c96896a1200506967d381a51ffe06746c280a3111e0904709488fa02a11ac6c99003111e3bdeb448075200d3b8632690089bcb4c3c12081d9200506960d3810b02b606946f18de112ae4c3a6c2c0a3054a401c0f0822682cb0294914829705760ac480390052012075c6c2821f01621e6c3f38de50c0e05948084e918532031c80448d1ad12401a3b9d00b233e006480b92110ee63f140a688d12d123a4411585b71ca138ae15e825c99731084b58918891a3401480b80bd11a2406465c90091c560dac03780672006104402082351dc132e67159017047202f40378cb90822107c8018ee19f8a5a12468d005202e02f432688d11c5601bc65c841f1f8a551c7284ea1878e103a700c411082e103c1de900e91a302f49a382b9201a029412e82a703223ff47ff830911221dd491e88d103a23a8410e4d858b8a09a6134901891a338048014225865a059a005c18b00a20c2400592a70e6e4b7c00782248017002c00688d09adb40642358469202a4044809840b299646fc9e385530ab61e2c66b8633239e135e6948d8509ae35b2165c46905953b4e14c826505a53076092812d02463ff2168c29904ca0b4460e93629d97106405887452d5204e475cc0c5200107fe15480c1084207fc75c8ec58b8a405a0ffc7930f2e4ac43c691b1022e4b34184800301a6489c806830d033648a480180a5200e0ac40ff90089d7301a418690029d6f003c10f4eb18842030418690031d4308d480b4e8b817e0292741c181053a20e273bc07505464a9a737c143201539ae14d82a12012499c8034e65818200641b04e51a00e400c804828b04ca08fc5404e2b829a402a2e4c2650b910c16182806a9c27485c80147ab854a1eaa708c3b5201e107cb894e0d80ea4f9a703d0071c0b47447ff4e018ee6402a6ffc239202d37ae2289530866f02cc0c183369bcf03047074db19b62401c957879b0fce18ec30390110a2646fa6d8c1a3245202f4800817f1bcd0cde2e2823904b201d4039800d200e3ffc6d88343056e38aa12cc29b00a60ee49c5920b039e075c8018263200e0cdc8e58259067e350a3aac5c51bd61d520b2c5c5047248a480381d7255e36c493882650e8a400ca658451201e3acc0b28fa69bef3ff46f7c4cf202937ae000800d1ced379e2678ffc9b3b3ff492291729af7405c11a90031c82402a0ffc1d304ca07fc9b18f632ca5259e4489393246d256e9b291c32ac11396272895b2b1213a427189669ab323fc48184d9121533b611f8b4a9963187430d8b6c994f13842738d5898eb329c26d8cb098cb0e2c8514c1b983632ec1ac8c64983331846728359196d305e60b8c1906c631da60bc35d06b6301a604cc1b06ba0d6c6044957899213340f24951927e25444ab493f927e251a609d0b11f7e04c48334c0592be33b2600c95f18260d6c602835d1801304e60984d9182e0d8c63a4d63826204dc09c904096ff1764b40434b86a20d2a496c92d16fd33ae08f81548b3b1c74b11420181662d2a08dc20102361a6417097250b3a0b8434a831f1c4e0934a164883ae563d4a2cec03d020d101601e836087273b3c1268e1e840308041708695063d0a163b792b11115080614282e104020e4c0e3847908090e4e10082e305b6097434c811b072610a402a8154880b1a5c34c84731eb20ff49508f4c84030e4c08d869905c20804082972f04f709347a94201850a10140928e93015e0a141c9827b1e1e074c01582e304c6016c3a3878d0402220c2ce845d1e99220e7618f4d0b3b16847ac454d82fe045a202c2411eb10e4e34a869905c20e4c0928327020633aa1c9d6eb0d2a0b84131831f110637fa142c2850b3a09dc75b86970d3218941c996f5009a11bc2024393850a0e4c16d96eb0a9a358c3268e1308d63aec7064d63add6153404b82e102360e4c2ce8d63050a09dc75b8263256a111c21f864d1c4a35ec7c7846b1f0d35ee234844b1efd1536142859d04ee3adc1c986f50ce20b6c2a68d7b1c0e11146d28191032e14626bdc64d1c2609dc6fb82db0c0e369470986f50cd61bac3388191032a065c6f385190e2a3804706870509fe35ea2a6c2e1023616746b182630152153495a4d638d2a1a640928327247633aeb9781371ea51536142859d04ee013c16d82e10a9a37dc702864d00ea00b470982a519d6049402e8745107205ec6d24ceb8d2a0c9c6ff454d888e0a142ce82771d6e0e4c34a82e305c2098c21f854d08963c543268f7f19d604941938f4c99d7181c152802700e2013c02e874525da1fcc3ff88391c4a093c84d8f790026151ca28454d804e01c40278f190c9a3e2c7c782a519d6049402e8745107205ec0e484790a9933ae34a83271e9d16761428def2dd60b842ce812504c6220a2cec6952949153634b96e90953287c183c5ed13150a16142827b1d720e4c37a86730dee19c416d864d1db63694b908ebb24ea06441a58ecb0a2e3b4c76283071cc90e4e16d82e1072602bc0548e83267e37aa21ac04b020d) (q (ReplayFast.packedGroup 6 0x75c39b8891085e39c210ac84f011a3ff40c58051042a4a6c417801d084e406411285bd237e4044303863a844b00741154215803a109c80c84690bb5038e0468ffd031601d4028884f003e1df493d92d1251e08540719005044a0aa48c89189201e3e9c759901685530af46b64225811a3ff40648005014a03146f3900110e63e9a071c78109f61ea43be92df03ae0c24445821d05922002046c84f0192007c06f8fff00e6023418180e320320acc15f82b9057a40248069007200a3c641968053099e405494a90112712119c93240e3811a038c80482ad055e401c80282250f260aa42de92af1af606847d342a9811a038c80482af200a037c7ff82b1201a0ab4803832d01c20d3431691c91db2405480b87050b8a32ea112c0df1ffe02340719009056240341569007065a0abc80281d70606213c064801f256249bc12881670c0e0892071c0e301c200746f18de1055240142ea822a8d9b090c80b42a99bfe3c64181808d01be3ffc039884f099e405423582a91f4e3b143b9900100a63c64993873d1c1a401c15b888920190aa618182a90a9f405c185c41920250aa615490168607037c7ff81891bdd023600280a51d72153c80c8e5101be3ffc0be830b011a40441818005014a029c447900500a601cc42780c9003e007410a927b1c1a38c4803430b8a9e40644478ec52009023604687010a9e40642348005014a029c447900500a6037c7ff807301c2213c8e4901503120c2a046c54f203211a400280a5014e0234806888f200a014c06f8fff00e6038442780c923920e1c80a8329031249949c4454f8a9e023480680e301c2378c6f08e7d2c05153e00280a5014e0234806888f200a014c06f8fff00e6038c427801f0e021c4480a81891d624044233830b89fe085441685508607223c802825b8226405a046ce4101c603846f18de11cfa0232112c4ef088a4042089c005047208ec8048e8b1f4d0236366927b01be3ffc0c3835701c2032400f801d011a404412d8445200e13bc112408d803e3904735854f01be3ffc039884f030e223c802805301c2038c75793270f521b349d5927b06ae032400e8de31bbe378412d8649200e1c0438681d7065a3afc4458689011a059c18583030b0618640894e6b81be3ffc00f80e101c61b3493d83570192007480a8eb120224e241968e6a9d63111421f85330a313abe267901508ce4a5480846cd909e223c802854f000a02943dc80c51b4a030480090090d9a3e9a2a7c0050a9d3906002854f1c8139ae12d90069c83406406f8fff030e0d5c447900500a601cc070884f0192007c00e825b200e075c1968e4104a2181c8088e51042a49ec0b384ef0889394607080df08d6472480a4e4180e6213c06487a7256249ec9be816708d213bc2edd1bf2021096e13090a904b517562ea85db0d11379e06080a4909f213c14b888f803a089a427d0050fbf001473545c7800a0acc74545b7856602922a6c0af0272017208bc11701825ac208bc40f022e15348024223800a0a5c14f82228a9b405c00280c124220c34b348ed50b6e3f1472842239d1640220ffc3091d5e088a0f0c2350472400c3c19008822f1dcc80084cf1ffa05fc20785bd000a03040f090191bce403418480a5022e0ae43ba9007247a4dea0f0c77320023ff40bf8eb103fd06960979012834308ec80b4005834a401404f80051f4e405c0d082352006171c18641a1800a3e9c3b9900120261f7c3bb81a11ffa04bc0d290050a9a3c147bf41a1834240240028fa72016213c0d29005013e067c7208145201a400c03382a703a2006c0f0821e909f404c3cd87df8b8e00147d3809f242201ac3ef801b03c11f7e0028fa7034240242e38783109e405c8078fc5082617ca2e3c00508423e9a0d0c0051f4e10840d041e18b7a46220d0c1a5200a405c11c80051f4e027c908830d201e3f14aa38ad90826404a0bdd1b110e5001680b81a5200a08ec0bd80af2002064c0c881951ffa3ffc8068309111e07842e387752362001491e874b0fbe16f4111417b911e05ec80880771ec6404c0d290050476068480a841900c61d14968928525123c14806417b834a401411d8f6302f63e3c208841d201e00b415490191f160a6c7704f8b911e0694802805302f649fc0398fff0332066c7c542a984760aa43aa4f8f878a0694802823b0342028c6f18de122ba46ac2de8deb201e00b420b805f0e8a49c49579007237e4a5424a816d1f0f079c1304f63834a401411d8097034240542339011078a3d8c2088417201e1144b1e96189ec7025c7b18745111e018a0d0c1a5200a05ec0d081a3032e3ff47c3900c9f1736748064f7f86124032718c261088a0ca47184f63a50a025c0d2900502f63dfc8068f63202a06840cb8ffd1f0f50dc8004f7f832a067c0cd90011ffa489c4394f63812e026c0d2900502f614f42339011078a36740cc92949e3302cc05890010ee63e9a782c17b033e066c7b18ffc9c030a7c16b4de581625a823efce0100c10d868c8900e83c3064c0c88ffd0fbe3ffa0d2c1a51bca3e9a0d2c88f03c206940c99001015e013c0d09015033e40341b0817b0146016c3a692d10e7a089cb4481d9200e400c3008e77201211ac326901883c3028c0158e12834b37947fe81a503c1078e20c901683c3028c1139001032a40340c88fff06c2078c0f08f19200d) (ReplayFast.packedGroup 6 0x2340ff80130e8a1ecc0318889201640043a89244802701d478c80691f4e013c00292ed0fe61ffc41c8e830c7a063c0c390010e020d9480a8fff0af6158c128942109de004ca28901083ff0a5c15e9019057640340348fa71e3211ac80a841d202e403c759874d0e7a222416b900103c30e2471241cf8c0e404423794ca8227068415a9007057a40640498f1900d23e9c80b82430226400c5a58ed30c0e1edc80892d11bd63acc80741138126068415e9019202e01a47d382430576403415a9007052e3c6404681d9022657dc80784171d661d340e7873d1c02222416983892002092c55a8e25042d073e0348fa7048637ac807841715b9044e0ec809300d23e9c0d08297011a40440898eb3201e01341de8022834300140524093a012024c80b4115983a4002049c1a1012600142e285b72031024e0348fa7012608ec12090051b26400a049c0691f4e00140e79005274e02948038093255e49c43a2811500d20c2c7d341cf800a3b520d0c1a1200904560318125022a4912034c0c100d240642e39009202e1dcc8008005014a0a5c15e82b9057e4014803900d0472075c0d285bd043e4b7c3db888880d301a42de81a5818232e208bc29f254d01a680b808d00d2045c8048239047e4014801803f03b2008c1de83c92d25045e0349017000a02fc76a900508420782034c00500d2401408b9009017e3b5208bc069200a39940d29015018210840378125022d069611187732002069493e900c834b11ac38288890c7e1ffc3d9406984461dcc80081a5202a060c0e7900d03fe402478c8069111107fe0d29015039e4034382846b0446001405f93a7200e4abc3cd87e70c7d073e23590170ee64004002833720120ac474541a584461dcc80081a5013206040be900d1b623ffa0d2c223042a402478c806903fe3ff48098421034901a6029808d0f6e1ecc96f8ecd043e01a480881cf20060f1401f8022842b088c00280bf274e3a2c80382b1201a0854184900b1ffa051408a4215a55e1e5c9d58793275202fc0468005044a0964278821506d9096695787932562075c3b9900106b6094431986071c1a40440d594cb08de045a112c08d000a10dc1b382159ffe0ca40bc84ef0a2640442348e11087107fe3b99001011a2224806900b028a4bca0d0c0051e05059e11b8f19011a00149688063024a048c92241199ffa062c6ce40939f4e02bc80080931cde045604680050245024e7fe92451e32402415790050562403411d82b32032171404981fe82270014b3490070e9a1cf43a287ff009e029476a82bd0576402480c900d1e32090c2348ecd1c020d7c84d410d83064a42073c56b071606da071c005193e40248008fa701ce40140718de31bc217644ab822881cf038c0028871201a1c441c3832901ce489c7ff8ef3013250cc277941b10e5039e00280a51bc637841a084c91cfa48e2071c2bd057e4014438900c811b044c7d381150b7a039c0468ffd109e038c8028309201a402c08c809302fe061408690011ffe0e648e89275200e40240eb8237043e49c43a281a08233038c802808d1ffa039c184900d109e04542de811902263e9c0b38005042a36948044215909e3c6408c81150b7a044c7d382371c1a401c0468ffd01ce0c248068259042a01cc1c48e04842b3c6412c82d7001a4f843db416785620adc80490071e3208dc70640e382263e9c08c80e7011a3ff4028801d26665a2411390172012401c15d8f19048640340c580e325360d6439e9694822704542058113011a007c08b91ab0932135208cc167023240320b3c11501ce02347fe8309200a17646b6411982323e9c08a80050182029415f8d6c822702340898ffc8233023408c924502cd046600e80050232028480b82430476402476a90048233089c08c416782ce025c0d0c54f00c5059e04c808d1ffa032453e4115811a3ff4064801f081e10847d39245022a026404b92cd248e059a08ac01f081e10847d3841d201e00b40469245202e10447fe80c9000a068480a818d259a04548d880a701621d2c052900900c20abc11d90048343039c0468ffd000a06848048dfd018e403476a83092009068600f840f08423e9c80b808d1ffa001478c8243022a05fc0c59001201a03147078165203104660d09004822b007c2078411011a3ff442780c9022a4b3491091b10002597a08ac08d2489039e00b811901ce52a47d340e781ce402478c808d2026491408a91b10e96405c20c96a8834b1dcc08b812f200104660468411023246c43a584211f4e039c80492451e325aa480b4167883a491480b9357201d04660468ffd023205fc80087731f4e04560468ffd0192491408a4119811a3ff4064811882271dcc0d2900081cf02347fe80c9003e039c15982af05620ab480c9005201a401c08990170b8a4dec91e84210eea3e9c922810e8227103c2de937924964dea073c0051b49038e071900901ce4014157888e81cf02347fe830903ae038c804818b00ea014442780c9000a224c3d287e1254e09441b6863320320acc2e380a51f4e030c8009017025a044c92440e381c63ffc07380e51bc637840b390050baa08920b3c08d1ffa062c42780c903ae0c2444987a50fc24d8c1b382c90fc61e5c8d8937881c702347fe818b0192038c0b384ef0bb603240468ffd0316038c0b3884f00ea13bc10a90050612))) (q (ReplayFast.packedGroup 6 0x223e34988270dc2210c3e3888e912318740fe883f0f7e223e33285a6909f0d6ca2b8f4728fa22042b4884e90e70bb436786fd098203ac9a2856d23e121c61ad869d107247dca3e88a10ada213e3f895fc900347a444c88a10f7e1f543f88801264520e629e85691e66056c17c482f8d4a0d7417586930d9e20ec370870b23e21f2c3f587db0a823dcc400d5fd25fe587a3ffce0318dd1f9e97a8f468fc314a4a7d47df8416083c31293868f77218418f456f8a5615ba3d9c1351b4d1e6e0778a068f2f1f4c18080ef13e51e4e9e6859d1e4d1e061f696ba8efb1c841d683ab24d61c520cec17102ee067428b4773814239e23aac01d004234fc45184028e6f346435f47318e5a4d7a386cca50e2d1b363668c8f06ba31b2366c35906c633222e5c0b307160cb42e546798482168403093b307bd1976233856b0a91112622488e28c7f1054b3292d30a9918f623392408c77075c71e888a8c0306540e480a106f9176e405865d0b49176630692e10661171e1879603068916de1a986252d9515c6b6d92b68a9f010ca26454b81b206440b94511816e1406021808a89f71accada44f18a8215c221cc4d91e2110de1a18510879300fc036439783461eba1b3c6230e5245da1b2c72923450d8630a92d486bf1a4c8c24337866e444487582331ff50cdeb8d8fdf04824322185c3f7281d0b4632e917c856b1a8462582d1056a2aea181c6f10dfa5bfa15ac2b505a31a743508c50856b1a7c3208a4a8553007ca0e4269947203bc4e3425b857a029212cc9752de508968488225208604dc7da4225826204ac7d7422385c20eaa10ad3a1182507fe246952e83c718a42dc41cf8cee19e47ae41a1a35a55620c5d3612bfa02cc9c58e0d1bad05ee059920a82cf5af4436824f0a02058a0b2c24b2d79045e7b0947c822b5354ac541138dde1bb4989846481cf01149c140e3857e49ca049c125020646f2046c0d902e501a60598116802724fc4a8835d06c62522006c4570122002e00d843e800b076494c820b2b3254b2001c4e520b1000600190050002002c74888d080071f7c000c00b001a0314000806900160234808900100263ff47d38005200a000c3a2928524e211ec8ae85bd1d6e21ca046c0131ffa01a423484670119000e8008005200a004c7fe80691f4e04b4073800b2012029c02d80930006403c8c885bd02f658fa002c00b0142384c0098ffd00d23e9c09680e72012002c05380a1000a5a843a2874d25da1cf407190070c02044c80640e38e9a1cf407390090016029c169826323b9023680c80e3202900360348fa701ce1b348044001801a0004802808d00d23e9c90c8d84811b00340098ffd00d23e9c0468125025a402c64c9000811b073c046411383a60b42046c00d00024014046800b014e01a47d3804f022649fa046c08d00ea01cc08a400180263ff400580691f4e00040968eb8822b3ffc94190068003045400580a702ca40240b383890e62045400580a700d23e9c02d81cf0002062a0b3c00d00263ff400581670342062a0e7c00b00263ff40d0c17f1d71062e0b2900900263ff403493eb1f4d059608a800d20160e5c0b2816780ea01cc703416580263ff400580c3200205fc05380691f4e013c9f441158016028412d400d801a4024073c0c7001500360348fa70d9a002c05380691f4e013c0098ffd201a062c00692a725be4a3c073900506120464007937881cf01a47d380e7022700ac80181d90016028411340e780263ff4806818b00d23e9c027800b014e0034046800501ce49fa049c0691f4e00b4089400da01a004c7fe800b014201d4000800d200e024c80181db022a044c3a292710232485c80241198612087208ac00b014201a47d38237044e4012089c00b014e01a47d3808d000a016c073c0c50229024e0098ffd201a01a47d3823d1dee401418488ca8027002c063800b00d23e9c804901300263b2c80b4013a02601a47d381e300d23e9c8048013200a059c3c381cd099e405480990090026401414d80691f4e002c053804f018a400409c81830ad604340db901107120e2c80695d90e02152c27791be8027002c0508de31bc2132c26987568017039c0498013200a0a6c0348fa7046e3c6402780050016405c05282b9200e01d408992a71c1a4b442de8eb306c1044e0058005014a0afc089400ba02e002c80880772032039c0498013200a0a6c0348fa7046e3c6402780050b8a0594806811311ce3b343dd835d0f663802089d00d0316063c6fb400ba032039c0498013200a0a6c0348fa7046e3c64089900d00164574208901702321d54267818f2029002e2de801301264064089900d01ce401414d80691f4e08dc78c800b1ffa133c8099015031e405c20c87548227039c0348fa70126004c8028237000a059480b40e78126004c802829b00d23e9c11b8f19000a039c08c9245201a48a48038113034240648c8900f005a016c3a2901724e2171495741a19ada044e08990150126004c802829b1e3201a47d3823701ce0464707900c8227024c009900505363c640348fa7046e039c08c900d000a11ac13440e7811a0014091809900d23e9c0498013200a3c6409284cf202640542359019202e10646fa8167201a1e1c805814301ce4002009c1a1012601a47d381130d9a0a5c15e9019056a401c15d900d039e104478c80691f4e) (q (ReplayFast.packedGroup 6 0x27b27ffc9d513d630744eb4ffb86b25a727c4c9bd109e26fa766c6f10df63b325ebc6fd0de22f5a7b9c6912a1220ea7b0cf3306b6539a720cfc923be05c2567c2ed03f23902383cacd15a61c1c5674f33940e14a450544d79b02185426b4ef9835a2832766cf2f0ca53356669862f19a9307677c8cae97af156c7ff943087670d641d9488d983a3d1a437c6a506c61bf4a3e86bf0a7a21dc79987d52c9d2196259832193e603bc47b411786423dcc1a883531d9a045c4f689f10dfa3cd4446920108de26f417589f310de0bf443289fc90df1f1c7da88811982335c8b4486585d6280445689f713fe22ac1ae9465258e565ca3e94ab031a500c3198635035e4a3208bcecd06a20d4c37e8f3506fe0c847b9811710ca0d8c502888d240211bc18f8cc52279219637e8f351429045e7668f6106a20d4c37e8f3506fe0c847b984ef0df60d6408b88650a7a154c4008a3708de480466b965a90030d641788801289d2196799815b1d4e21bc8d29528822f3b341ac8f611ee63e2408b8bcf0aa63fea08bcf730dfa0d4479a8bd724023b341908495111a11bc4328bef17c2045a5ebcbf108e62f5a7c4c6fd06a23cd44e98ecd1ee6270c2b292010642125437e846f10ca2f8428c853d289e226c43c916913a13b361a889d506a21bf479a89eb06a6275c1a88f7306423e244ed835b0aca1bf476690070a7a480423789e912de51f27c4c9db0dfa2784446cecd0aa611b44464f619ec2278c30a89e69ec340247c48f6104c6401430a900b0a7a513c44c889b11421efc3e687f12006272a805c6fd06a23ccc43289f8a00b12541a886fd04c6273c7da89fd10ca401428c500986a6283430a8a1090cb0d440ad86fd1d9a0d8c43687db1142219429e900788de22327c4c6fd06a23cd47c4861514c53e2637e835114da3cd624a855b1e6a50c27b0c6f10dee1bf41a88f73092a3d847c48a369ec30d4c7b98a051ee6276c7b989c304c63ed47b090058a7a513c44d88a10f9a1fc48014fb586ba1a9437886fb0f7a1efc8b787eb0e124ca41c74f898ab63ed47c4500385d653dc1ae9601273a0e448eb82fd280602cc118900185363a02190c3210dfa0d44a5e84952dba3daa7ffc6b30e2e066c38643219ffe3e3407586f110c20c847b98351146a27c47b989c3145e4c8c3e388811ee61854a68840b1a993ffe19083510dfa54dc24a85711dee5a5c26243218dfa461c1f483212c5e3eba190c6f10dfa0d44b81918707ea0fec4308f7306a63e3478c8de3038e035c19088fd00da08527d7ced91ed53dce7b98faf088e1becb1d86fd092a0d447c6843f0ae13ff603691bc911b12547998ea711193ebe9008faf1ee6185c2238fff1ff63ff42a984d69fff3fec8e78ffd8dfa0d447fe8ea7256e59fc6f593b49ffb3fec37e85530aba3cbc37d86f10ca611ec0528643057a0d4c0e483511ffe59fca1281a51ff93ffe37884950dfa0d441a993b5084637ac2b88ffd8f76054c1128d1b12453fee24a83510dfa3ccc7efcea71fa346948c993b49f8b47d49df478f85321e3a7dad3730a2d3ebe7c78fa31ee6185c7da8faf2a8d3ed67b986171f4e3ebe0f594c313cd3e9eac591909f47185c5354f8f8c2e273a7c5c35b28f93e2624a855b28621acc38b94b703363f227bfcba717664efc5f84c19a77e298a60bcc1718313dce30d861714bd3d8e37888609ec3125437e8f5da996145a79ac6b31e573a9c26a4f19a73e154ca564f05ad3a0cc4640924b255d3bde0ce851c8fa328743e88a2c9dc30d8c4324ed981f603f40114de782fa379a628c53518a132962988ca49977186c65d45cd8d46173231fc02d0c7d046615381189dab14a4a694ed38d3252fa766c43b28e93b2e30c96269d8b17b4b714ebfa17e431a75cc0752d9d392e0cb8e4a9d6f56e43d74161830e0582758c237251516de39585b69d5f02a4b4f460985c21822748c0272d6d3a2e095966e9c2318947084e838a623cd273cc48d2d81038e06280e29ce31b648df807a89fb1b5427e4e6f86f25262408c691102139ae31296069ccb076cb164c63a40e318a728c62526b9390630a93a496fb1a4c5be4e3d8a524c5a718c61b235d384e30c95a28597014c1654e1186a65822706c34f23cd381e2f594ba9c0b082c10781db2d89380605b8ec29bff107423f4df790064fec0404def809247fa6f3c0ab0365378e07f81030096461a6f0c2672d49377e0cd92289baf144c2224db1857608b26cec3bd24f1361629583d909b23e22224c68d09b21122412c5df1a491126241885f2852209422485029af7156c29894cb1e6935b63538fd08fbf189417087df2c11346607e83f10985332612a91b88eb714dc3ad4cbb8a5a4e3a65cc68d28d532968c38deb1e6932663158f2a98df1a5c9d84c51a602123449f919886cb1a641b24c1da67657f2609c3f52a59088e1a9872b04452d2e9088150912b01c402780a927890c1606083048b9b162431785cc8303060c0c08894956b1a3c3488cfe94fb038417b4a4b852a0a2c1a896b492eb01d497749579bd63a224a4cec7285d24feabe858091cf4274836812d1fad238e35088d18d1a4cb23bec3730efa55aa465c1f9111d224e36a82f110d512de4068693096e21aa2b4c6930d9e20ec44284a10fd615ac1c84567a7c6159c2b493748e871a7417687d30fce1f043de856b0e85) (ReplayFast.packedGroup 6 0xd4c0f280248943128409f814b1f6d128682281451f6507969e9831e82bb475421a4025824a12840928263023a42c40be8e9b004a00bc0839058827b04b4092835106a61bf437b86e90de2098c246930118a24f7c07d970902ba22bc09e84d118e23b646f781e5198d05769ef86f118a215ec9809425263215940ae814b211e4f7c2b293010de2314498c857b02ba052cb8490310de24c040a58c510af604942b284a1a0f2320494787871bce42c20c8c36313ad0576b8486f70dd205740c841ab81524b8a0aec48d099a0ef4092837f1db207940f3815d203640cc816863b205505760ae81ab1f6e41a40138e9a8357320494787871bce42d4851863b213d0646b849425091a4194841901f02fe02ac26683bd06fe03ec09286f70dd23b646f78fb882bb061c0c2907a825b0d441a986fd0de204b40ae884f13a505764de89bf02ba4f4c4e8415d8dfa1bc4250412d8dfa1bc41a98351022e2194380837f06a2045c0c8855902ea14f437886fd06a621943cb856504c61e6c0ae848d233239e498082c101d603fc06b812d26461ef43e387bf22de4b0c44087eb1e8e06ac9e98a1283570d6ca278caf2bfa3fc444b907a825b27b409690b5210621bc834412d9c6e3fc4096907a82bb15640ba810302ba133c438415d8d2615b40ae81aa8f3715ec0c8c6f10dd21bdc37e835306a2045c43287970df60644b598581034e50640c9819510da040c43888730adb2824503879b0ad921ce44681aba7a606aa438c9ed0642411482d904710df0d744b3486590de21944278a0090df213c528486585da21bc2ab8865148a4c0407582fd0f8e22044308a6f22d227aa437d6b30b02070c0c981952c462194522886d891a464c8cc4865a91215b23cbc8f70f2e2434427c6b30aae20e638987e18e2e038c95d4797a7a623e448584a1911a3e2c199c1a72c6509a605983328357293c2b38a430ada27fa0aec69d0d7e21dc3df879702ba490c43289f282bb1a7435f88810fe221dc3ea87bf05da0d6c9918c1d111a3e2c9b083312b2e03bc134815d03561514279829f03a622cc27e84a10bfe25d22b6d397222d0cce199833102ba074c70441918dfa1bdc37486f10df65acc2c08191283115a617589d48acf5bc4485411786a2045c9cf8ea70aa63a2424a84d50d6a11e48ae415b9e324c0208bc35306a23d8c08b84950dfa056c35a85690ada1f84367883910da21bc42789d513f60d74ae08e5d0ace27c42f28e0313dd213e439884e90df3e2427184bf079e27344e090a12e06272a436c8390fc20d4c1a881171ec615a42b689bf13da275c36784950dfa21bcae084e3200920e63f0835306a215a44368839141521b63f0835306a2045c7b1815b0ada1ad45f68ba7172a4b0454b4839abca27847c68fb5294d1f861a9835117ae296c1a9835117ae285437e835306a213bc24a81171ec62f5c0ad869b0ad215b43f083b314011f864e98a15140227ac36a82ed2b82545c7018a2709c64c34436947925fe4b1a2b6cbd714de296437e89d1142613bc79589ff107227a22b4c15b0d6a1a6c7b1835306a2045c3f08bd70ada1bf444288710ad23d844af4871a776284c4ff882f13d115a636785690a52136477e456993e6281c438856892bf1b3c4af8c011df922164e88fff09b227123f0c35113ee056c1a883531ec6045c5eb869b0d6a15b452c8a5513c24b044c9456d94b629bc65489d30fc229120adcf6306a60d445eb8117092a1bf40ad85190a7a22142b68a6f28e62f5c37d89d314b6280450a8a450daa14a426c87e110764bdca2a946f0cb222640f58a690b563f7460c456d86a60d4408b8f630dfa22147b98bd71ed603ac50a835114b6274c50089eb0daa4c8c1d982ed0d4247c43df93110ada48927b9cbd714dd22160ad8f6306a622147b98a129e573cac4ff4f738dfa12541a88f630a3214f44ff84ef1e57274440089e8910b1bf424a815b0a3214f408b868d06a61b3c4428f2b1e6620ec44c93c10c5a15747664f2b910a0d4c1a889ed2a3a3cac44283531ee6138c4df82ed1efe4016a8d8e0314053dfe367811723e13dce44283532aca26fa795c88506a6282a442c68d0d9e1bf424a815b0a3214f495b835306a22f5c08b8f2b110a3dfc44c883b1ee65454a5e8bda910b3cac36786fd092a056c28c853d06a2045c4de93bf06b622644428f732a2a271470189c109c6213a795c6fd06a23cac802852b0a5221c44f989f11c0627bc271952113a9401679586fd092a056c28c853d200a4efc1768f8b11321efc17e80eb09563e3451d500586a227da795c68d0d9e1bf424a815b0a32157429e81172019056e1a8811702b63cac29e855d284a401434690070d9e4024806c83b11324f04805c62d1d9940261a983510dfa40244e489f714164efc9aa8caea01340247c68f32a01314a48048f8d138940264388f8d29cd401e1a88f2b284a0d4c5eb900714b614a47c68a44a00f0d441a98bd714020d441a98bd7142a0d4c1a88bd7200e274a60cc5a11831401e36a811706a60d445eb90050d1a221c961815b0766594a802c3511ec60d4c5eb8a6f06a23caca12853d02b63d8c1a981171f1a1b3ca3993bb1076221c44c92c313fe284c1ad95fb2c3d3ffe4e88f8913a53cae24a83511e5520e641c882e90db3ffc35086bf10ee1f544368a012cb22852436c86d2a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a437886fd06a200949e9835305160abc1dd837f022e3254921947307060c840818a01030e14f42c081a70292051c7918391168e3fac3f48419237e45bc89d83b32941061e1a886f10dfa0d4c1458a010de21bf41a88025027a4f4c1a9828b04d20abc1dd832102060c0c131900b030d0eee6608bad291a4c0c0d387bd0b0245bcaea43b388f217ec645432186a204f437886fd06a60a2c134832107070d745004321a7a60d4415786f10dfa0d4c145837f063e415a0c3d4a11132226c45087bf0f9a1fc48018479030d0abe1a8813d0de21bf41a9802505164f4c134826301d64c04500835d0d4a27fc15787091132226c45087bf0f9a1fc41c881a70b0211e429e9003030d0abe37886fb0c5a0abc29e950127390abe1a886fd0de218b423c8ecd030e3f0c1904269827a0d441a98117004a4f4c4ea86f10dfa0a2c64a89eb055e14f44dd82691f8a27a2134c9bb0aca03ac98082ed28e60d6c4ef88a9114e27a44ee869d277e1384255848301da03c444c889b114221743df87d5103e1fc417d85032bfa4d841dd8268855f1bc437e8581034e0abc075930113d2277426e847913b10abe9a289ba85171acc2ab8717257606543864289825e3eaa143c39126764cc2142d1a52e1d0a0652284dd144d05160a285b283cb040c73c80fe8313030423c830c830f2e9426e8ba282c3007c00d8106827b0d4c1a8813d0312061c9e9930101d64c640b08a1305fa1f1c44093311429061e17582ed17f505860c4835106a607940b082eb17f505861a98351022e04f49e9826303ca467498c930101d606240c38c9505fa47c43de916f02c231dc2f5861b0ffe31b20f2c35306a2045c09e9319260203ac9e98189030e0bb40f2416182c21bc437486fd06a604f49e993df26324c0424686fb2e0658bc2da83e91db20a0c3cc83c9064e3b4c49f822b0a7a346c38341e5822e0d4464a83530dfa284c8f881e5141a5c0c50185f1131107962f5861b1406380c5024187942627b40c38a090a4e281470181ff140617ac50641879426527c50a416182c2061c09e4161827a19dc9808e79091a05820c4c353137d061e8c893de82c3164c06b84d50ab2174c766414d8dee1ba4ac5858d07d2579c6f7413d86a6281c9e9813c828b3cec10385ba827b0d4c012847914261374501412d83223962012c12d06a2045c1818175004a423c1a986f10f7502b68fc8caa804b04b437e86f1004a1604056813d028644ac378812d0dfa00942c0813d02860504b59812504ba0a0c1438263055e331a09ec0ad025a1bc437e80251f865acc0928565022e46fc09e82db014904f68999131027a41ca056c12d0de21bf40128fc306a20d4c65580ac827b06240f240ad825a1bf437880250b0204942b2811706a6098c056923f05020a2409e8187028a0584142814d224207948384285a1ce41ac0f2c4ff08ce396c640414d824a074c44587a525a24a3c6f28c811f6e053483c4161a23a439483e81d3050a32020a2c1430282452414e81871fda013c058914b00e613fc233809c827b454c8a89119031213fc2338549105620b49478eb919023fc48d3907a815b04b437886fd004a16040928565022e02b48a98189027a41ec64091bf0eee454441884ff08ce152209ec143227902b672a812d0de21bf40128fc30b025acc08b835106a604f40568145229613fc0c889f4828b02b408b91bf229102b6056829d030e0b0c09686f10dfa00947e185812d6604942b28117028605340a2816103ca46fcb05907d1fea4ffc8834161a0fe3fdc9f2910a828b02b414e8187058659a414581d9084e46fc0a281e502c244820f2c07309fe119c04e9257009e3eda0a2d07d1bb6495a09ec29d024a40ec818814902860534000901b1f52320405891b124ae1d2c23586c3207e096c8154025804a0514818812d027a15ec0a2846d02ae056408e8428828b00942bd8073027a04b40928117028a013c0f28383204a413491f828105120a1c21497092172428c84c90a7019242dc0e9802b0e6637921c1c565025a15642ab857b004a05140f2812506a20d4c131817d015e0ecc250901b19021dbc94791b125621e1c3a581b709a240bc13c8283205a409c0e99353111640ac81982af070513461a8835307160dfc81944a18af604b40a280550aae00940f283b302a211cc2a743b386a20d4c09f837f0002416c1408289050e414c8279055047a172a0f2c05501d625b20c8c3b3032228520a2c0250af604b40928565028a13448d88c8103c905162b2812d0af6009425080cd0aae04941a883530f0e1e14947926f190215b40a2837f1f523fc41408e191fc115b67db846d203513462b2812d0af60094250812509a207962b6817d036602cc0f2814520360a1c839456d9f82051483444d18f4e03ac012857b0aae156409681250aca042c0c2815109a211b41a8835304c640940d980b3205e09e4816888b26ce40ca268c185024a15942689025036602cc8178279050640b40e9902689a303ac085815108db02d4236920e8943049408b84a119024a3c8d8878709a215b40a58fa905020a247f081d31f9d15b600082810512414c0e9904e89a31344250818501a6014403981250ada052c82680b3036515b67d4923f05125c247fa8fcf2ce63fca268c1e502960004143905483cb3ea41438fe6804b15ec09e812d0aca) (ReplayFast.packedGroup 6 0x45c4ef84d9027a0bb407b81670fa6523c3e285ed0bce204ca0683cf13ca1bec9a089e282cf03bc26c852902c6059c0ea823f071e23843f741d589b214a48ed86c082cf1acc07b80eb0d6e00941a883530de214f438b88f5063e1c34300811f02a5058e07580250dfa058c7b581670317296c26c8a4482cf03ac37e8f6b027a045c1ad816709b21d0c4c7818b0a8228e20c5c35b277e4f8c45087f1047e4d820b1c13d05da1b543468025022e098c0b1818b1176296c1ad869d111a3e2c7a395970a8a1f9c60e817d10ee220427987d5107613f43f8833103aa17e49b08299016625d20c5c117004a04f40b180f7031627aa0b1c2ed116e22e45238a5106b622347c58f470a8630740d481af10ee220406681630faa1fc493d83312d9a4d820f1ca210bce262a0e9ceb7132d062e2a08f8a82cf009407b89e0827b0d444ea80f7804a0d4407b813d02ce13644fb4167827a03dc08b8351004a478c4fb89f5137a34c436984832986555c1e785a31e8607ac4fc858303c504f637e835101ee03ac7b589f2825f1624a6340f7804a0d4c07b80eb0dfa04bc7b58a0b09b2281a097c025022e0d4c07b95390daa1a840978a09137e120ca6195571e861afc0f5859b0b0621dc506880d232e078a097c6fd06a603dc0758f6b140d03de17886a104c60d64097813d22d251e4963887710ea220409380cb02fe500c3ea881f0f921fc43b78775251e4594b4e8313071e4ac43b3873d0f0e01d497f82a103ae02cca03824f036610bc291850309061724a6180f6827b04f41ac82f10daa1a8407586b70d1a009408b83530dfa1bec1318f6b2352059c3df87d510764594b4e818b1e460e4495687ed0fd204ac64087cd0ede0c4c95882a103ae093c2ff873b0946263c2f3823529ee2f842058bde83170bc4350835902ce1f54b4e91fb019a45943df86b7026a35640c583150e821f3444087ed0d7a0e3c059829903a60b4c3db87b50f721da493787891b4e599c0d98d31138a03d401a94f683a7179c11f94f713a63adc4e6418b834e03ac0858187863e054a0b3c35905e21a840b3412f86b20bc43508263025e059e3e587eb10ee4cbc189831507220e3ca0180b3200104be08b802501d61bf40b38f6b23520d6417886d50d421a3413187d510764594b4e80cd23f604bc1c892ad0fda04ac64087cd0ede0c4c958926f0542075c12785ff09fa058a097c117004a03ac37e81671ed646a434686d510761a842b58a3b094604ba0b3c35905e245a4a3c92c710ee220409381830196500c3ea87f1251e4594b4e838f0f0e01d414c92ff0166501c29f81b2827b0d64178813d111a3e2c7a392c72b2e060c43b888100a2500c23587d50fe24a3c8b295cf00ea01a209ec35905e2098c09e93bf1fd24e748f488991136228405994030faa21e43e687f10eea4594997873d05320b4a09ec117004a03ac37e8f6b235204f40b38a3b0a7a0d6441787430a8215ac0f58f23255a167c0858d55234a53ca0b3cbdb0a822f6209ec0eb0dfa3dac01284d90946272408b802523521b54350868d148e22f42a38545027a04bc41d413d86b20bc43e587eb10ee2264abf932f2b9e4cc4a50829b0b8a062a097c7d5112645942ff8a56804b045c1a883530dfa1bc41318565004a04f49e9828b192a09a40c382f106b204bc075930128e60be4350830306420ccc3df87d529ee4594b4e81d3019a47ec1c188012cf628e404d84ab094612b425b81670bfe20ea1c1c35906661f54b4e80cd0f7e53dc8b281d3006a1a8417883a5077657f47f487f109e613f41c186e087771bf437881a7026a160407a853d0eca47a41d9d28528050e961ac83330f7e53dc3ea916503a61a8437e86f10956120c25684b7107617fc1c181a70b0214f49ce93e3016633b21c1c5ff0d420d641d28f231fd211ac2df87aa86431bc437e828b01d64c0417c847905010c0e4e986a106b20ccc3ea91652d3a27144e384ab090620ec92f85ff139d0be607593010de21bf41458c9513a229bc2b3812528e60d6417886a5060657f417c83a51fd21fac3f88a4f09e613f437085f914d50c0e1ac82f10aca069c2c0853d273a47a4059817f1b6504be134813d030e0d6417886f10dfa0d4c1a8802505164f4c18189d105fa1ef43df916f0f924b0c3f591652d3a510c53786a5268a57a4a27960126c211ac152812f2bd50c0e134813d030e0d4437886fd06a60094145826301a60c8423c830286671bf437887eb11320e4419993be86431a841ac8f230d7a069c43a858122de14f49df89d28607098c012813d04d2061c069835906a20d4c37886fd05160dfc9e986f70dd20c0c19085ed0be20c7c5e18bc520ae58bca9686b50b1a012c63896de8643098c012813d04d2061c06983030d420d6417886f10dfa0d4c1a8828b064213a41c18a9f277e14f42c081a72bfa4ab43f587ed0faa1f34782831287070bc444c889b0faa1f341898f0506290c861318025027a09a40c380d3151d0c0e2f38ce0855f5c2452540d38d420d641788a4d05fa1ef43e387bf0f924b0c44087eb2afe5a749978391071e0a6c8fd80d3025e02cc74092cc830f09a41a886f10dfa0d4c14593d3027a1bec13182af0776061c5009301091a4f7c49f835d0a7a481c45087f111361f3444c87bf273a0b0c9f18559200611e43298ef31746190c5d54187827a)) (q (ReplayFast.packedGroup 6 0x204c3128eb71a010cbe55a832f26b214f4241861b0a4e1554224842d0fde140c4118eb710ae18949758b6088934d6429e85270aaa34a422495cb1a2d0cbe55a84830e3a155430886691a52349c2c3842d0c36149c7b7936f2ad20cbc2e191808cd3186c2aa87ef1049184624183d90c36149c2aa8817085a161c610934f0b9214f441e88430c5a1c4c40e88510d363c5c308832f0cd1205e2aa92dd1a49172621685c8902715545cd48018a4e1f8455a855519fe34842418d1f0c2e10b4ab491830a7a4d6468e869f0b12367ca4347e1991232346428c8307b214b430d8c8b085a50a43f0936e8fff1364a2a47ef8b0e10b424183d90a5a16aca82956928b21ae46cf47e18c5a2aec64347d186a60ec23e7d15b22ae13fc84944c587f64ddc26243c18782145a279c52f0d6613ca3e2cd052b8e34822aac6d1144513ce2aa84f30aaa47f23dcc55b09a91ede1f2954e8f6b0d0c0ba47ab85d603ac9f647a78c4612823d2c0ef26191e6e1b995c28f2f430c879823d1fb11e4e2988f848f0b117c37f477d8da655b213ec2eb04f91dd631582948ed3372c75747658c3636123a1c23d1fb51cce0f594b48e1b0d3c3be47078e0e1c346c685ef1a4d1c362f485e31a411c1e56f8b130bc22c62380c69f0d422ab225cc6df09711b0e42594c68d4b1a5c36d9563290918ee34c95e7097637ba300c59103b216d22fcc6b32b8a1c7427d865306f636922e5c793279a13ea2e4d34f0b7f41dcad445a3807a01aa2cfd2bd14a5091e12388168b371bac37b83b08ae701c403b901c8adb0d441a245698a6a131a2a4ced90985151e99b82908937127424d8022807f00fc107454581ba50ba279c71f0fc1136ea1784350b711346022820e896f14ac4c944b3acce58d414544abadaa3faa0c8c173069904b609681911401128634c8e1c88db0d3c1a243bba2d245c4a5043a5842e3a0a1c1c3831336177c4cb43838bc617b4533435b89ba13645ae433399ae2f844b786cf17050cb64198a9f064307d40fc8b368627125426a43038002414c133905485fb35c426d8d8885f30dfc169d57323190ad60cf81931cce4962150c71524d61c5a145c029015e04cc02d427995522abc26c8aa6828b18a40a2962f07c5086e33d86850bb907560ea8d490c3e2e120eac61d0c362daa0d7cb8b170a18646c8411783f24ee42f1954481ef0aa4a24402586a21bf41318117004a034c07b81d504f23d8c52c89ff14ce0bb41458a431ed603ac99187bd0f7e1f2496187eb054206b40d789e90d4e0d647fd83152c924cd41c78c8104363a02150c0eb26461efc3f587c5106e2964a9e86f1268a0e4453783570d661c5c29e857285173d8c069828b022e293c24181d506a227fc176802501ee299ca9e869314d64c844f4428b9ec6034c0ea835113fe09e407b8a67051607ac4cd87d30f7a1f24150428b9ec6034c1698a61056a204c14580d31ec6045c527802514b21bec2379465281a0f3c2dd42d3856a204c08b8f6301a6293c241802514b2186c76a949114690ad63e78f6306a2034c4ff827901ee299c4cd82a1a66a27a2145cfa3146909e606983531ec6284a127c3591c8e4cd20eacf6303a905de0bb801f081d08fe347950483ab034c4e840f7822e03dc0698f63149d03de378802501a603dc4308a5881ef1bc406980f710c2274207bc6f106a60d4406980f70df63d8c4cd831f1d6e27fc4f4835906fe29bc8a085412b5a08fc9ce40f790c2284a069c02506a603dc0ea824f04f2034c5058989262a45aa13ec6a127d9034e0ea80f7049e098c069802513c2075407b824f26461f1c440827904c6034c8b5898484f3075412782ed0daa03dc08b86fd04c609e413e80d305162764b818e030542148c2958a2a8543380c8f8829993b6186c4f1428b81ee075413c827d022e00948d492e9049e098c4ee80d3a6461f1c44080d322d109f613c81d501ee009408b83532a7209f49748a03140e075407b824f004a045c1a995391c060bb436a91f106a6283430d8615199509f6012811706a654e413c81d501ee1bf413e9703140509f69748a0684f300941a98a0b03aa03dc1278279004a045c37e8263143a5c0c8d48a3b0966034c4f04279804a294c13c861b004a28742378a2c84f3075412782ed0daa03dc012811704f24ae48d4848d27da0ad429387d084f317b48f891a9143a380c424403180624a4c95442698d1a4f5a127c02506a227dc08b8351004a478c0ea80f7049e09a426c89f284d30d4425989f2849f123408b8351004a478c0ea80f70dfa27d4369824f09c627bc701970313e227e430d95c113a9093e12788770f7e15a417e424fa2d2275211ad20d191d075601286fd1392075427184d91382271473997031396380c4e183cf299e102c4e641d586a226f41a989bf13061adc4dd831f0d420d648b4887511021f243f89649071e08e48a641d3832a588a09ec0bd061903de09e80f7137504f607b8353027a275a0b3c69f0bce1af209ec6fd01d63dac07b89dd004a03dc09e89e082c7185c514413d86a2045c0b186f102ce0d5cb11817509b204f407b86b706a6261418f908f065a445413e82792d124374895823121fd059e07884d90a52058c09e81170df6098c0b389910906074c17686d50d1a1a7ca3786bf10ee22043df87d510d61fc43e98331071e0a64b2e416781ee) (q (ReplayFast.packedGroup 6 0x18b437d4c218be213746104c6dab1654b4026858d10f7188434b93cb069e3b1c9bf959b242a21ec2368b5d06e250224eac9e70f622752610c3072b1654b402686210b1a1a5c35a8c212c5e034c17096450c865c24148840d03d20b3ca424c21860e562ca968621184201346364c7787865212636c34f0db61a5c763937f2b36508c8dc846d092a066c8b649d5934218644ea89a1049616ac3318f1a98430c1c2c6958b130a3084632d21508e62d72610c3072dde562c0f594c3139e29c454f8a8b263a2a5a60ec3510c4a306656d828c82f718d40bd48738e52194a0bdd16911021fc41dd846b2956573c0c1817a8bd71a8417580ef09c24c422c9c5930bb90c1e43985eb060d21ce4398a1e875b1cac1d583ad0372478205cc0b90a01304688c8c6522252c6ea8489c4960f3f542f3968e95fb0fd4ae44af38ab63aaa574c52d131924862e2892090432c6c58b8ae915fa2c1c4108af28fcf545469d87e719252fee4ce85e714d12f5e76c9426855f58bc15785ba978711f472f4897912e01ea5d5ce730a622eac26a4ba58346158a586cd830bce2c32114c22919fa35ca48cc6210b7658a41f1425984b2179c5e18ba509ce24625e1c4d92b7d2b661f78ad89757068cace4ba59ab6179c5774b9b9ad6179c57c4b8b9ea212c25c1cb6509b22d8a5afc9a70c3e285a518c9b30c3e28c25aec621276a37e42da4b59ac32480a56dd4eb05212b66b1d85b30d0616442a44ab58d0a2ad2569c3c9210a16ea525c72b14952b2e1f393b4956b566c2da413d82aa04f40a94a4da55659140718222932f163c20745e58be217944cb4a4b86a611642034a2b8a5a28c250dc617085a53d250cc5eb28d1282e24d851e941314bc37f4a0388922afc5878b110daa1a7c237893f0a56185c6ba450f8d1a24744b38a030bce338c2878cb294072afc2878aca93e7259c4ca85e714b925b64b685df0bda56cc273892092db25b427388f68aeb1afc43f883712ce25b447b8ef90ae9257e26c895f2d0d27b62ef85ed2b66136457949d799c6179c565497b8bbe17b430d8ae892eb1cac326847b28e20eba4afc5e715e123e647c895e90671b5441948f791ee2c124b6c91f0bce25ea4b3c6b70705257e58a85e71b1d24fe6a285e715cd2476a8f85df0bda12dc57448f98bbe17b458d48f78bce35f2418c2590bce177c653891e8893381c2248e0710622b62470c15302ae00f4a5448bd8c46194a45dc48f0a6215c245cc72b23c25b9405248b79d4e5942459c09f0ac51f7e1a987de915f17c42f5899489e3246c278891c914f1a6434486e70981226e34c86d9091e1a2244bc38d197d1bee37d9620911b0094149488b88f60292442cad30bda33921f2c53907ee130425f83e51db10fde29c849109263b641fb84c689a30a34268829090e717c44ca487182364962437c77d147121965b4883a90bb1a74291854116e5213e37c86ef0ca520e62ab8838908b0f8476c48398e3e20e241ec3f11ce520ce3688cb4892f125ca1146698cd2286240ec81d14351fbe175955c8fd355cc76947e183d656aa3d2c7c92afd1b3651286cd143e27bc4e08ec513151cde8448f9106ae069cae146cd82e2289a355c6152c8d184627087a4846b08d43668c10846b08d41ac920d186503de07b843e84bf079c12f4171a402289450f87e90c221cdc3f78a1f02e215543f089d91382269caa096d1102e188c35547e18b6e286a39bc7370fde287c2aa89d9134e28744e085232a811cde3088a1f02e21a6431296610a4215544ec86ab11c5184651287e1108a1cdc1a886110fc2211439b835116be186468f47378c261c740b886d709421cdc38e81710c261b5c2508cf30c2e347a3f0c71d02e21b5c50f88450c2620cc41e87e090671b5c38e861b0c2620cc50b4849879e03ac7ba4845943e2704967898a907b0d542504833804a1282418c5e71a3920be3598f12905b20f4428950e90571234a11482585da4fb2411cce71bc520762938a16902f28742958a16902702848cd439bad6a0a42150c72107360a820bcd60f2c4605e2400cc7108011fbe98c81708e374db4465417182e228622e1c4952df905c6a2581710b8628940b88ab5143e19a438d87e98c2a288a38dc555101621e48b489d88d57177c75b8a208d37189475b417182e2080672a8abb06f611f4793417184021a6c35586950dae1fa429984950ab61c6c9ac81712996147a3f4cf35040105c60cd8171093a390234dc2010d361d962998f348d372864100869b0eca287c2ad93590aaa2ad439b880b10f21fa455a87c51a521c1ca8247e98aaa1fa44b7958711c51fa68da8cf51a2a2b6c2f683308fc318745ac4765840214bc79a47378c36185467b469b8a5a285a334c5291439196631591b68a2b16ac32c8d748a0718aca5943318a5a0f643b286570cb22114a0b432f99764b9a100c32f040211dc2e5420194320cbc3118503235227bc75b8a1b1406120c55a8a1f0aaa270451089d90b0a0bb41ac86a70a2a4c6c42e87bd0fd218543eb93b929ee0e3c1c882010661184630e89a68b874d44512426184c25ad415b87148a0711cc197d44b065e285a224c5ed0bbe2b6a197cab50aaa0cbc6858cfb1a2233c430d852d101621e44078d0f2a0a177c68695cb1a12136439b432f8fc22ad429388010c360cbc6818d05085a161c7b7824b16b6) (ReplayFast.packedGroup 6 0x54ac1d486fd0a760eb41ab96030e16213c29e91e1033659421d4c0f717161dc44af8bd708de1cac310879f04b22e241d489ec97af19f41109211276927b635b827913322084317928106c6261a1d4c3a92422577c7f791e1129233aa1d4c6210d2e551c9da92151d8e252434186772b3e05641d495de92bf27b435b895f11ed2e2e3b8851717152e8e24a855d0a3e3a9c8c94b8ba9da5904a95868d0d7e21dc41d8b631aa22d9451885e7130a26644c3931d13010676aa393b51d8e1a0c0ce967e97131254b0d8ef70ae23b1c08e81552422551a5c0c4951eb923dead988f696bb2db42958b8096b7316c26c8c4895f3281c2968a048f631ec44ee4aefaa3e17b425bc4b713192b1651e852d145d2ac63678887258620ec3f5812d07221c2c2b589e1135e295c0b289f695472a8c5a0861516852a8e30c861d18bd221660b8aa30bda2214562835915612a8e55185ed182d2b1656285ed196d2ba6a92954295af53dc3e3868d29862e0c37044f9909e13e407183b095ab276c29589e091431b3c4504ab98d9e1b44634495397c62ebc45c8bda91431b44536489b93ba14b44ed47e995d2263a3f3c8a12e322bba3b8c40b01ed18ee35085ed0ee117964c285ed13c5151e4c285ed2d5a2df45cb451788de03da28acc2f0c322cea255c61f0c2e2e22254c55318a1078e2c484831e8507661878c1881ef076407b81e2846b4f34b0141d981ee17920adc3cf0a2904f630b8bba81ef056c28b81d90952163460986292c5e35a4b1d8493004604f440b881d17ae03dc0b5889b0212509a09ec15b09520764314963b046a5bbc09e42358b1a35a43f4413d8a2e056c254858d2da607ac0ec8c130fce056c25486b715720c7c28b823506fe3d2c0ec858d1ad258bc314963b00465b4c0f584930b66304c34c86b501a63b4c31d80e1027a41d42a383c9095618b44a989612b5624d255cc1d902b612a4314962f0b1a5b4cb1d8d6909262b543f48ab895ab1a6435b853517ae205419183c904412ae60ec815b09521634609862915725b4a569c0b705212ae61a982e114f739944ead4dd08fd1f9e2aa8c2f1722308c5fe861725ed056e28b81d90952304cac581eb2a5a0fec310963b2dde056c4ec87e716be205c4ea415b89520764ac586210d3229ec29a815a952722ec7c64a7b89525bbc28b81d918262d7cac581eb2a5a0fec310963b102e27644eac58d0aaa1a3444386e125861f1ca7b89cf164e2f240b286b5091a1a945d144a98a2e12a245cc88722de513c1ae856b168d05ee1dd835d02f651f2457c62b094120ae962957e8a2f076428b882b0d3622bc45c49518ab2314245cc6990a6a1ca4aa4837f0c4a39c40698364915f1ca40ec85350c4a1a642db9645102a11f471688b900f606f470785809057145c31281d9115e1634b17963b1ad220acab989d49057145c45786b710560c7c34d962f03b216346b486252c76008c24985f106fe58ecac5952d0b1a1a6435a83bf0c761a24070813d15a63f540e390ab237a2a8c4a845478d6a576c6c987570a8e0284a75482b915e07642c68afd0a2e1894b17952d06a60b84b2286432e12236c14895c303d20cfc4ea47318d3220aa28bc1d9115e145c39887e6913705bc07b47e7aa5a0fec310963b2b165bbc2c686b5091a4c0431d86a506fe0efa398c1d90a2e14d445786212b161a640adc7312c2a1a6431085350e621ca4a9683fb2c76562cb77858d0d6a4c04628815b14f618ec98585590c861a049b883be8fb305a4b9145178be22a4c45781d92a5a0fec310963b0b1a1fa445785f12dde145cac581eb15f1145e0ec96ef0b1a2bf4b0c958b03d654b41fd86212c761ad453d86432ace145c1c3822f1da61f9c17487d88a2f123429885170a3a226c2ae8fc89527138c4c94a7bab1618842c695db0c02082243dcec702e51fa636d87e88ee335d43688a5e8ccf138c52940f78a6a123c07b851c8cbf1a5c313875a8a2b197c28a41d9860e5bbcac581eb03b2199c53d87711986341c6128bbd15aa21ec1758ab92a191dc62f884e30ee22bba53dca9314f63d1c2f888770f7e21ea333c30703b2562c0f596ef0cce137426c87710d6e25bc6628cd717c22b5c175950d29ee2ae611c87bd0f92475a333c3072b1607aca9683cf2dde1dc455c85f10cd2494c34e8f47171621dc33387bf05f6270255ccab915f11dc6ac5952d009a11cc3b84af99562530c54f4ab991421a747a38b8b10ee199c3df82fb13052a4e5f194c3189129ee54994c3154d197e32f84b093ab1b6cac5952d009a163434b86b518ed228629489928fb714a452d47d9a8ae3d1c9de8b328dc71254a1141d9860e562c0f596ef0c421a5c346872b0dc61f640ec8d07184a340c5ad87db10f73094a7b8bbc8fb718642aa87bd0f8e4b0c37081650a424d7c64147d9860e562ca96804d0c421f620ecc3072b1654b4026858d10f61b8c183958b0b1a48545ae81d909b211cc50e41d9860e562ca96804d04120764371855503d60f3c2c6868d2bb63194316866913aa530c4e78b270c321452371c3072b1654b402686210dc61f661a982e12c8a190cb848291059e292c3b8c40d07fd1b8e1838c6d184217c4183958b2a5a5bbcb0a872b03d61a3457c9211154e2bd453d8ab90d3a0d8c0b2861904960bc43ec87db0ee24a7437188a10a4209cc38484070586)))) (q (q (ReplayFast.packedGroup 6 0x67c497451da6b20dd475d451789ba13a44b844a58d1a161c8bd84a50e75143e36c86e289e331042948c52898f0dec1bc80a4893b0de432343bb8dda1bc414643838c5e0eea149c52d11f907660758792833b2e5426c8b9281ef28fc2948a5481a728ac51f4093938a14b44e14065948214b451940138ee2019407b86b708de11ec00982e12c8a29341178323061e4f3428b81d8802703dc23d809300ca004c0ec80a301a504866fe871281a711ec033c48d0339004e35b831f01ee11bc23c87710126019431280d30526019c1618f2f0706051456c836b038e004c0908214870713c42634067852603dc237847b0d6e0c7c06994eb0ee250e423c809300ca189413184110706254c1f78ad9040e071c7ea8067214a408c7df909d215a00cc28e429381a603dc04980650526061c24e82f3028a083c1f880491ee90a4e032835101ee11bc23d87710126189460c830f04aa213cb8180d301ee024c41e820e81a703dc23784790ee2024c03280d305863cbc24984f10526131e442850e85271dc407b847908de024c249891d0525124e1f7954685271dc4a9580f708f611bc23c809300ca1894149896d0ae90a4e24683511a32022c14982550e16211424940d380ca034c3b880f708f611bc04980650c4a306414a830f2e12140442784c68a3b0a6c9d144938926130c1f095730fb2008a10dc6870cf61d5c10d45178372570a278c97b127e185c58885e71b150e0e1bf85e7070643e411c9126893b0bd40c343ad8d421a7c62e409381ee11ec04942859a7a35fa137c16d04b2146c34390f684b305b428e422f86a6189456d8608830f3cbc13b834a82d30d4400f80172af255dc1298169014905ae10b851a8127019431280f701a6024c75b84790b9628c41ab81d90b3a061c12c816b11ee221c4b38b0728f2280c2f38c5c82d70514a02846f003e10fc0b5853a83b31c743128f2f1e4e194a0c3c09300ca189475b80f701a627cc23c86b3028a50142378499023a1ee429d409380ca034c07b86b704de0514b178017081654ac1158479030e040c191806704b229340e381d905ea08bc797918d1a36584c0b78fd501262fec8d484f112424272117c2f5093204840b480e883b31adc1918a4d038e18940698145002e102c12c80672c5e08ac0098093024211bc797808b1a360a444c28249130e47b44c4401386fe071c0098b072155061e07b806504de051408e80d303b21adc11782f5050a07248c680d9030d0a1617a811d093243dc7e8422f81ee0194069826f028a102c0ec86b7063e047411781c9034a055a117c0f700ca034c0ec826f0c4a051400b837f014607a400f822f08de022c21f828505210e0e6048c1a850b1a5c1d6853b1c7109be03280d301ee0764205952b11f211e4443895f0d7e21d48b787c9050a179c2ef826f15550a1635b838314b9076631282e12c8a11bc20581d8833b28c435980a51cbe158426a406581ee0674142931910ce27b43b880f7050a380c5b4819d0a2e35ec24e896d091a1a6436b86b32ce21ae435b820b063e1794428859d2b8a029403289d690a3247434688870dc21d0442883592c92143c4b382391329145e4f6877101ee0a1470185168a8f16740b945178d6e0c7c7aa891d16d2493c2a3449d8da61b44ad085df1af10a1607b8517033a27b423d828482d712742af816b0a3d0a16310871d146248c43298df518f60a12518c71d2c463c9c27d49ed81ee067431dc47b0b9517b60e98c468b3b0dec2ce451781ee11e43b8851716d223dc2f6895f0a8e1a8431d8d750da22c5c2ef8b1093af3fbc4a9c967132917b695e85ed2e31246630c8d4c87c70f8c9da485190a22afc2ef8ac090a317b42f38cb2833b03dc23c819d0ee22fea0cec19d0ee203dc237886710a1221e4eb85df0bda2b32433d64d07de3dec2c888672a8d214657785e510a2179c2ef899490a321442f68a5c90a31b3c54d8b0f2a822a0a385c48d081215222a3cb690a8d0e7e36895d109b2361a137c35d294218bc2e2957f139d0676385819d0ee203dc4af846f29da21440f58b83073e1b3c35b826f0bce09e456b868d12a6136454b426f873e1b3c0f5826e90a34644aa3419d8ee21c2c1cf870b033a0d3c39586db0ee203dc4af8621080e1484237853b123207acacd8b830d9e1adc346883b110e2264428826f0bce471c13c8ad7139d09be4108ad704dd2466a79962912321a140b78d4284df09bc5ef482198aa1364621470b8ee22fec3b8851729da515c51885e70ae3263430b89988753276c30b89e6833b2e2c0ce86b70ee20e7c600895f2c8254ac07b868d08de53b45c1883b0e16226429e8709299615c41d485e71562337c26c8cd487530ea44104571892a3f7cb2843a98c5e26620cec771171606741cfcb0d09b22e6a0cec0f70ee22e2c4af846f0752586c2b88b8329da1cac310879f04b25904346819d0a76101c41d889913da179c1cf45718cfa01ec9da9277242232fa1cfc6210e561ba41d0839f0ca618b49e08b4b242215c25a5c6972a8e4ed434186772d5615c67dd856b14a9067607b846f2c36188439596410ee21a3424a819d075a4784329862d2c064b5cac78fd0875b157408f8ba3234a4ed20cec4950db21cac20392b70ae206741d08ea716950ea63b88bfb0d1a590407b87711716257c23794ed170620ec44c961b04b2) (q (ReplayFast.packedGroup 6 0x21bc5e98e3e90cb004c36888f911c515d635080130d7a21d48b788770f7e4c649808c5101d614f4981944f16662fa4471448b8d42004c35e88770da21a34432848b0ae9058e075816290df21bc69a94df1a5d23d62c4862f298d154e2a986290d4224e400986bd11021fc443a916f12061ca429780ad11ea24241008a3729424ca4ae748f58d421af443a87c910ee1efc43c868d040221bc69a8bcb120a2b82437c61710dd02b605693de8aa724e400989030da204f42a98a050aeb04940098ac5012607c447a45538c4a1a8400986bd10ee240c9ef89bf015b10f4056420188f21accae586d7040250442ba8ea08a5f14bc2a98b808d87059c2c4862f0d8621f249cc95100262be436886a1127223424a8c903260203ac0098162815b14d434c80250e520d9435c8951015a01ea481c6d100261ea45038903170653b447149038d42004c35e88770f7e123448184e316ca27cc4714903891a1a8400986bd10ee1efc34689f310ca238c4818b5f1c7e07ac2494a078f521b440098a0729da238c30b8a2909b228b2503c6a100261af443b87bf0da212344f988e30c2e281c5164487890e36fa503c6d100261a8435e88770f7e1ea424689f311c6185c09e84e3140e285c7bd80fb0289281e36880130d421af443b87bf091a27cc502d4d911c523e630c88f893e71484a8c95148f531adc18f87a8937f1efc3508f8d230e25ae07583cf260645ec4e549098da224224afc219131124e630b8a04926b14ac468489383d653a22ffc6a10d1a47b42ff88929257185c5a449098c2e14b447149078a56291a482c35d0e7d20ae350882b21fe0d5ca1e822d102657b2481c0131666238a47dc9c30a4e271a47ac8f508e6536247ac013002a1a8436894cd08e62b12046c351011a3b62478c96b07ef0fdca97434b86a202320b1c6a10d7a21dc3df9303137d0236179825523720d2c046413d827a058c484481da60254cc4e74163827a257c2708a4112be139c274813d14ae288c9ef83cf0a6a380c205970314662994a678a5e827b04f447a813d12be13844ee895f09ce13a409e801302c6207429a970313b120760ff86d118522b5461b86171039058e4af84e709d204f4009816327be4c641e788f118565b0c61948f1a7be0f3c98c840b2a5645ec4f141638da2314c61481630c2a148440ec8d10d3e30fa1dbd17b28f61a745cf4293997208fc630416398a630a430a840b1ce6573462a413d8da2257c00986b70d420edc09e816311e2186446888ff052611cc6ac47078d42128e36888d0827b0edc35086d112be004c346813d103a1af443c848d03fe23cc47185210e0e5c0c25f8957094523ce30c86171255207609e83b70d42004c35e8877107e1efc246881d278e553c07583cf260628c240ec6a100262da435e88790d1a24148bd83cf230e1c1e480877d11f9128e48184e311f50ede4af801302c60edc38388f30d421af443b87bf05d638fc98181eb03e24da431488ff1fba128c8f9890683e31a8435e88770f7e4c0c71f88750f920bacb3e81f08e0f23cc350801305d647349f643b782c61adc4af80131ab21b4449a85210a72238c30b88fc82c71b444af801309c20edc09e881d0e0e148429b816311c51c1e27089c509c21a8435e88750f920bac9f6812b2c021c1c522481d89c2281a09ec3b712be13a435086d1002614d435e88770f7e24e49ef93012e0607fc4ab80eb103a4c0c09e88e292731a8400986bd10ee122e3df883f27be4c041e780eb269e122a1dbc95f09ce138451d895f09ce1a8436880130d7a21dc3df83b71456148429c88e30c2e28b21dbc4e70da227cc29085391a7a238a0f8c0350d7a21dc42986d10d1a161c77f917b03e221ac06883b71b42369a49ac6a10d7a21dc41f8a031272138c2468935097e0fbc1e78a31a69e24ea501c6a10d7a21dc3df8a029457139c27497031782280eaa5930293e7139c35086bd10ee1efc41f848d1ed612fc07583cf26064d3c5f549ed95d61df457f49d783f253da4cbcaab14e65b44544497b8c2a278a4b8c9bb13c626142c3861503f24fd24b6c58d1da51cfe35094f70e7e08c4abf49678c5a2aec4e9495f8d6e0c943d4c01322991ce61169681057613ea245d3031395005635086bb10ee20fc9e8934f10a6185443a87c90faa1efc36894cd29f2122c00a44f794ee5c5c0fa8b2489eb4bfc18a432f865e297a252c6190871122e30a916910ea1b4435082eb094a5332152d15d15e500e638e9548802b00e477f85870da21a84175930303e23d0cb3e83b701a2005439c87a9091613d427b95a91dd23fec152936292a7158405244a7894e47ca49fc6190c2e2cf2490c52b11c524768308ff9026642ea47cc617135123de64d8b4e914702a46f948398b1a265a383c6b310710cc626c833088931124383488781523782168c65505a1221642288a28f6b066c3da4867818a392a428c1711a4521162c78aca8ae701cc2b9483d8d26592a408c6d11e35176e34785da8fb3013c93f47718db6521233cc02b0cf110e629484388eaf028c737475587a6204236ec3531cd50d86368836085a31b74168473b80321d5232ec1830cb91c7e36a92f68e170d6cabd46ed8c2a38f2371c52d1c611ae6394954886b757c41ad84e316dd179631385b4865f004c519832f1481177e31283648aeb1c7c72a8557015a) (ReplayFast.packedGroup 6 0x1b4434d8c5d1732232c55641158c2a185c61c4035948214a452b4015802a00d44e786a100261af443b87bf01e326d4aac899881ab5b444da4035822a098c00a8013139e07dc2cc869701e2035429b80350d7227f201ac6a10d7a22043f888750f9221dc3ea87bf1c7e0bac9f6803506b245941c7873f0f1d03563508015002603c435e88750f9221dc3ea89cf1c7e07ac17593ed027a04540fb88f10c56290452b84d9050e27f436a83591ff6517c06a84f4850f005409e8115139e07dc4788a4114ae136429482eb00261a8407893ed01da230c35e88810fe221fc41b88750f9245bc71f81eb024a0fcc53694a12b9e5804a55829f2d06501a0fbc01514be1a8400986bd10ee1efc4e781f193ae26620f1c4950d661ee20d4c6d511c5045600a80f1022a06a40f186a100261af443b87bf139e38fc0f582eb10ea1f24ac5899914ca1cfcaf083571caa29b20f1c6a100261af443b87bf139e28cc981883f10f20194009832f14be2904256861b0bb506a608a86a100261af443b87bf002a20720bdd20f0529045600a8013022a1adc52b8a4109b2358208ac01501e2045400989cf1c7e07ac35086bd10ee1efc98180eb0c5205ec7ba83cf10fa1ff435b8a571446138cac5841b13320c7c119882a82f70fbc096c5b90d06130a08ac015022a04b400a8013139e1a8435e88770f7e351c4eb8aea825b186c52f41158d42004c35e88770f7e273c98180eb022a0cbc52b84d91481045635080130d7a21dc3df883f10f212347c68f7513e60f3c47185db2b4103c600a8a1081ab13642418d311e860f3c2c185b8802b0454009848b027a049400a81ff01e204b4239817b135626bc35086bd10ea1f2443b86d109b210e406a89a282f71a8435e88770faa1b4430c93f129ce238a06ac7d506b23feca2f817d01a904b609e848b022a004c00a80f103e207dc1318125025a009431184730d421af444087f110ee1f544e481e313ed04b635086d10872136435e88750f9221dc3df812d1e4606a406a89bd115a22ac500873f02f503563ea86a105e23fec2ff831501aa120c6d141f7804a188c35086d10cbe5bbca0285210a66234435086bd10ea1f240fb89f72d1659220fbc6a10d7a22043f888770faa13640fb94e90bfe07ac2418e3f138d07de4de89fb13ea0baca2241e3912638fa078c0150916045409e828703ee11cc0ff801308de078c1b3861906b603c44cf436783fe1b4435088e308720e0c58d41e383fe1a8436896ef0772234430c835b06ce1b444d9899f03c626b21b3c53306cd07de0ff84730d42004c09281f700261b441dc88d10c3226aa1dcc52123520d9e579855b042d0a1e09e848b002a1b6c34b86a1022a004c35e887522de00941b381f1050e121c1c18bf1294218bc5f686b52a5a562c2c683e707f208143b843839c7e03c40f584dd0f022872143c013027a122c08a801503e21a8435e887522de136424380f113a60d74a2790890a7a271c0f6c217092a435a078c6a10d7a21dc3df8e3f260607ac07680f12b1607b471f82eb0d421af444087f110ea1f248b788770f7e0d74ae782872942475c1c181810e7e02cc31a863303a223041dc41ed83d6562c35086bd05d621d43e48125118e29a48f98485133a07b410c8dbe890f1acc2ce95c51d2d0fce01286230d661674ae28f2f2e1602920f8c1ff024a07c40fbc6a10d7a22043f888750f9245bc43b87bf116a2714522930306ba573c14394a122ce58020f8c02503fe0494b7794050a661a8435e88750f9222d44e28a3f131e28e41758e3f23e607b40fb82190912121a00ac115091604f40f884730d42004c368812507e60054a9288d083e3122c23981f1002604f424581150c46009435086bd11021fc443b87d50da204941f9801511a218544fc855329d107c62458473002604f4245811504c61a8435e88750f9221dc3df812507e600540f884fb0c2a15d44e585fd120a298a2fec6a105d659f452988bf14c613640bd4575804a188c359859d2b8a3cbc0528085052a154e0f58e3f139513ee09283f3002a1c1a0f8c0130da2238c30a8a3c802b2c6c2cf81f100290fce35086bd10ee1efc2468539098225ac9ec416392ae4f7a08ac48b002604540b181ff08de11cc35b8cc51e661b444d2861928a9045624584730d6e058c24581ff0da21a840098f330aa613ec50a86bd11a221dc43a87bf101a207c8b7811507e617f42de94952a5a15d466283cf2c390fce31785fb0aea2ecc1f98bb0822b333c66881152d9113ee0ff86b70d42004cb7784fb0bfa1aec2378cc48bfb21f442585fd176e04bc54645fd90fa212c43b87bf0aea04bc4c444fb8e3a1acc799862d09f61c4c1ab853d0bfa1b4435086bd11a221dc2fd881f0d4a39b45d846a590ea1f2443b87bf0aea257cabf45fd8d422ebc6698ac70d7a08643d288748aa7058c012848b0a66501400986a103fe3ccc36886bd11a221dc43a87bf0faa45bc50a85530bfa04b438445fd8bfa18bcb5e85751741154e29984950d4a154c9e046a58c5e15d45db86b52a5a163420683f90d4915d6a7b81eb2b16283a08acbaf19b2045466a45538a7a5bf20b1c48b08e6058c0098f330da21a8446886151419058e009848b0a7212340b184c08917154c09e89030da21a84009868d0e5214bc49c86bd10ea21e48b7848b0aea0804432942b0126))) (q (ReplayFast.packedGroup 6 0x562c4a584e3129a2d7c4a1494d928e254449f861f1311252eac580150c4223c40fd819d00261a5c4bc86bd10ee21e44a58b651285252e346894712a2187c4b848f1833a07ec00a80130c42562c3958701096e1a3435e887711e2138c4c548f191e226fc41d41fb83f626840fd894b12c226a400986a10d7621fc41b852b0ade14f4009897b11c5252e0fd892b92d626a20fdc01312ae07ec412819d129a187c30c8c3a904b1a84a6b955883f726044c28015033a255c009958b0e021aec43b89a50f7e4c0c07594f703f621fc41b887d0ffa1cac31084b70712209449586d30daa1b444a583cf137e271457189bd156d271663e856f0836060c0998748937f1b543698afb157a26f61a796ca934b187c4c6495780260674a8a8b3312e5250e4ab89970caa1a7c3508ad51285265e35e88770f7e5564ab08ad50cc223424c4c69f2a2a1a340b388d110ee21e42aa84e312e125ee36886d5169e0e945bc49798d3e1a8462a494d8d8248144a649738d1a1b0443b883b0da2273a4b8d515179e4b243be8ba717ca14c49e5496b8c2e26d24b0c19d135d257e951955892af26bc2718555102e238c59d4951964e138c596494d83e6556456a8b7c92971e4c57f48f195ca29fa412d45511c62aa42718aa4833b14d400a872d033a0d4c3148c6f0cfa16d20ced58b0c421a5c29a80152796586c5498013260203ac98c952b12962094478819d197228024a5cb3311f632e44e94947979e138c5dd494391c631542718c2c927f2f142718bec92732f942718bbe920f21e43be88770da2241c41d490d921a274c9d78a44851f0a3c0d549338dfa0a52495c555102e5152494c6b50ee1249e4e289ab2ab22772484c1f31c7d02f6b8980bd02a5176e26c85da8bff1ca42ff45178a2e341c2708960920b1cb42ff49038c36187459e49018c36187453c48f9992e187c5a648f78d3a1b3c99888d110ee232ca83861b14f123c647b8c9b1255232e540861f15cd231e9608b3c91870f0c43748b5993a10b465648ab92e610b44b248938dae47ba416c82d27a122066668ce9085a336a437c1df1cf52196125929d263e204242fc4e7129520d641d87cb26691d0e3a194549057536cb3a42618dae079c13046478e420dd432347438e862342410c4e11299207631280a105b60adc60c845f05211f6e527852714691f16063847e87c73cec1f143d99abe0f646a047b9892a52da3d4c6330f891e963478c728f1f0d645a84213a2fe084c38a471399621c4a3b0c6570bf91d7e3ed8a448e871a7c3508820835b284c0d68a588e7f536c6a747139a96187c5c347099a5233e42168d10868f584c8c6819f068d14b629694fc8d4b0d141c28345033646e2331cce906ba319a32fc61f145d0a4e47182928cb7344cb7c8d808c6b2dc414646338c6635941e983d71a9118ce1ea83d71a65181e28c83830a3d17fe36c8a088bfb1a3ca62439f8d9e0e7a292c8ff0a4a24022edc4e112f10bf617e897e8b7f1b5465b45a5aa561af227cc72b09f115d630c8f1082fb05f40bf875f246a1d822a9c0c71bfd13ee2ac91e089eb080458e44f1877a46aa24bc65308ee0afc6fa972d0149122e70a8c308913520c24b8022890f24a45ba84df1265121621e807b24da4874a754453a5b61db21f9c53908c90f9e87f813120d90ee61dc93ad1f9e08dc86a43b9a1ea1d0c86243b78096100a1d4c9451286249c4a3861928cd0b2e0bf82ca8707114c21f405b85ae4ce402d436784ee55ba1adcfcd1fa6181c7e3432f8b7e4f42143c627094109a6060806e84032bb42168b0083ef311457a82191acd0766348882710860f5c2d286630b5506764f8852713e904f630d8cb8815b138c63e883522d50056056801513cd045636a880a815b04f40568015022a11cc44d4115827a11cc0098015027a0ea40ec40ad802a045409e86d1002607fc98093df01d6255c0fb819d0c2602b449f419d84d232e40ce41f793b6149c4ef4115802a278c09e84730026005409e811511364c6498093df01d60f3c1db41158026005409e811508e604f208ac11503b332e410089ea833b4c645cf413d850e07dc00a813d065e1ec209ec19d050e07dc00a87b10026005409e83f506b607ac4f085231376277c0ec93c886b74fdc7b380fb01fa3cea0cec2870dbe07dc00a80130d6e25c419784f1033a4b3c13c432f93c2138c29189df232a2762143c01513c20a1c00a87a909b22772143c1f703fe07dc00a8013065e0a1c629823f079e4f62143c4e3050e18547018c2a850f0a1c7018170865f0054368801312f651520fbc01515aa07dc368801506ce0d6c1978617002a004c4688cb90d3e2d6cb77882086cf004c00a81f70da20d9c49f9455077203ac1c143b984d226ea1b3c013027a00540fb835b06ce0e0e1c18c3709c63dec61143839f1a3dec7ba83cf13c21b44346861710be20242719463184d0d9e36880eb01f60d9c30b8c3709c60514611436791a209a434f8b951732138c2058b9086b7004c00a86d1075251520fbc01515aa07da197cc3509b230da149cf57188107de00a81150da2004c0fb945513c6067411f88cb04d212b455341f783ee00543688115002626ec346880b10f21af432d91e505f65ab44cb41f7802a045400981f7050f32e43688b9f0526123413483cf01d6130a0fbc68d0da2202c43c86bd0d3e) (q (ReplayFast.packedGroup 6 0xc8c95581bd03690c8670880b50c120704ae182b70a9e2f0c0a840938126274a168c3530c4a0b843048e1106ca4cdc05a84530ef108c65848aeb06622bd2049c013015a024c168413d8372222a049c0932a2a04f2049c3530c4a0b843048e11016a024c1b2935b0ef21dac3b682311305024e049813d827a270a168c0571395091e168876111a102b600983b900ae1a341e98247036212c4367933110ee02b43678a7f14f22484539424780ae0ee41e982470e260c8428a82d116ba223c59b424780ae0ee412383d3266221dcaaa86cf2a2a541a123c05707720f4c99888770f7e0a0436782470e362ca2123c05707720f4c99888770f7e0a0434e86cf126a091caa88b2c87a70f4c25484b087a715bc99888770f7e0f4c2518b6687a74cc443b87bf0d3a1b3c1e9861f126a091c5f594f718a50f4e5bd852b16821b3c5b488e287730f4c02b83b9096115c698293b687a70f4c2b889b90a2b145444889d28a2b21dc28a457187a6015c2b7cbf518c224245c3455f8d424a8a28ac6bd2da2514a1e9c3d300ae4cc443b87bf0abe26c414085151971157e99888770d9e157c28a95068abf2b1432f8cb88a2b4db404940adaaaa02b454b44b1950e2c54b688a9e89532c14573852b11ed129e65c92cf1799128e5e895591871113e271856e8837015c53143b9a66221dc1dc89811122260a1e9c3d3266221dc3df82810e5a32e496784a911f50f4e02b83b9a66221dc3df89e310b6272a1cfc0c108fd0a0630e89030c36275c59441f79dae3c041198dd883632404465418b869e478470a83aa82b712342a4412d907253ca069c1f32bc502b6b2b8a9080cb185c3a14057815a015c4ee958b015a58a41158621002a1a5c0d88e11016a019429094ed0fd2034c40a82190ed901960ad8057015a0a040ad8015036238440c580b505c20d4c03280572b1602b4b14822b0c42004c34b86b71fc60c8c0968cb903ee34d2096d1b7025a07040a181e30a7507deac586210d2e35ac6b78cd7043217fc6ab8441085a1e5a0adc5710026562c05680572b0a1af443a87c910fa212c00a81b11c22062c05a82e100ca056cb14822b0d6e3f8c19181f70c2e33bc69784e311ea34b40fd8d3483ef07dc6ae841b2afd06c6032815b2b1602b402b9585002606c43f4895f135506c602b80ad16c606c4140c0130e0e2bd20d8c0ad00ae2d8c0098cb9148a06c431d8014836302b4ac5805700ca056c5b1801319722914ac286b70362265c38541b183f600520adc0572b1602b431080150d2e1adc5ef8bcb02b60d4c708818b177a2f842ff8bd9139e07ec30b842d287e2f8a0adc0ad00ae2f2c049958b2b0a004c595861f0946273a032c0ad00ae58a400a80651c2202d4ac58015131e0b8411583b880cb004cac580ad00ae561435d88770f7e249c4c74057802a015c03284dd02b638444ec818b88f63b0caa3415b80ca136426e80ad00ae226c00a80130d6e056c65c81b108f611e42e5818a836325bc0fd8c3282b7145423c8b6480cb015cac596290456005403282e11c2202d41dc898480cb019405680571136562c009815b079e551a0adc15b10ee1aec34f89e482b71efc40684b1130a564c4d040659376015eac596290456005402b80651666273c1708e110c2e02d47de8a90825b1e6c36e406580ae004c0568065025a024c4b9412d89b22722032c0571306562c4e682190d42005400989cf00ca1aec43e884b025e17344b34065939e562c00984dd08f22a3c5e2821903f62f24998879d0b99015eac596290456005402b80130d421af443b87bf0ae2556449582e11c2202d47de4057815a0194a7686a12b1658a411580150026056c0d886bb10ee1efc406812d00ae45d44cc40578712004c02b82e11c22483c7de4057904a269c4d78057135104b639594f308f6551c33b83cf1d865034708812d279a1c5438b855f1e4d06c600a84dd09b218ec50e415b815a0194a7681b102b5015e412805682b7004c35086bb10ee20340ad9546836353b41cf81b080cb0bac350958b015a004c140806501a6129c9f64281ab1602b400a8013050211e4a2b81fb0d421aec43b88750f922034513899d14d228dc1e98219104a2434abf89b9083707041ab95c28503562c00a801309ba11e4510898b144607ec361828083f7395423e93cc8363004c471419d8ab653ba02bc3d300ad04b64d69559132102b624980ac817f02fc14a40ad83f618a400a8353033a004c35b868d0e02214cac58e110c121cac17085b7241e5a247f183230efa02b41d78357025a06c42718c23185a30bc3da816683631a3461b897918ae1ed435e412d8d420bac35e88750f920c5408587ab02a102b670085110259015e29586c110fe20dc43e87fd10ee2014056856f0836113c0c1805700b206c2429c9bb033a00540fd80130d421af443b88530efa251cac586090b6e24fc1248939139e185c21694468efb1c0400a877d03f51ed630b89068efb384430482e1241e5a241dc470190c6262c271898503f600542db87b5033a12dc2b887012b622b8a380c5710026562c38086bd10f207ec00a85b70d1a1df44c84863833a264a3dac19d096e07ec00a80130d2e4dac54b8a8915221b04350887f16e620dc29e8c7d034e182439585b72b862a543da885d153e218c24686b304c107ee478819d03f6005400986970c42) (ReplayFast.packedGroup 6 0x93c0f58fdd01ed045e3f3871d0a4246a436c81170b3e101cb7780f7163653b423786690f6208642f4828f06a20d3c28e82451e650a3e2908f352351045e58d94ed0c4602b49dd8eb701ee46a436c85211f421b7c147851d06a2539c08b87e6851f1ec417594ed0c463adc07b80351c26178c3f3412982520a3a1f6c67d28ee18a42d983ed08ba1ba43b1806b2e2a028416782908ec7114444b417d82fa1d8a429c01519d2319c1ac8cbc907f58ac37f483d86e6580cb2244b984a60a4225ac6cf2a2103be07784b9096920969b480ad0acd208e35386a318d520865768bd503e62daa40ac20b1dae201640296ae8fff54fc3ff48058ffe2fcca9f8b348703004c1c047ff96262fcc5c247fd815a266a3cac01b2952225c21287948e4b1c943634245aab20b2412247ef8c324b623f4c7b7044517661b185d88e070b2438145e58bca015a381c1f31d961c0cafa47b786460c7c0df95c28f6b27a4533821913351e6e1038205004512c67f590f904764502240c363090231d43cd42fd89620bf23d5c3552e3a0d323cec621293507760ee8a7c8f3725fc1b1894e8f2f570c1a986aa816f02dca7544f789ee5c5c5da81f316a90a16293828484eb1a4413a477d8d264fba3b5c4cd0992077a3b0c0a11cc11cfe9e38ec28513358c1448fac8e374e0421f4713921e24544898917123641bc49140bf8c4a2b2405f806e8e0f471437792a48e032bdc5688b1f15862c645428ab316391b76b178023040e2212361c6290b2208142dc46ab95a6306233cc1df0add197e7638f3a8113022400b8045110918461f791988bfb3b1c9a445fb8c422b621fbc3f70b222bf22edc04d00450bfe17f85ac8a3b14744d745298a52243c0fc89248b9b374420084c28b7f1b3c2fe456f83ce18d22afd31307e514a60fe89108a47519c49e451d8a5226aa27bc59909ed02f605e81548a2b50eca1744e181461922258c5db2b0512be6f784a380425202240c85f1042328a049c20b01250f4e347861d03fa45e2056c0ad002907c626e84e31475035601288ae815b004c06a83d309461a6429c80ad0c5646dca7083d3015a18ac25185390d3246dc06a84b103e2161c368917b079e1af443b87bf07a614e4347848110d60bac4f541f187a602b431584a30a721a648db81f0815b128c1e9953b095e5b4405686a1134102b625884af2da2128c4d185870c2a02b435e44af896226ec4cf92511305128e25884e109464bc4257898e8947128c25886150da21ec44f087ff13b9138625184b10c2a1b4458d88e3137512be35086150da2238c9ed84af22f512c64e789e72a9a38fa0f8c9d301ab4cc40f880d506a60f4c315887d05c21aac31696448953088c97d95c283e3279c4e7933110ee1efc0f840d5a66221dc41f8599283e4f4406a89ce894f278429189de894711cc1e94491a83e38fa229c01f02e50f4e00983d2889f1a843f7836487a7113c1e9836503d638fc4ed444f87a6270a20dc38900290f4e00983d306ca07ac49b43d3802626ec350836503d6273c2c3941287731b3c2df427d84fa314a1d7c02506a90d96049801486633e3c5e843218daa17f2168c5990e7d0abe24887b685271b3c45c42858da2286a140c48d175505360a6952c848f14743d7422f813e30720fdc629055d07d6170822e836b105c33c41b18a62208c7c640938026024a0d4c29328a904f634c95748127024c09e8e110176172a09ec1fb027a024c02b8285035206d40d884b705a106d60da92ce8353024c02b81fb050a54540fa81b1151606a454441f583f6024ca8a8057027a0a140da828103ea091a140cb210d420a02168d6d114ea06a4539429985d60bb4550428191a2091c36a81f5164506d6140855f120504f602b81fb2a3e024c142813d03622afc0d48aaa827b015ca8f8299027a1a8461c8b412d5a301c30f871e827b015ca8f8299027a547c4688997036904f6a8f813d05332cbc5e88b971752187c0d442858d6e08c61b9834f0e421acc2e5859d0e1a478419181bf075d07ee0fd8092836b1b545a6413d91f21af417688770f7e55844d840938026024a056d17b10ee21d41e7883c812702b409e8093146e267430d92ce827b106c056c0ad0d6e1824708813d06464aac11180b7268d04f605681b5012608c409e83b90b6e32e425384b6827b08c409e933110ee1efc30d898d0c36024c76289d717fd08c609e81b5266221dc3ea80572a3e32e402b80ad0c1209244fc96bd053104f605681b5266221dc3df869d0d9e024c11886992cee148409e88d10c2a186c1908aea827b02b404981b50c12384405a82310d3259dc29085b704a64cc443f883710ea45bc34e86cf11a20b8422086092d12015c142813d15ce351c69b8c392d92150484485fb06ae3f94ae1918b221104f630b8c5f1aee1504844844f06ae347c09e95c284634cc443b87bf0d3a1b3ca7682d111a2185430d82310643275c61d42d1a9da1a74367805711a2536452f41b5812602b43048e11064206d4198836507a60b444c643d38d3a23f41e984e101de1844a5c81f9156d0f4e6488ec515c10d9619880ad012618247088321036a02d4312933110f20d4c346861b07a60d942db82d1088227b43bd842d13210f4e30d83b9a59e1fa465c4331815a024c3048e11064206d402b833105a22652198d369293e27e20dac6b704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0199051220243fc05380c91fae00a42a68745250a133c02840c9834e44040198421019243ec267803b8066414487f84ad034e002c87e806f20da054c065803b01ba40a2053d0ff0066029c7eb80c9020e43ea064c0c90581037622593f880bb013c20a80af245e0592005c05d205201f422b800b01150176212805d084246fc019905121fe532c22890fb095a0f148d5915d01ba0c4c880803320a243fc87d84ad278e11cc3c5952d09ca196c0568d051abe10542b58fd70282427206ec4ef0066414403784cf0a2641b484381851bed017687e90ff1fae532c0199051005201bc223845708a240a487d841500b903262678152813b05fc0199051015601bc03e94031b661dbc2b2875300fe111c22590fb084611fa028d40320d900ce0a6803301924f7c028906d01ae053487d90ff02023f5c20a809c81930144836814d21f643fc019856500de1d2c40c93df02023f5c20a84ed029a0144836803327be035ca17847306c901460a690fb00de014406c9087026a03247eb802d1b960302064c07d0066014406e813501b6007c00b801d02163bac7778421231246ac06486cb091239f488184d520525c840098d290b1a4cac2ac922b0a0211d412986cc826b053487d90ff020f104c8814051829a43ec87f807d00a2104420a82ae80a3042c0a6803300a2421c09a81471fae00f49ef8106828f42740a690fb21fe00cc2b2806f00aa05940ab874b0f12379c2e09028826b014484390ff00661594037807d19021ddc8d8881b0e9613ac24f809d11d63f5a04ec06f03c901460288271220206341478e85029a152c8c38103028e3f5c19484ef00fa51c40838297006615940378043009240a486080711d5e02a43a2809d25da11ac904813522090a3e87f810b029a43ec019856500de01f484e84051fae055c0b2874b103213ac24f810284e3042c0a6803300fa3a8c8cc810304e210140ab42718af600ca0b2c02d0a9905360a684bd02ca10d20a6c03308e6059421a84bb23221ad402580331dde3674394814d080d05960b280d720da0364843806f0192104420f87691fad032606b906d01b2421c0c280c921fe00cc2b2806f259a4a3c8d887870e96379c84e91b31fae029c7574161a4223f5a02eceaf0152393a019c05d006609c42378161087d09c687f8271060240a2138c07d051e0cac1388fd721f643f403788a28603010c019934d051f43f413890fb00ba1044881828f008600f402490291fae43047f785a107b90a3e147842100b90b1e223844b016a40a2147d06d04e243ec02e8411006601bc7eb802d01821d149428c81051d03067eb806f00c23abc0604271883a01720b2d709205103068148d1b267a3fba035c0ad144901760b290fb21fe01ac7eb841500ba00cc364865b17c202b456f81f90a2a430202ec0330d9243fc5f080eb00661b2487f8eed058e0174385807d129248ac860827120510176309816521fe00cc364805d198a030441c85b8818343fc01986c901d63bac0f583010f7a1f24a17854501b620e4a5b896f1082335a02ec16521f643fc0358fd7082a00b401986c909ca01bc17092ab21e204ec058906d1072017406087451b8e421a163c0352b1a25ba157c5a31fad0a3ea2e908683cb3abc214902882cb012c0198eeb1dde303c21a80db231e1634a4140c181b2136a035c07d0b4500ce03e806b08fe03040b290fd082243ec1da849f00de39cc6de90290066112c1ed87fb0e9e3abc0d5c4211fad059603580c1230e1102060c06b00fa37fa035c07d1dd63bbc0b290ff055e4f641f5804b0976116c1fa9191235612843c580251b3601ac7eb91031fde03020b2d3d9055e059407d80fd07d646448d5864b0b25059637885391dd63bbc87f93d905820fac7eb91910f1638e48818d1b018310640098ade80df01f409280c1213a01bc7eb83e7032607140378fd707ce43fc09b9051024a035c0f2406f884201ba09ac2b921d901be092806e8183049403e80c11fae04d4836812711ca414209ac0c11fae01f487f813506564142037c07d00dd030609c90fe80fb031c05d80c121e240a47eb816500fa3ac40d5424f814e43fa122c4172205029e20c910280fb1d1c3a98245220a03047eb80bb2052009c06390f1014e01f4163888704c6430478690ec82cb0304062809f02c9091687f80a7018e030405d9029018a427412290fb1fae009c20a854d049e1d1c3a990f10142221c03e90ed04c63c22127c7470ea643c416390c082cb04940b24245818e43c414f80c11fae02ec814802700e2031484e8eeb1dde43fc09c8245099e41b412784691bd643f2127c17f077a029c3ec94071fc603243b585da848b03047eb80c5213a43fc09c80c721e20a7c02780bb205201c405391010ad611ac0c18daa82cb42747eb88e70266493482841178c02109a07bce351c661bfa069c1f311b100d658d87e701a6167ca76846f0cd21ec42f792f10069034e07b94ed0c4e1a5c29080d327761c9c9af94e723521b6458d85030a3a045c3af87b1006a05943eb91e52ab21f9a069c0f70a4246a436c872b080e0d4c28e94ed0c4e2c6c34b93cb29ce045c3af87e70026034a07bc0f7002a4eea07bc1170ebe1ec4799835d16360bac12287e712b614741a894e701ee0b0c37d862d0fc207ea122d4ed0a4246a436c8fa081ef53b431387b11b86) (q (ReplayFast.packedGroup 6 0x157a09ac003026a02141fa83eb0e561c8c10584772e26054e3288152810f000c38e872b0de2021a09ad2110269021e0438216826b04d41fc804d010a000c299872b0e461bc437586d91c72054e18f8153283e434486f82431f9504d6311808500061c8c395813505e655ccb8e831f081a08ac7f78152826b000c0f686eb0db24954001871d0de21cac0f68495010e13340018df102de008c37586d92ac611bc6f640878aba10ec6eb82d2800714cc2e18087010a14cc311820b02fe04d434b93cb009a082471283f508e611bc908894904161a5c24a86d903be1abcac080150f76159c001417f8a661b6404380850c46082c2038697279648546eb83cb02fd002e00a943902a60c7c53381610432002a0bfc20b2e3a051c3d5816d012a56da0b6c6972981051e0ed940a826b4acc2324087810e04d40a34161802a27a20a9c0151335051e043862329e616ec3418deb1be104d60b78884810f04d40438f030c46194c23b825a82035ab45448a7303fa2aaa043c085283e021a06ec32d162a2e1c0f98bf4810f04d43118533010e040410b843b1bae03749e5846f1d2e051c1a6867b0d0a1eec86f86c72dda11220a3cc7b2b6d04d6080855d042d04060438533026a11dc051816d020259ac28d4135810e02142998e97026a051c24e834f256e0ce4321814d0d5a47aa0a6c015063e201486c90db0cc629ba0a3c0870db214cc31180851f421bfc083836f063e00544028ec0826b1b642998623256e04d4339833b0dfd01f6294807c826b021c23b81351c2a11b209ac6230a6602142378135002a051c8f58448828f051c3dd90de828f47ac40241358cd64f2c35787bb0892005440290de820f1bfc3398344820305b4a81825881bb1bdc33991b8810f02140438623042e502c12b8134810f188c29986d9010e1bfc19e92b6819b093476740878ce214cc12c8477274e434c45e40858c4614cc36c835101ba09bc04386ff02360214066828c810b0374311853306a21b6404386ff080e1e9c13781ed1f4207ac04280cd84a63a5a042c11b0ce60d4429e8623052215b404283571c1e11cc2378e971c2a131c40982bb029a16f418f84cf1c9a3ca40048e931e9e3c3c1658f5a810f14cc1a880dd04de1bac0668087020205bc0838f2f0c06051c422879a829b005401a814d09ae0cca0a6c035002a299c4119591029a36546cb8d711a56178430a81d8829b318c44f889917de5a8c62c41478db214cc1a881070dd60374066826f03da3cbc30180870ed6083a0a0c2251215041e06e85330dd603341a8826f010a094c052410186a237c43438cc9093503760f683510c4614cc36c851301ba040437f40dd86a219cc87b80dd215104060f681010aba3cba080c101087607b428983510c46041c8e9879b09a2094c09ac55d1d2d041e1a882950776021c12a8022820307b421d851306a2007400b82f51eda43dc06ed1b908ee48a2066c53306a209bc31186d91c7212e474b40c9850a273a060c219001102de3cf8d1a814f1104395862100ae3e7c4e889b7149e092c21690cd03e6266a04ec3ed1495020634981a080fb24c449d81f3123d01be30c824b05e2176202ecfa72a8d00ee60290aa806f08644f44033827e48ea014c0a105663c82004c0370012107487d4009806e1044019905100123f5c014803b0e8e030201dc03320a243fc256806f00123f5c00590fd076a00dc0148411220606d4860807d0fee0f6c223844b29d640a201bc0091fae00dc87d8245006e43ec004803b213a002c87e803320a201bc03e90ff1eea12b44ac815509a60174223844b205211fc22387251a0a02dc1b2405d80de00cc01b8f7520a243ec87f84ad12b200240aa811d19d6002c87e805d2202119c1da8fd700520f6c3fa87f3086618f42778173210d017601b90fb00123f5c019905100de133c264815521fe130c256841512b100de0048fd700fa440c040906d2e0e40a4064803320a2032c0048fd700de3abc3a29285259a3204a00818d210e43e48808dfd00ba00da040d19122060ef4019905100123f5c014803b213a002c87e807700de01f40c984cf0192097488086c9052e119c04090f9031e027464f90f11a3602c43ec409da1f244048d591052bb61c64382858d1a5602b44284081801200ec84e800b00fa37d49a39275265600de68d8adc8013484487f803b213a00cc828806f21f612b4004906d028246842b488fe801300cc82890ff21f612b400590fd076a00dc210803b213a01bc03e91030826483c814844b07b61fd43fc928500123a2c0409101210e065c71280510c461cac0c5894108c90256388960280bb01f4707803b213a002c775932b086e474476f8343073a1c3c13040518af611fa01dc095001643f405390fb00a2119c0c180770066414487f805d1fae027484380cd09de0374a49803a81bb002c87e8077014e43ec02884670306025402e81aa819b43fc00590fd00a2029c87d807708ce060c04a805d1fae0ed432e882927520b1c219409d819a13fc3d993fb2ccd025604a906d013a43c414b864d220a0aac87c819f1b49027603e829d053e43e46fa9104812b002c87e803320a2500c04a8fd7013a4b948144095a3621d2c04a80a721f601bc9ab9102814f029c908824f1fad032620c90fe814f43fc0288183006641442b5816100521534969921e80a3) (ReplayFast.packedGroup 6 0x10f403d921d036a14041408294836b1b6421e81b50503107c1c642778b2e21bc00c856e84e359045338d3923e2021a137c365038e0c9c0d68009215a425c7df90af204608cc2258aec84b7159c82441ad835a242a12cc71d0ca5095e7138e290dfd095675196bf29621302127c57129f109161fe8403008e1dd2100c521097e00d2077c3d701dd07b637087a50f8e19920f2c845094507661f280b480d3060c2358068838716144eb81f90bc64c1a0e0c2151fc623ba0ddc6fd09f104d609a843e8343149c0d04165882a0592028c0c500a106d636c848483574f7c14041a18c2e518a0c8c411090d06362c686970c5258bc0a0840d1251061e36c87952c6105a60148a1e813b09dc1878652810b0dfc1a885c70109007e39583530c525914b178187013a007c0c583ed08ee211436e816918dd007e526831b032211ec237801e813b18a4b178187013a062c23d814523225914b178a4d0c524ed4191867d296605a611a801705c20d4cae181691b720e6a04ed645149a0b8439583530c521a5c1f68477108a0a1c36e809d0646040ca5993b508be1a0c34286770522125c15c81691f0d062eb08961911b605fcae187e5107a0e1a0c3ca4d030e1e2c1914187949a061c18d8a58830f062c0c396ef2c8a18b40c695c306ae0e0452d418d83725b9a0c3c18b0d6e061c52a8191031a28ec4c9968b003e179ca85910c803f0b84b2281fb040e58bc395835329c611fc0fa81450572007c05282cf087e06e463795c30a7659ac6ef8a0a831b58bc52686b70c5211ec3db8477031a05fa0c8d62f0c5217ec1fb847f02fe1fa40c6c83d0fca486a0c5c6b703130c8c52640bf879202fa0c3d43922c6182206ac71d0dae03520c2c35105b612e20bfc35305c227520b0cb450f1e2d5a09ac0030889045e390939a822714dc64c40a7ad124864146402988e61a5c31080290bfe3a24012961a810b061c3294029a7a604d4239815d0c4211cca4d8135022e044c01480850e52058405381030ace3ec20b0c62108e6526c09a8117005202143948161014e040c2b3904a82c31ca42398029022e04d4310949b121602140998139014e040c82f415d94d6293c2168a34829b22ac4be4135826a021408b801506464aaa09ac01508fa04d49e68e54826b11cc02b81170bfa11e4089801308e6045c01480850e5204d40a68581123a1484274851716be32e20a6c0850e52029a09ac14d2a5611e4239805703d6045c014872918a2004c292815d0a2e04d4aee415d80261aec1d488770f7e53dc5998522829b1ca40148c510c4216340a0952d08e6015c23c9212826b23cc65c41178c42045c0a08479003604d20a0d6170b69045e23984790c421ca401480850b0214d423e81132c7205342d993d31a7e08240ae815102b2045c18f41358b1a103a08bd6451bea570a089c479005211cc04286210d2e1ca40c485b52a8e19f43428677008239d4053c5350b0100a609a8473014e00a423c8057242a103a053d3d30aae045c27d84790d2e18842398441026a00a42bb93cb02261ca4533955f13a2194c187814114d616240b0860d10aa47940538ac3116a17a488f40a78fa607ac053882082c327fc12589b6822f045c0a6c4791071045e23e8473026a155c23c8559088200a431086970e5216d418688970af205343299231022d053631085b52c06045a014c5590c421ca42c686b51de6190c0148652826b11f42ac8f2f08e6188434b87290aee0532089c16102fe061423c869708fa15dc71c8dfd03164e9c79784790c4204d4089418b8aee1a5c71c862124b20a0c089d58b0225061627d816082ff11cc2208dfd00f50586316862110e5054e4e7862f17f10536012883f245230620a0cc8d1a522d845e38adf01c716243f74089804a3062042c57b0c4211cca4d80850112038c310857d0d2e11cca4d80850dd202241ca805d08fa1ca432982832461021631086970e5215fc04280e32c6e194a08bc147026902260a081c10376188423986fd0e5211e4044805d022e194c1b38283026b21ec3d5411782824f4c31084730dfa11e404481c1037604d43ce847d00ba31e432680150c420c3408b8d1b155e2c741008431292600943d54141826a188423986fd0e5211e4044879d08fa017434b925d028206f41d18a4d2796194cb0a80a5057a346c76381230e264d241124141804a0d5402e87290dfa11e423e925d026a4f4c31086972a921dcc0e1814728e2064c1a68799002a050209ad3d307420c9c1d0805d0c4211cc37e872908f202240dd8143004a0ebc49791a510da051cb068190811332940444113881e4644064c58f0b710226a4d83c0810f2f545fc80c917cd021634b86210bfe1ca4239857d107d00f630f880a80170dc49cc400380061c8c042872b026a14cc38e8623002a021c00c811300161194325865125f20224022803d1f7a1ff4530403da3ba49f40a6400b80061ca438e8135010e006c00c87230e560054ac880850de200f4a398035042e14f46eb8d4305d21a1400581af101620ec8f28899100a0bec0b08a6f289e2ee2089c0a1013e3a5a005c6232a5a002c2dc4087826a02140018087022500f601e80030a6604d424787930de2021431183a502fe006400d84c500861a141f98dd71a8500f600181350f260214395872302fe00f4a89815282ff04d40428623010e))) (q (ReplayFast.packedGroup 6 0x5d40b9801701a901ce1938103038e06b412d40718d2237a200fc0830836020c00f8073002601c4a4588de80e7007c04180730026562c05c407383d6007c0418073012207ac039801f010600a40b388c1016a23b48b5840b11d101ce00f88b1010601cc04688ce80e7020c35b807300ea23241188335119902d6041869d016902e635e869f118102d604180130d790246b778167118102360099330803f22c400f88bf00e302b4041401f811a02d400f80910006020c02b80290c4201c413f817e80e31a5c310872b26be01dc038857280ef142410b40718c42020c009872b0d2e4d7c03b80710a1a40e2048c0830006004c02b807300e211ec0a294eb02de408200fc877103e1a5c310872b26be148401480b5003e031c041834f0db602443d3805703d602e2063c07300ee235428285410a7a53bc46b40b9903e1efc039807729ee2374a518506812321dc05a86970c421cac9af8029103e1efc048853b1152535439586970c424d7c22f8e10816b020c310872b016a02e4063814700ad031e39586970c424d7c04180b5002601dc038845f207102e6041801300ee01d488f40b5879a04d2046c8ad10ee1f54046409180e601dc4698ee311a90236a2188a4810723143918861118901b689d90af071644a2023c2ad05cd010622b809080471a642728f5280430c7c01080670082008a010c067230e00848e0801514c228d41ea815d228901061de95348047019c2468f750046010c18f8f7500ce5a5c980961902462d640338f75091a056402083bd0b99010e27884d480473e3400e93011166019c23f402180d6287a00ed44b091a1acc36b8025003a005439088af00421a64191806c8043011c041401d8086008c00e83e51af6008417186b3004a123405a811f011a5afc3778757014902d6359848d09aa1584797408d804a047c052837904a60352010c0430042008c00e808d07ca1b5c033848d016a0ef4ab9840102da103a05ac48d0086008c00e8021011a009425f85490df20a54b1d820e811b0094246801b2d7e056c37c946c808f1acc012872129de156c2b0875705b2254c0df81168043010c011801d0042006c023815a8043010c011801d07ca513200ec6b30dae019c2468019003a0084ab182f30b9a023439885310549008e02186b30dae00942468699016a008c00c80c70cf1008e04180b900460f9407d854f1ee903ee1f281d90d661b5c34c8c71008e380476c949681731acc36b848d0d32079c13086ef097e31c47d74023816a1acc36b8067004a123434c888d0522077c3c180231eea4f1c02688010b5e0c7c09e952705ed02d631580b4804703f435986d7091a1a640ef820f0d32123407d86b30dae077c07e802281071acc36b8067004a123434c8721115e098405a91b701062234b6281df017203f407d8023095d02e63c186990d661b5c7ba804d100216bc09e81dd05420542041c6d7004a1c8445780b501060b7c05c873f1ee902d635986d700ce123434c86f90c525afc40084be81071b5c0128721115e02d4359848d0d321aac60c828d0106077c2688023023a03ec0a840238d32008c17b8f3b2b2904ae012862505c253742e540438646010a06ad57908a60d22021c6d7004a010c39088af0d66123434c806d8e1a098431282e10d564aaa021d31900ce009419281c70086584c09580d50c4a1c7403696cb01b246fc7fe814c8257005c036c0250c4a1c74b65854702f1010e98c81ad038e0c94246955300da04ac00c80250092010c728859d03130094312947e82570c2c8df815d215d01b634c95532632019c012806d018f14e4449406d835a071c19291bf029a42bc384806d272a13d2033c40b018e0704033818881ff4e1c14a40c7804a06d42ef81c1018e0fbc07f801514c103fe70181c1015a06c469c80c707de00943128067064a52bc1f883e1036a123434c81c7035a42c407f86ef097a412410a803b0d6646fc130814d0c6a04ac0ef88c320ce03840114215835a071c69c8625004a55cc10a86b304ee52da10ac325068e419c095896512aa25144bb897f0c360a4a07fc067064a3a5405680c707de009431294af07e20f840da8e030d323dac37f80ff0e3a036421e90af007655dc44082d12b7500ee1bf803a836302b406380250c4a019c19283f107c214c47c696cb0e3a06c40e380ff035a09542ae80db05f2463401d41c180ce43bc3578318818f019c0638f75009203fc06b82a9038239cc377831d064a4f7c0e391871c06110c0a68c030429070687781c100ce39cc191847b0e0d07061708f75230e019c063836b009239cc37793df1c06071c18e8325055203fc22180d7042a053619281c7002a05340d690ae818f39cc3778067045a0c74033840b1ce61be47018f75038202e4446916327be08b48c382a9088602e413780c711c908b617081c1804a39cc37c8e031eea1bbc033840b051a0a548b180b50a02144404f924d038208b48778323038108b618e832480cf00942468d19050239cc7ba86f900ce10240ad86c3045a36f4702422d9b7a0a52033c40b08120a047ba80eb1ce61bbc8c393df1c061084063864d2c8a218416d8015063e08b4533815b0bf6019c1a594af105609c4602837f010e12c414c42838c4a0b843cb42819c060fbc2468d191b3906d67018025091a1b9433a867d0d021b6437388a71ce6) (q (ReplayFast.packedGroup 6 0xba019d62f0c4207a4b5a802f85b6194a013c0ad149100461058364800f004402280270c9a01542338263000e44c40178033206e02ec0208df520be454402390b9001a447413280e721c9011e23380970132026c60a8133051642543a2874b0fba1e2475381b70652150c1b4404184c600cc60590368067098c136826721ca3c3488e402f96fe582a006c19318f1001e04c80071f2e3cdc1218f5304c646fc0068deb1c1609b40198f0d1d9d001e00380692995001ea65845504c6003400385d7008e1a1c020802e808f174c2eb800709961a22017d71d219d009e23580450a7a119c6ed8f9904c600346f58027078a4564892903f04ce44dc8a7802f082e4582017c64f000e0e0c21f83a708de00bc4c540278a7a11ac2338ddb1f32025c1318007237e532c01380030d6a125412f40279bd6098c00683c5237e532c265915d070614642238471033240fc9d38027207e456489b809122c10116235908108ce41f4131864d009e41ca020c2b92db1004602280110712001c233846b0136098c29e807122be453c1e280792356132c023906300fe010481f80051b9e42f203fc00707120f148ae91ab0996011c83190e9011a01fc06f9294811b098c892826b001a40fa03fc4cb23563e6400381e700fe17543a89333250e42f489b838b22a901fe87485bd221e074410f92710e8a0a2c3a890bc808f3e6413180d72d7237bc023903e80f311ac8a7846722be0e24131807901ae04fcb5c903f2692011e874826d04d644dc023912480f311ac233915f229e0e24131906300f2010481f8005217a03140a1819308f2072a03cc46b012e104420e9159005a017c3a6884d22c243a42d080130bed01c6022846b2101011623382630c9a0114839907d009f013c838826704ca406c020906a808b1934233807104c6452402796252be60106022804080e31934008800708ce01c48988079223a0ae403f80c5017642e481b838b000a45443c8905e80ff37d412e957122a101e67c1838904c6099c132903721ca02eca7f8df508c245441c590b90286064c63f8ca080e3098c006807900e240ba002c133000901c689a8deb225e105c748874d109a004c03894ca80f3098c03c800d1bd6532c81e9035002601fa03cc263009e099c046403380f2433c133911b230e3acc3a282cd01560c0c06b8032815713bc401908b2c2604940a18005214502467278eb2811b448c6f594cb0026446c03fc4171d661d3442680718bea16f4034c46f22b9013e1e2843f22fe000c8df403d8b7a004c2fa40118712098c1648011007a193486a9135047610ac87a403d88d644dc017c46b24b2458411d8f03221d004602a846b03d60904008913924b23c0c19b40118c9a090489a4005800a0244034818305161d2c3c49665244600bc3a4838904c6225414b82c5018d0016002828b0e8e1d4cb63818301561d2c3c481b300fe14ac911802f0e92004404880690aca111cb3287670e8a013c233875501f202d420887c5226d004600f800500d2060c055828b0e961e240d987470ea601fc29596652d8e1d34426878d0ece1d149389223005e1d24968803d01e603e4008800f01960344067869100e209d42d5852d0e82212c42b844b040602e40468267058a183c3ec854301aa0c5418886a7043d0356938821d01a902e60c1874924e21f74976804f1d1a45e473b854301720d6412587e301ab03540768d750bee1742076c6570d3e17dc2e740d58be6162ca2a86a9230102e6151825106da4c84305821f0cae0c5a01ec18301560a2c3a587890366024400280690e8e1d4c03f852b2cca5b1c3b387f70e8a1f74911802f0e920e24968804f0d2600f441391e5100e02d404680d5017209ac1518e770e3e53dc2a1836c81731a4c1e9917903de02e206ac52b04c63e940868297018f0b9c89b40b98172004407683de8173007c05c80f4816b007c3498827100e00f48f280ab005e09b416280b505f6043407682ef089a02e61e8872e8123007c002818301560a2c3a5878903661d1c3a9807f0a56111cb3296c70ece1d14911802f0e92013c0d38091058609b41339435058a1f64086853f096602d43aa8263131602e48718f0d182102e615f80b92996425205cc19b111502d607a80f9019e1a4c992803c812300bc0c1874905161d1c3b3875300fe5b1c055874b0f1206cc2958005011a19340c180ab05161d2c3c487470ea601fc2239665005e1d2496881a7012202e423380b481730d5c0278e771821024614587470ea601fc223874b0f1259940558745009e0244153810d016b532c898409185161d2c3c496652446098c8ee90f4800b01a40c1828b0e961e24b328745005e1d241c4922301223a34002864d1e71001636886d525da098c7a280471e4a09ac1518edd04a200140eb8f0681231b4c259806905161d2c3c496652446098c048826d04ce3b4478e8f0d03b639fc8e58f708123060c055828b0e961e24911802f0e920e3c3f687cd0fd61eb403487470ea65994b638745039a49c41c480910766198432a86d30d9e0c543f182731cd2026c2a8409181223ce41318f9a81233b9c3268f0680d3007c0c180ab05161d2c3c481b30e8e1d4c03f852b2d8e1d9c3a281cd005e1d24968804f08d601a444a82ab011a1b3c3698550811b0e3c3f8835f00e203e201fc0ff007d020e299875880eb) (ReplayFast.packedGroup 6 0xbc02280712b860ddc9e68e9708fa29ec1b2407180221894017872103a61e82022c72106e659e408b804518f1004605580ad139601c40568083075a05c403c86bf10f2381c2488011015a1a346268aa3017101e605683ad1392286403c40838d6e1b5c32d86b3091a026c1b2918f2a9d01e65bd8c530d7621dc3df95ae80e33adc31187af06e6191c1b2809324d20d4c31282e129ba4f32036c7210e2a11dc9e640118ab606740088079015a01b4038801306ca07ac71f89e280f31c8403c407180220674390807100f314cc32c86710cd6146438b93cd28c24762038c0ad00da06745cb86a1106613cc4e48331002610e46bd8bdc802301b400893590a6618ec9a5406d8d2e06740f1855b116e026402b937303ba1ee202ecbf9171e365cafc8cc080a3088493b81868037006c90a963b108a58e201dc017002900ce31480172c5e01dc019803b00a20c7c1bf86b30ec203540cd802f1cbe007438e86d700ba1a5c1e3840f028a108424c80e90bda040a028c31f0456002400a8a67004a3c7c602914100da17148a196b51e5e0a3489381eb0472014202ed62f0d0e19ec17b80e109a900ee00b831f002a00cc03b962f0c521a5c2c6952d2b164d6435a814103d60dfc60283bf227e31c43cd84890932039406d80e105d24a5428f908d20ae41d489d84ff14262f9c97f87c0806701dcb1780170c521a5c01d803300ba028c0d1855d293a01ec9008015180a0c7c1138009228201b42c68141091101b62708a670b8a450a02ec033007600a402e85630db201c202ec05d2402005c0364033804a01dc00b86290e3a00bc01985610f760df436287af1e5e01b4146403b810601dc01d80850c5200bc342969100f200742b08e97012d0216314868503ba16d2041c68524225a4203cc629005e1c7400b93dd028a222c00a831f01b6065c03c403b802e480418f803b0d0a5a4403b962f01060bdc08e80db0179020e0a28421023a036c0aa403b8106005c19380770052071c00a81ad0075020e33d8017063101deb178077031a08aa03bc05d0c52063403b80a10146094c0c280830b1e079476196908107081c00b8015009e0d4436d86290d2e55cc3cd957905f2021406f80d90e4618c4a75831f08de375403c4077809e06343148077013a1c8c0414077840e013c1a8962f002e18a434b86a500ee1a1417a963b03ca5a440a28db480ef1a94342867b0ee101465578a9d15a256ac58f404f805218a434b871d005e00e403b804f0d0a19dc045871706f60142045c3510d2e00e4314802f005243dc028ce970115013e03b8017002a18a4017871d00525a443dd859d0d8a527404a85f90c8250cc4458f2f24223a5c05b8051009d025638e86b30b3a18a4b1781412d220d4436d86970e2e03547978771078602ec19f829080ef1a5c01c871d00ee02cc34b80390e3a1a1433b80952152142c38b40958c5219dc05a858d0b1e1a0c1bd80951e5e181c0b7879b03f502d638e865302421c52059c82f0f720d04965408b803a14ea036d43900d9020e00b806d863e00543da8008809f2b4427a806c80333064b5a8019011603fa00bc0832c8a0ae402782e10e560d4c314869703f609fc16786ff002e116474b952d09c1005e31480832c8a005cb1780290196062a04fd20f1c21020e00b862906a60b84148872b00521a5c059817e802f11ec23781f5009e59140a2801708f6020c170872b06a618a415c846f00521a5c04582cf0dfe14ecaeb864881070b8439583530c521a5c36c80830dfe027c40e80cf08f6222cb17964518320dc4aff80b4819f1cac314869706a61b64041802902fe5914067958b0169033eb228205016a032e0c695fe816b013cb01809f8e560d4c36c8697010600a404f9611013e1cac1a986d90d2e020cae180292c321e8204fc72b06a61b6434b80830506570c23d879d2c8a0ae44ba92632ca1013e395809f105e0dd41bb8373009d027e2e5809f003a00a405a86972cc23a5c29d40b387da1e12048d4a1289e11ac1ae82eb0fe21f1c3a0838f072253dc8eb80b30306024205cc6d31c8900de38e8073002a1acc3dd86c7133601cc00a86b30e3a1eec36380cb2dde299c01b800880eb005418f8a6709620024429816104322e7460f8703181901ce03996ef0b9611ec8c74073819e5bbc31086970b7616cc90a86830cee02e403a80730822103a03ac71d0146027cb1181d30b96397c00a87bb0d8e01e2039c6210b7616cc34b86830cee02e406780c90e3a00a406a80a100e618842d9867701aa5bbc38e807523c211ec329898b0c5a288451189ef1382038c4d34073802a1eec36380730f42056206ac71d014a3c9c32982b10e29033e31086b324221b5c34b85bb0b661a0cb5540cb8c42180438e96ef0451032631080cf01960fa406440cbadde032c20740cf891a1acc36b869703be3b1c05c82111ee9032e24686b30d2e3dec05c8492818f00a41cf40b980921b5caad40b586ea191471040ab88e6024a04dc69903be56f410684c280eb1c84359834f29de38341b9819d0eae15840b98f9500e902660ce8764812f475469f82f6803f007c0af4091803e4e2a046c01f280d01fe00f82d480f346f40a7890a80e312540b64069869e5c741a24055872e4d62027c5cb025602ec9348188808f137c0774045adc2045a020c61905da2192017c71d0c8a)))) (q (q (ReplayFast.packedGroup 6 0x9347cb401f84d20012007c0070dea1bdc37586f3001e004c07b400f800a1a640a58102800f001c006c4210009001e7ac806b000e3d342098f52800f001434b86992ded0016015800f000a001c37586950d321bcc3298dd908f211ec0068e0f1ba636bc6e480311b7602641848278801f0014003841100561bac379800d08f6107432980231c1e003c7af8f311ca602c400f813127fe018c77a874d057a1cf475d88891d39003e01586f30dd6194c0178f41001e090411d8ebd08563b92007c00d000e1074011802b005e3924098800508f61bcc37586531c1e3cb4016841100c21d14942927100623b94087800f023100be0168005000e11ec01586f30dd6194c70784110162007c017805e803f090c00f402f8e9a0034003841d004600bc018c02b0de61bac5bf8652805f1cf40168005005e390c7788131053a222402d81e11d0d00be39e80b105360b5c1c4802f024a04c466e8e4c805f1cf4058829b05ae0e24002802f11124ffc7128e3a805f1a5418f8f48804700ac37986eb0ca6001c23d80051eee3cdc72b8f971d6602c4121874d1c1e1cf47b2829d11120b5c75283891d76219c15e812527fe3bea006c4cf0009001e003806b009601ac0068dcd013a3762006c0070d2e1a6412680911b59001e6e9800500561a5c34c80071e6e3ddc1fe922d077a133c2238e0b076e532472b8e2f004602d4767400780ba01aa002c00701560014239806b0d2e1a641fe800c800b02ac003806b000a0036043807c800b00f40068007015600ac34b86f70d320ff422e83bd088e0edca64802f00460e4c04a8e0b1c5e00c400282970b523a9201ec00700d602ac0158f3708323d02011c243047a3b5a00fc237047a3c042158ed6801b3e4c003806b015610647ce40078cd619c426a802b0de61bac329841d08f211ec01180ab1bea001c79e8f791f3a3da40588243053a3acc3a6873d05ae22241c48ea902865a32003c0ab004611ec23c802b0de61bac32980a90cd61c5c00396631d31001e055802308f611e401586f30dd6194c054810b0822063c047802d001a3cdc7cb80b104860a749d18007003d003623c847b00460034b318eac801b02ac016802b0de61bac329841d08de11e423d8411004619cc34a8699007a3a3c0a18193001a38ac17e809703964e147858ee50902144404c809b1b3100f6016818f021602c4121829d1d66007c3a6884d007a02bc12680a2815f1a5c34a869905fa20c42a183d90bed023e20e802b0ce61a5434c8f311eee3a740a18193001a38ac0e582fd270a3c5477a83890902023a054c41d082200ac05780a92e0a3cc47bb8243027237d40318f5f2d321d32054c02b0c7e3cdc7cb82431d6637d43a696991ec9008e055802b0dd61bcc05b8f2901523a4c011847b1ea610747a686531eb20594121874d1bea1cf44448f48804701ac05480ab0dea1a5c37586950d323d4c2c0841500463d340488158815302ac05b80a91ea602cc035804b8832012a059c193018a11e40e5813b110502a605980a908f200ac2cd80c50dee1bac1d5819f038902ce34b86950d3201ac054802308e60ff40598f5281531bd437b86eb0de602a413d825680b702c402d40b78cd619c426a40b584da04a2059c4151e9902ae335867109aa02ac6e9802b1b821bdc34a86990de609346d680d7020a48ec6d482951b6e09b4496819108f201aa055cdc5027e5c9a054c02b027e04ec2cd40a38146052409f8e3a8147386c0a18e16813b104c20b8dd2812b01ac34c81f128b5012e37a86f70dd61bcc0358087012a012c12680f6813700ac05880a91bf50266015823b0472370204bc02b0d2e1a5434c8f311c4612b409b8969015a242a04ac6970d3210746074087883210547be407d9eee017620b8f9680571a5c08d820b0d2a00ac7ac8ec100262012015c07d05ca0b7401580a50d2a1a641919701081601ac02e801303e23e5a02ec06b0d2e046c105866f0cd61a5434c880500ba19342ee9333060a1cec6db84171d9101f608d88710d2a0c7c34b820b1d82201427b810100e2574c06e835d1e9101d606181c880bb1a5c34a88148057069408d943d00561a5434b820b0d320c8c6e28ec100122014080807d046602b457885eb153100aea1e811b0d2e1a5434c812500ba0e2416e82e50b96082c03a806b089237640fb8ed70056201406e80ad1eb22bc494b84dd1d5a06043a4407580ba50f434b811b04161a54326846f0126299c4028eb51dae171476d405da87a046c37a866b0dee19b437586950d321bcc32680b5012a11e401a805d05620ab4083801500ea1c0202ec6950d3200d423786970cd619cc37b868b0ce2222c2d4811f02a21354075853d0aba43dc00a81af14ce301404395a700b9025634b869508923772048c04b181d023641d86e111320242045c68f0dc21f1c41d88990f961a8c2c2941529424c0c1ae9601168e12d406886390c6e049c046406ba402289403580ad02d101ae0358a1f0116289400989d90d421af443b87bf006a270440b95332785022e0458a25002615544ec86a111a21af443b87bf134e18644e795591315022e0358033143d021605680350351020e05689ca80e30054008c071002e004203cc9cf0c3229c400989cf139a04bc59040738c3255844e7407180e6004631d8010805f5324122401180220d4c31282e12c8a) (q (ReplayFast.packedGroup 6 0xb8402283530e5616dc086801d021e54ec23f410f800a486c5d2847f115e0444936929f241e21a2086c2232b860d4c395832302920434457867f1ba1043611195c3008a0c8c0df847e808b11bcb22840b06a60b84312847b046a570c355801904a60114187410b8066004c00385391ce6000c06c8e0300d60f3c11f81078bde030a003c00714c1041600387b48203001c9c840fd800e242a07dc007035903e6003815281ef001c3ff40f5800e299a079c007100903c6003882a81df001c3ed40ed800e1ea2074c007035d039e003863281cb001c0ea40e1800e159a06fc0072b210376003955e81b7001c69c40d9800e54f206ac0072a4503460038c3c819f001c5b540cd800e2f52065c0071999030e003899a817b001c51a40b9800e296205bc007136d02d60038bb88167001c5d640b1800e2e72057c007183d02b60038b0a8157001c58f40a9800e354a051c00718d502860038c9c813b001c606409b800e2fe204cc0071425025e00389fe812b001c5614093800e29ba048c00715d9023e0038b34810b001c5424071800e2742034c0071539019600389e880af001c57b403f800e290a00ac007002e20aa009c00714d500469078783007d001e009801100ce001c00980111c06015c1f78f7507de4ed4024865e8027004c20580108027024403880692c82023c01a8015000e004c04280170126019404a86190e85025601a96412a56004c04a8c9b0e85025600988d11aa2187c9608c3a80cb59040098065171a2d0c9608b4e80cb169443e884b006a025403288c716d902565a988f51671024e4d99641006a004c3a184ab123101a60038077002a001c310801101221cac02b814700d20dbc1b8888a811f00a4003c071000e02b45314007800e02b452f400780264cc443e884b010a02b400389e311ea102c52e4085812e024c04280770129021604a8099010a0264047809b013a138c0358e03131d027642e808e8137023c34e86cf0026266425289808133023c2b284b71302263430f8013197102560568995012a004204bc0711339025604b8983130e004c36088770f7e02543e94097811e138c273806b11de17ec04784d9131d02560f5878100ad023e0478093815a2652048c46f0021023e0148992811b1db4004806b0be217a4533808b863e163400b94f30c425c744b640878c461cac017408580060012041c6f912650006000876a80fb000438d4079800217fa01cc001007101ce000821a80c7000435c40618002598202fc0010eb50176000859480b70004b6b404b8002579a01ec001279500ee00081de806300042bf402f80021bfa016c77d2b1a0402015c001023a134c8ff401b9b261804b448227041202841a98c188023001c35b806b0052004403881f1006a004c01986c110fa212c00d858d005a273c5fb94550c3200aa016c01303e21b0443e884b10ee1efc01a801300e22284a2a802d01e2279a016c619005a2602013c5330009006e00386b70066004c008806b005207c4310801b2b1654b4763804d2e3a0f3c01780270d8100be000850e8037001c35b803300260044038806b005207c4310952b0d7621f4425801b0b7207ac01789cf139a260c4e988f5137500be0f8801300e254ac35d88770f7e00bca7b8984805f07c400980712a561aec43e884b005e07c400980712a561aec43b87bf006a556455c87430c32279a017c9b5005b26e44d988f5134100ae35b8033139e2cc403c402790ee20343df887903e21a34002940d147602e4013802b0c3201cc4e782eb1889006e1e7806b000e00a400881f1002601c4a9586bb10ee20343df86b7006618842f28141003607ac76383ff005e0014a068a3b10ba00b2017c0030a6612542288ef6805b01c45f194f7189100ae038885d16ed009e002807110ba2c0a008c0070022188455a80271826004c063875d12d9009e00380238c4258ec20740118076001e00a80ad0022009c00380230a66020c7b580eb27aa278a008c027000e02b4041806b09c63e34075801302c609f2003c027000e008c1838ae9002202b400183b908e60212013c06b002202b4013802d14c607c4015885d000900b62398022804f008c23980230a72020c0358f6b015a199ca9d80eb015a00449ea8c612aca301a011c093000f020c056806b0046009c1b281eb005a138c0038c52805b02b41b281eb2986278a015c0ad14a5009e00880ad0046020c03580270a7200b4630802b162900b6035802d0046009c01785b7000900be271885c805b01ac0418023004e14e40568b0518a600ae2f88a02804f02b452981f1002202b45318f4710fe20dc43a916f0c560d4c4f180270e6e0012013c0010db214cc79f4023815a00445318083002602b44f18a5f05d64cc443b887522de113c00087d50d3a1cb41a9868d0c56003448289f9000a4bf477083632d7a181427e400f8d9e1a4c007401f87ae01aa002d2010009003e045808c800b001400a8a4e801b00040894005a1de293c01390ef149e271c002836503d6277c003c0131c7d00160088a510d3a1b3c4e38017005211bc0358013000a004c2538c4b167e313c2718574800b38fc4d681f313210006006800500561bdc379800702f60002003c95d00090006002920f000a001c00f814b001e008c0008963019900060158e1f1c4609b400040238d2a26da007c013001e) (ReplayFast.packedGroup 6 0xb600b88390059009624686b512da012c012402d897a1be42d94017a40212347018067001200b430883ef1ef65c0cb2684930c42590c10080eb0dde1bf40e785830b1e16440f58049028e03d406e80df008a06acabc8017009d011606b83e2805b102c900800901ea380c03380e5000e03cc0018053009a1b3c02288490059014e07980070b0a380c072800900d2026c2f185be809f004c058808f013602cc07c806e809b028c0e180aa802f1a4c00b8e62808f11e48e690ef018600a4005800701e602dc30e803908e603b42d688470f8e0194a7b80708043093c032401d803a008200cc41d0031011634781ec8083001c0fc807080330064003803b8072030a00cc0c300520064b2183f52c22562c9089217011a08e42a98d1b0ef2022a00cd20101ea00ec90080f507de006201dc0c30bd201aa01cc5ef00d500de2778562800b14c40024031a56e158a00ac01501b9000e0018473000614bc0774003806e036406a80350026123c7c080eb00621b7c0018c13012e22ec07a842529e221548f2932300e100de06a80d90006001c06a8035012e030c0388e0300d617bc567801280630024049400d87aa01aa004c00d001100be90080328033006400340119fde030a006c59d001a1accae2400d8022003438e888b1d2e01ac0178625009e00e46d2847f0ca602ec3169655010609240f5944b01ea004c00385e1105900be38e93dd001a222c0358e97002203d4009803701aa001c2f080f327f90026a258008804b00ec17b401785da0bac04e400980221c7400496811b623a7a004c01700160c7c0088105001100662f180c2802f01c400880f50026162400b80251c060324224800701ee03a49838018804b1a4c00880f50b12003438e80350d66009404a80410109009635980b7002203d400b8619004a027438180e3015e18b40364025802203d40e18037000d005e00880f50e3a005c06680910142034401280c1063e002c06795590f7a1f246b6835700261acc98480e2804b004439c4017802e00cc01b4017802203d400394af0c36005c079800b004a030c0fc80b1016602d436a8834802f001c30d801101ea52bc00680170f86479442191bb0bc602b404a852b0229005e003861b002203d42c2800d002e272403480b30a56178c1904017800e00bc4eb8016805f001c30d801101ea161401785a71086003405680950a565102017c01101ea178c0174019803200be3e9809480334bc400bc7d301390046a25869b0e3a190400b969b01e6082c3d7801900aa191c445837300221ac49ac800d0dae213c37d824700e6004c109966d076201f41ad83230d621b5c20684c900b6017475f8faf0202438200cc71d0c82005cb4d80190c4a194a012c00d01a9006600b86b10f5e015410580190f4603cc012888b2b8a0aec15b912d2196004c042824b0129009600c806b0f4603cc003820b020e437a00cd44b063d005e3d78dfd26b100463d780110562015474b40118c46190412c400d88e6512c05e944b09e60014009842d2896004c014800708f2572c55d806b001a03d431685e1065d0036009806b0b3213cc55d95cb2632001431680f50bc2003423980e70b9203340fe80ce801b01acae580f50bc213cc00293190aae39542cc8625004a003402f81770882039c1fe87ce801b0044006810b0022002c03b802080230d44312801100320a341618017001a0d5c009807701e200ba00cc1eb002e004c03b8007017a1b8c01f401788de01ac0068016802300340098011000600140858077000e00fc241803100d6006437680b8806311bc008c07701e200441618013001a0d5c017c00b0da252bc06a91850131006608380068023004c1a18249001a004403b80070032001406a836128b218b4212884f256d00660088077000e0034009824909de036cb8680bc80230034008806b002f000c00280d900261b4403b810b000e52bc30a880b101e02e400395a5007d0046237801300ee001c2c38615295e0d0c15b8249001a035400988111ede18b4427847b2cd605ac002842d01790036006835100c62074779400d802218941a88079000a00a400386db0bbe018c394800d00160dec1178249002611e4076884f0c5a543c42c8857101222740d080cb01a25284054401186a21b6c2ef8729001a00440058017033e0c7c014847901da0ff4470914701fa5c4441281030511005e00b835100c620740058384802f0dec7974011832a005c00c800b24c2004403a4019802e06540059232802f005c31280c508e64d1c0444017832a002c90140118c4a0d44018400b8c4a0d4c00882e10e56591423994e508fa0ae405281bd00160062008c01d002e011400880ed000e189400980150b0e59140bf847f0c5a092405d860d0e663842008c62506a6011400882e1005e011c23b829101fe122cae181b918f25912017c3530e56189422b845f00c200bc36c811100f600145d2886880230d4c00b86250022027a023c01d008a01ac00b800706a61cac31280fd09ca02fc3bf802f01c2040c7d9805900d2015c02383d703d64174708846307f900762db8353003a177c009804509521e54002835305c20e24312826324da029c907844504421de43b6877b07320a6c029842f257e05f403f401d86a60b8400b872b0c4a007405d80c51c2203fc3ef87d1094601340ad8322803b))) (q (ReplayFast.packedGroup 4 0x240074005800a001c30a8012800b00bc0024011812e034c061400f8066001c009861500e201940018099001e024a006c017001a0054038800900ca037c008401780e200340328005069e1b6c04380270da6004600180b70102030a006c065001201c417580b70132024c1ae895b018500160098619016d00069008001000e005c01d80052402000c000800727b20f3c11f8012800b48040008005000e005c05e80b7001a008403840058002480400e400180023dd41fd800900024f0c980801724023dac0028011018e006c35a8019006e065cb024019802e0004310963b1ed60064373848d0056135200dc01700450066ac5840e80231bbc31080190036562c84283230f3e004200cc3250031006e06380fd00160c8c37e82251d8e048c15a81ba80034804246802d009a000401484bf0646006400585fc8033071c07d8019216500060148009009a00b473985b103fe012400b9201091a000401e801b018e030c0128d1b2c3204fc084879d0062010a012c017000207fc0168e73009a16c401e85af018e0fa40288025081d00060008017023e07fc900831f0e6a0114026802d1ce60fa4024848d00550006900831f00520024026802d1ce60fa40ff8017091a010c0258ed92bb2061c000404d802e04b2025d7132686055a022d25b030d) (q (ReplayFast.packedGroup 1 0x2c0068035000a1c7c04b4003818600a4020803f00e2001401480070012011c23c80030072007c17f40098132003c03880b70012024c0068010801f) (ReplayFast.packedGroup 0 0x4804000807101860024005800303e602da001c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39751 : (runProg 6 (evenMask 217) (s39751,get4 s39751 0) p39751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h78 h84 h90 h91 h99 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z6886,(R u1 Z4 1)⟩,⟨Z887,(R (R Z4978 u14 14) u78 78),Z887,Z887⟩,⟨Z1761,(R Z5421 u91 91),Z1761,Z1761⟩,⟨Z2729,Z6066,Z2729,Z2729⟩⟩,⟨⟨Z270,Z3864,(R Z7289 u108 108),Z270⟩,⟨Z1110,(R Z5067 u84 84),Z1110,Z1110⟩,⟨Z2083,Z5521,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6292,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4743 u14 14) u78 78),(R Z7594 u28 28),(R Z488 u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5170 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,Z5667,Z2313,Z2313⟩,⟨Z3211,(R Z6442 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u91 91),Z5297,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2503 u108 108),Z5841,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3447,Z6628,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z6930 u116 116),(R u65 Z33 65)⟩,⟨Z941,(R (R Z4997 u14 14) u78 78),Z941,Z941⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z5442 u91 91),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6120,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3886,(R Z7421 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,Z5543,Z2138,Z2138⟩,⟨(R u57 Z3022 57),Z6326,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4763 u84 84),(R Z7682 u108 108),(R u107 Z532 107)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5193 u90 90) u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2348,Z5696,Z2348,Z2348⟩,⟨(R u126 Z3294 126),Z6484,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4922 u14 14) u78 78) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1644,(R Z5327 u90 90),Z1644,Z1644⟩,⟨Z2576,Z5906,Z2576,Z2576⟩,⟨Z3517,Z6708,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,Z7038,(R u65 Z65 65)⟩,⟨Z986,(R (R (R Z5017 u14 14) u78 78) u117 117),Z986,Z986⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5467 u91 91),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u120 Z2856 120),Z6180,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4103 u14 14) u78 78),(R Z7491 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1177,(R Z5110 u84 84),Z1177,Z1177⟩,⟨(R Z2185 u108 108),Z5586,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6362 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z577,(R Z4800 u91 91),(R (R Z7739 u28 28) u116 116),Z577⟩,⟨Z1485,(R Z5216 u91 91),Z1485,Z1485⟩,⟨Z2404,Z5736,Z2404,Z2404⟩,⟨Z3339,(R Z6526 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z803,(R (R (R Z4940 u14 14) u78 78) u90 90),Z803,Z803⟩,⟨(R u65 Z1694 65),(R Z5356 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2617,Z5986,Z2617,Z2617⟩,⟨Z3566,(R Z6789 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z165,Z3823,(R (R Z7168 u108 108) u116 116),Z165⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5045 u14 14) u78 78),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z1966 104),(R Z5498 u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2944 57),Z6232,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4369,(R Z7530 u28 28),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R Z5138 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2258,Z5636,Z2258,Z2258⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6402,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4848,(R (R Z7851 u108 108) u116 116),(R Z620 u14 14)⟩,⟨Z1564,Z5256,Z1564,Z1564⟩,⟨(R u107 Z2446 107),Z5773,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3386,Z6572,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5380 u90 90),Z1740,Z1740⟩,⟨Z2669,Z6030,Z2669,Z2669⟩,⟨Z3609,(R Z6825 u108 108),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3677,Z6890,(R u1 Z10 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4983 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5426 u91 91),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2738,Z6080,Z2738,Z2738⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3874,(R Z7328 u108 108),(R (R Z294 u69 69) u78 78)⟩,⟨Z1119,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z5526,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2964 121),Z6300,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4747 u14 14) u78 78) u117 117),Z7620,(R (R Z492 u78 78) u90 90)⟩,⟨Z1358,(R (R Z5174 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2323,Z5680,Z2323,Z2323⟩,⟨(R Z3233 u64 64),Z6448,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5303 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z5852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,Z6664,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R Z6961 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5002 u14 14) u78 78),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1876,(R Z5447 u91 91),Z1876,Z1876⟩,⟨(R u126 Z2816 126),(R Z6132 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4063 u14 14) u78 78) u91 91),(R Z7442 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2147,Z5559,Z2147,Z2147⟩,⟨(R Z3043 u43 43),Z6338,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨Z548,Z4772,(R Z7691 u28 28),Z548⟩,⟨Z1447,(R Z5197 u90 90),Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R Z5703 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6494 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z768,(R (R Z4926 u14 14) u78 78),Z768,Z768⟩,⟨Z1652,(R Z5334 u90 90),Z1652,Z1652⟩,⟨Z2584,Z5954,Z2584,Z2584⟩,⟨Z3524,(R Z6727 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R Z7072 u28 28),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5030 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1930,(R Z5472 u91 91),Z1930,Z1930⟩,⟨(R (R Z2877 u103 103) u117 117),Z6190,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨Z387,(R (R Z4127 u84 84) u90 90),Z7500,Z387⟩,⟨Z1193,(R Z5119 u84 84),Z1193,Z1193⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5597,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6370,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z584,Z4813,(R (R Z7755 u28 28) u108 108),Z584⟩,⟨Z1497,Z5224,Z1497,Z1497⟩,⟨(R Z2423 u43 43),Z5741,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3353,(R Z6534 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5362 u90 90),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2626,Z5994,Z2626,Z2626⟩,⟨Z3572,Z6795,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3833,(R Z7198 u108 108),(R Z189 u67 67)⟩,⟨Z1080,(R (R Z5050 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u7 Z1993 7),(R (R Z5505 u91 91) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),Z6244,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,Z4511,(R Z7563 u108 108),Z436⟩,⟨Z1235,(R Z5143 u84 84),Z1235,Z1235⟩,⟨Z2262,(R Z5648 u117 117),Z2262,Z2262⟩,⟨(R u126 Z3199 126),Z6408,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z637,Z4862,Z637,Z637⟩,⟨Z1577,(R Z5264 u117 117),Z1577,Z1577⟩,⟨Z2458,Z5781,Z2458,Z2458⟩,⟨Z3415,Z6590,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5396 u90 90),Z1746,Z1746⟩,⟨Z2676,Z6040,Z2676,Z2676⟩,⟨Z3614,(R Z6837 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z6895,(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4987 u14 14) u78 78) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R Z5431 u91 91),Z1818,Z1818⟩,⟨Z2744,(R Z6094 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3878,(R Z7366 u108 108),(R (R Z298 u69 69) u78 78)⟩,⟨Z1126,(R (R Z5077 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z5532,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6308,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4752 u84 84) u90 90),(R Z7632 u116 116),(R Z515 u43 43)⟩,⟨(R Z1362 u28 28),(R (R Z5179 u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2334,Z5685,Z2334,Z2334⟩,⟨Z3257,(R Z6456 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5315 u90 90) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5858 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,Z6672,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R (R Z6997 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z971,(R (R Z5007 u14 14) u78 78),Z971,Z971⟩,⟨Z1888,(R Z5452 u91 91),Z1888,Z1888⟩,⟨Z2837,Z6160,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4071 u14 14) u78 78),(R (R Z7449 u28 28) u108 108),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5101 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2157,Z5570,Z2157,Z2157⟩,⟨(R u121 Z3055 121),Z6346,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z555,Z4778,(R Z7719 u108 108),Z555⟩,⟨(R Z1469 u30 30),(R Z5203 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2380 126),(R Z5713 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3318,Z6502,Z3318,Z3318⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4931 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1658,(R Z5344 u90 90),Z1658,Z1658⟩,⟨Z2605,Z5964,Z2605,Z2605⟩,⟨Z3534,Z6742,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R Z7097 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z5035 u14 14) u78 78),Z1049,Z1049⟩,⟨(R u104 Z1951 104),(R Z5487 u91 91),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6200,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4197,(R Z7512 u28 28),(R u1 Z396 1)⟩,⟨Z1203,(R Z5125 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2234 107),Z5610,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6387 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z594 u108 108),Z4825,(R Z7783 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1535 126),Z5233,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2427 u43 43),(R Z5749 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3372,(R Z6548 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R Z5367 u90 90),Z1717,Z1717⟩,⟨(R Z2638 u35 35),Z6008,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3579,(R Z6804 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3850,(R Z7234 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R Z5057 u84 84) u90 90),Z1095,Z1095⟩,⟨(R u104 Z2069 104),Z5511,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2952 121),(R Z6256 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,(R (R Z4734 u14 14) u78 78),(R Z7578 u28 28),Z460⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2297,Z5655,Z2297,Z2297⟩,⟨(R u126 Z3203 126),Z6414,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4867,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1582,Z5271,Z1582,Z1582⟩,⟨(R Z2477 u64 64),Z5788,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3425,Z6599,Z3425,Z3425⟩⟩,⟨⟨Z873,(R (R Z4968 u14 14) u78 78),Z873,Z873⟩,⟨Z1753,(R Z5402 u90 90),Z1753,Z1753⟩,⟨Z2686,Z6048,Z2686,Z2686⟩,⟨Z3619,(R Z6852 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z6900,(R u65 Z22 65)⟩,⟨Z926,(R (R Z4992 u14 14) u78 78),Z926,Z926⟩,⟨Z1838,(R Z5437 u91 91),Z1838,Z1838⟩,⟨(R u62 Z2781 62),Z6104,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3882,(R Z7407 u108 108),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5537,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6314,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4758 u84 84),(R Z7656 u108 108),(R Z519 u43 43)⟩,⟨(R Z1366 u28 28),(R Z5185 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2344,Z5691,Z2344,Z2344⟩,⟨Z3263,Z6470,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,(R (R Z5322 u90 90) u91 91),Z1638,Z1638⟩,⟨Z2560,Z5890,Z2560,Z2560⟩,⟨Z3505,(R Z6698 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7025 u116 116),(R u1 Z45 1)⟩,⟨Z977,(R (R Z5013 u14 14) u78 78),Z977,Z977⟩,⟨Z1897,(R Z5458 u91 91),Z1897,Z1897⟩,⟨Z2843,Z6172,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4091 u14 14) u78 78),(R Z7475 u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5105 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z5577 u117 117),Z2162,Z2162⟩,⟨Z3079,Z6354,Z3079,Z3079⟩⟩,⟨⟨Z564,(R Z4792 u90 90),(R Z7732 u116 116),Z564⟩,⟨Z1476,(R Z5208 u91 91),Z1476,Z1476⟩,⟨(R u126 Z2391 126),Z5730,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,(R Z6519 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z790,(R (R Z4936 u14 14) u78 78),Z790,Z790⟩,⟨(R u1 Z1677 1),(R Z5350 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,Z5976,Z2611,Z2611⟩,⟨Z3548,(R Z6775 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z161,Z3808,(R (R Z7133 u28 28) u108 108),Z161⟩,⟨(R Z1070 u69 69),(R (R Z5040 u14 14) u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z1961 104),(R Z5492 u91 91),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2940 57),(R Z6220 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4313 u91 91),(R Z7522 u28 28),(R u65 Z418 65)⟩,⟨Z1210,(R Z5132 u84 84),Z1210,Z1210⟩,⟨Z2254,Z5616,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6396 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4839,(R Z7814 u108 108),(R Z598 u108 108)⟩,⟨Z1554,Z5247,Z1554,Z1554⟩,⟨(R u107 Z2434 107),Z5768,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3378,(R (R Z6562 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5374 u90 90),Z1729,Z1729⟩,⟨(R u99 Z2658 99),(R Z6022 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3594,Z6812,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z247,Z3860,(R (R Z7253 u28 28) u108 108),Z247⟩,⟨Z1104,(R Z5062 u84 84),Z1104,Z1104⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5516,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2956 121),(R Z6280 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4738 u14 14) u78 78),(R Z7588 u28 28),(R Z466 u14 14)⟩,⟨Z1296,(R Z5156 u84 84),Z1296,Z1296⟩,⟨Z2304,Z5661,Z2304,Z2304⟩,⟨(R u126 Z3207 126),Z6428,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4888,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1594,(R Z5288 u117 117),Z1594,Z1594⟩,⟨(R u104 Z2488 104),(R Z5828 u117 117),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3441,Z6618,Z3441,Z3441⟩⟩,⟨⟨Z879,(R (R Z4973 u14 14) u78 78),Z879,Z879⟩,⟨Z1757,(R Z5417 u90 90),Z1757,Z1757⟩,⟨Z2720,Z6056,Z2720,Z2720⟩,⟨Z3637,(R (R Z6879 u108 108) u116 116),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z6887,(R u1 Z5 1)⟩,⟨Z888,(R (R Z4979 u14 14) u78 78),Z888,Z888⟩,⟨Z1762,(R Z5423 u91 91),Z1762,Z1762⟩,⟨Z2731,Z6068,Z2731,Z2731⟩⟩,⟨⟨Z285,Z3866,(R Z7303 u108 108),Z285⟩,⟨Z1113,(R Z5068 u84 84),Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z5522,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6294,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4744 u14 14) u78 78),(R (R Z7595 u28 28) u116 116),(R (R Z489 u78 78) u90 90)⟩,⟨Z1352,(R Z5171 u84 84),Z1352,Z1352⟩,⟨Z2316,(R Z5668 u117 117),Z2316,Z2316⟩,⟨Z3229,(R Z6444 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1603,(R Z5299 u117 117),Z1603,Z1603⟩,⟨Z2507,Z5846,Z2507,Z2507⟩,⟨Z3469,(R Z6658 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3738,(R Z6936 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z942,(R (R (R Z4998 u14 14) u78 78) u117 117),Z942,Z942⟩,⟨(R u104 Z1857 104),(R Z5443 u91 91),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6126,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4055 u14 14) u78 78),(R Z7430 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,Z5544,Z2140,Z2140⟩,⟨(R u57 Z3029 57),Z6328,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4764 u84 84) u117 117),(R (R Z7683 u108 108) u116 116),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5194 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),Z5697,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6488 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4923 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,(R Z5328 u90 90),Z1646,Z1646⟩,⟨Z2579,Z5918,Z2579,Z2579⟩,⟨Z3519,(R Z6710 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R Z7043 u28 28),(R u65 Z66 65)⟩,⟨Z989,(R (R Z5019 u14 14) u78 78),Z989,Z989⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5468 u91 91),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u120 Z2858 120),Z6182,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4107 u14 14) u78 78) u117 117),Z7495,(R u71 Z368 71)⟩,⟨Z1182,(R Z5113 u84 84),Z1182,Z1182⟩,⟨(R Z2186 u108 108),Z5588,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6364 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z578,(R (R Z4809 u91 91) u117 117),(R Z7740 u28 28),Z578⟩,⟨Z1487,(R (R Z5218 u91 91) u117 117),Z1487,Z1487⟩,⟨Z2409,Z5737,Z2409,Z2409⟩,⟨Z3341,(R Z6528 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5357 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2618,Z5988,Z2618,Z2618⟩,⟨Z3568,(R Z6791 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z166,Z3824,(R Z7169 u108 108),Z166⟩,⟨Z1076,(R (R Z5046 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1968,(R Z5501 u91 91),Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6236,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,(R Z7535 u108 108),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5140 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2259,Z5638,Z2259,Z2259⟩,⟨(R u126 Z3195 126),Z6404,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4849,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1566,Z5258,Z1566,Z1566⟩,⟨(R Z2451 u103 103),Z5774,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3388,Z6580,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R Z5381 u90 90),Z1741,Z1741⟩,⟨Z2670,Z6032,Z2670,Z2670⟩,⟨Z3610,(R Z6829 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R Z6891 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4984 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5427 u91 91) u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2740,(R Z6086 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3875,(R Z7339 u108 108),(R (R Z295 u69 69) u78 78)⟩,⟨Z1123,(R (R Z5074 u84 84) u90 90),Z1123,Z1123⟩,⟨(R Z2105 u43 43),(R Z5528 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z2965,Z6302,Z2965,Z2965⟩⟩,⟨⟨Z493,(R (R Z4749 u14 14) u78 78),(R Z7627 u108 108),Z493⟩,⟨Z1359,(R Z5176 u84 84),Z1359,Z1359⟩,⟨Z2325,Z5681,Z2325,Z2325⟩,⟨(R Z3234 u64 64),Z6450,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5308 u117 117),Z1614,Z1614⟩,⟨Z2530,(R Z5853 u117 117),Z2530,Z2530⟩,⟨Z3488,(R Z6666 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R Z6967 u108 108),(R u1 Z38 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5004 u14 14) u78 78),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1877,(R Z5448 u91 91),Z1877,Z1877⟩,⟨(R u126 Z2818 126),Z6136,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4065 u14 14) u78 78),(R Z7444 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,(R Z5562 u117 117),Z2149,Z2149⟩,⟨(R u121 Z3045 121),Z6340,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z550,Z4773,(R (R Z7693 u28 28) u108 108),Z550⟩,⟨Z1459,(R Z5198 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2362 62),Z5707,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6496 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z775,(R (R Z4927 u14 14) u78 78),Z775,Z775⟩,⟨Z1654,(R Z5335 u90 90),Z1654,Z1654⟩,⟨Z2585,Z5956,Z2585,Z2585⟩,⟨Z3525,Z6731,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7076,(R u65 Z70 65)⟩,⟨Z1032,(R (R Z5031 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1931,(R Z5481 u91 91),Z1931,Z1931⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6192,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4131 u84 84) u91 91),(R Z7502 u28 28),(R u1 Z389 1)⟩,⟨Z1194,(R Z5121 u84 84),Z1194,Z1194⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5604 u117 117),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6378,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z586,Z4816,(R (R Z7763 u28 28) u108 108),Z586⟩,⟨Z1498,Z5227,Z1498,Z1498⟩,⟨(R Z2424 u43 43),Z5742,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3355,(R Z6536 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z809,(R (R (R Z4946 u14 14) u78 78) u90 90),Z809,Z809⟩,⟨(R u65 Z1703 65),(R Z5363 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2631,Z5996,Z2631,Z2631⟩,⟨Z3574,(R Z6796 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3835,(R Z7211 u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨Z1082,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5508 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6248,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4645,(R Z7566 u116 116),Z440⟩,⟨(R u57 Z1239 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u43 43),(R Z5649 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3200 126),(R Z6410 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z638,Z4863,Z638,Z638⟩,⟨Z1578,Z5266,Z1578,Z1578⟩,⟨Z2461,Z5782,Z2461,Z2461⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R (R Z4965 u14 14) u78 78) u91 91),Z864,Z864⟩,⟨Z1749,(R Z5397 u90 90),Z1749,Z1749⟩,⟨Z2680,Z6042,Z2680,Z2680⟩,⟨Z3615,(R Z6839 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R Z6897 u108 108),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4989 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1832,(R Z5433 u91 91),Z1832,Z1832⟩,⟨Z2772,Z6098,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R Z7375 u116 116),(R u7 Z304 7)⟩,⟨Z1127,(R (R Z5078 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z5534,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6310 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z516 u43 43),(R (R Z4753 u84 84) u91 91),(R Z7639 u108 108),(R Z516 u43 43)⟩,⟨(R Z1363 u28 28),(R Z5181 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z5687,Z2336,Z2336⟩,⟨Z3258,Z6460,Z3258,Z3258⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5317 u90 90) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z5859 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3500,(R Z6690 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z7005 u108 108),(R u1 Z42 1)⟩,⟨Z973,(R (R (R Z5008 u14 14) u78 78) u117 117),Z973,Z973⟩,⟨Z1893,(R Z5453 u91 91),Z1893,Z1893⟩,⟨Z2839,(R Z6162 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4081 u14 14) u78 78),(R (R Z7451 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5102 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,Z5572,Z2159,Z2159⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6348,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z557,Z4782,(R Z7727 u108 108),Z557⟩,⟨(R Z1470 u30 30),(R (R Z5204 u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2382 126),Z5715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3319,Z6504,Z3319,Z3319⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4932 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1659,(R Z5345 u90 90),Z1659,Z1659⟩,⟨(R Z2607 u116 116),Z5968,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3545,(R Z6744 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R Z7114 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5036 u14 14) u78 78),Z1051,Z1051⟩,⟨(R u104 Z1952 104),(R Z5488 u91 91),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6202,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u90 90),Z7516,(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z5126 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5612,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6390,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z595 u108 108),Z4826,(R Z7791 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1541 126),Z5234,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),Z5752,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3373,(R (R Z6554 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R (R Z5369 u90 90) u117 117),Z1723,Z1723⟩,⟨(R u99 Z2651 99),(R Z6014 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3589,Z6805,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7244 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5058 u84 84) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5513,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2953 121),Z6260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4735 u14 14) u78 78) u90 90),Z7582,(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5152 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,Z5657,Z2299,Z2299⟩,⟨(R u126 Z3204 126),Z6416,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4881,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1583,(R Z5273 u117 117),Z1583,Z1583⟩,⟨(R (R Z2478 u40 40) u64 64),Z5821,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3427,Z6600,Z3427,Z3427⟩⟩,⟨⟨Z875,(R (R Z4969 u14 14) u78 78),Z875,Z875⟩,⟨Z1754,(R Z5406 u90 90),Z1754,Z1754⟩,⟨(R Z2689 u56 56),Z6050,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3620,(R Z6859 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R Z6913 u108 108),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4994 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1844 u40 40),(R Z5438 u91 91),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 Z2789 62),Z6110,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3883,Z7412,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5538 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6316,Z3018,Z3018⟩⟩,⟨⟨Z520,(R Z4760 u84 84),(R Z7663 u108 108),Z520⟩,⟨Z1439,(R Z5186 u84 84),Z1439,Z1439⟩,⟨Z2345,Z5692,Z2345,Z2345⟩,⟨(R u126 Z3291 126),Z6472,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1640,Z1640⟩,⟨Z2567,Z5894,Z2567,Z2567⟩,⟨Z3506,(R Z6700 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R Z7031 u108 108),(R u65 Z62 65)⟩,⟨Z980,(R (R Z5014 u14 14) u78 78),Z980,Z980⟩,⟨Z1902,(R (R Z5460 u91 91) u117 117),Z1902,Z1902⟩,⟨(R Z2848 u56 56),Z6174,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4093 u14 14) u78 78),(R (R Z7484 u108 108) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),(R Z5107 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z5580,Z2171,Z2171⟩,⟨(R Z3092 u64 64),Z6356,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z573,(R Z4793 u90 90),(R Z7735 u28 28),Z573⟩,⟨Z1479,(R Z5210 u91 91),Z1479,Z1479⟩,⟨(R Z2396 u78 78),Z5731,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3325,(R Z6520 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z791,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z791,Z791⟩,⟨(R u1 Z1678 1),(R Z5352 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2612 u116 116),Z5978,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3550,Z6780,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z162,Z3809,(R Z7141 u108 108),Z162⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5041 u14 14) u78 78),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z1962 104),(R Z5493 u91 91),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2941 57),Z6224,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4319 u91 91),(R Z7525 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R Z5133 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2255,Z5630,Z2255,Z2255⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6398,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z599,Z4842,(R Z7815 u116 116),Z599⟩,⟨Z1557,Z5248,Z1557,Z1557⟩,⟨(R u107 Z2439 107),Z5769,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3382,(R Z6566 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5375 u90 90),Z1734,Z1734⟩,⟨(R u99 Z2659 99),(R Z6024 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3596,(R Z6814 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z259,Z3861,(R Z7261 u108 108),Z259⟩,⟨Z1105,(R Z5063 u84 84),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5517 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2957 121),Z6284,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,(R (R Z4739 u14 14) u78 78),(R Z7589 u28 28),Z470⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2306,Z5664,Z2306,Z2306⟩,⟨(R u126 Z3208 126),(R Z6434 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,Z4889,Z705,Z705⟩,⟨Z1595,Z5292,Z1595,Z1595⟩,⟨(R u104 Z2489 104),(R Z5834 u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3443,Z6620,Z3443,Z3443⟩⟩,⟨⟨Z881,(R (R Z4974 u14 14) u78 78),Z881,Z881⟩,⟨Z1758,(R Z5418 u91 91),Z1758,Z1758⟩,⟨Z2722,Z6058,Z2722,Z2722⟩,⟨Z3641,(R Z6883 u116 116),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z6888,(R u1 Z6 1)⟩,⟨Z897,(R (R Z4980 u14 14) u78 78),Z897,Z897⟩,⟨Z1763,(R Z5424 u91 91),Z1763,Z1763⟩,⟨Z2732,Z6070,Z2732,Z2732⟩⟩,⟨⟨Z289,Z3868,(R Z7316 u108 108),Z289⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2091 57),Z5524,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6296,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4745 u14 14) u78 78),(R Z7596 u28 28),(R Z490 u90 90)⟩,⟨Z1353,(R Z5172 u84 84),Z1353,Z1353⟩,⟨Z2319,Z5670,Z2319,Z2319⟩,⟨Z3231,Z6446,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u91 91),Z5301,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2509 57),(R Z5848 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R Z6660 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z6942 u108 108),Z35⟩,⟨Z943,(R (R Z5000 u14 14) u78 78),Z943,Z943⟩,⟨Z1871,(R Z5444 u91 91),Z1871,Z1871⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6128,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7434 u28 28),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z1145 7),(R (R Z5090 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,(R Z5547 u117 117),Z2141,Z2141⟩,⟨(R u57 Z3031 57),(R Z6334 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z546,(R Z4768 u90 90),(R Z7684 u108 108),Z546⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5195 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2354 62),(R Z5698 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3302 126),Z6491,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z754,(R (R Z4924 u14 14) u78 78),Z754,Z754⟩,⟨Z1649,(R Z5330 u90 90),Z1649,Z1649⟩,⟨Z2581,Z5930,Z2581,Z2581⟩,⟨Z3521,(R Z6712 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R Z7049 u108 108),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R (R Z5020 u14 14) u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5469 u91 91) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u120 Z2860 120),Z6184,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4115 u14 14) u78 78),(R Z7497 u108 108),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1184,(R Z5114 u84 84),Z1184,Z1184⟩,⟨Z2187,Z5591,Z2187,Z2187⟩,⟨(R Z3119 u116 116),Z6366,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z580,(R Z4811 u91 91),(R Z7742 u28 28),Z580⟩,⟨Z1495,(R Z5220 u91 91),Z1495,Z1495⟩,⟨Z2415,Z5738,Z2415,Z2415⟩,⟨Z3351,Z6531,Z3351,Z3351⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5358 u90 90),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2620,(R Z5990 u28 28),Z2620,Z2620⟩,⟨Z3569,Z6793,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z185,Z3825,(R Z7184 u108 108),Z185⟩,⟨Z1077,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1077,Z1077⟩,⟨Z1975,(R Z5502 u91 91),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6238,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4405 u117 117),(R Z7553 u108 108),(R u65 Z430 65)⟩,⟨(R u120 Z1228 120),(R Z5141 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2260,Z5642,Z2260,Z2260⟩,⟨(R u126 Z3197 126),Z6406,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4857,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1569,Z5261,Z1569,Z1569⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3412,(R Z6586 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5390 u90 90),Z1743,Z1743⟩,⟨Z2674,Z6036,Z2674,Z2674⟩,⟨Z3611,Z6833,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,Z6892,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R Z4985 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5429 u91 91),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2741,Z6090,Z2741,Z2741⟩⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z7353 u28 28),(R Z296 u69 69)⟩,⟨Z1124,(R (R Z5075 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5530,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6304,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z499,(R (R Z4750 u14 14) u78 78),(R (R Z7628 u108 108) u116 116),Z499⟩,⟨Z1360,(R Z5177 u84 84),Z1360,Z1360⟩,⟨Z2330,Z5682,Z2330,Z2330⟩,⟨Z3254,Z6452,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5309 u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),Z5855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3489,(R Z6668 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R Z6978 u108 108),(R u1 Z39 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5005 u14 14) u78 78),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1879,(R Z5449 u91 91),Z1879,Z1879⟩,⟨Z2825,Z6148,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4067 u14 14) u78 78),(R Z7445 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5564,Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z6342 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,Z4774,(R (R Z7695 u28 28) u116 116),Z551⟩,⟨Z1461,(R Z5201 u90 90),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z5710,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3306 126),Z6498,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z777,(R (R Z4929 u14 14) u78 78),Z777,Z777⟩,⟨Z1655,(R Z5338 u90 90),Z1655,Z1655⟩,⟨Z2586,Z5958,Z2586,Z2586⟩,⟨Z3528,Z6733,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7078 u108 108),(R u65 Z71 65)⟩,⟨Z1044,(R (R (R Z5032 u14 14) u78 78) u117 117),Z1044,Z1044⟩,⟨(R Z1945 u40 40),(R Z5482 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6194 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4135 u84 84),Z7506,(R u1 Z392 1)⟩,⟨Z1196,(R Z5122 u84 84),Z1196,Z1196⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5606,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3124,Z6380,Z3124,Z3124⟩⟩,⟨⟨Z589,Z4819,(R (R (R Z7764 u28 28) u108 108) u116 116),Z589⟩,⟨Z1499,Z5229,Z1499,Z1499⟩,⟨Z2425,(R Z5743 u117 117),Z2425,Z2425⟩,⟨Z3357,(R Z6538 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5365 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z5998,Z2635,Z2635⟩,⟨Z3575,Z6800,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3837,(R Z7217 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨Z1088,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1088,Z1088⟩,⟨(R u104 Z2067 104),Z5509,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2950 121),Z6252,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z450,Z4671,(R Z7568 u28 28),Z450⟩,⟨(R u57 Z1242 57),(R Z5146 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u43 43),Z5652,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3201 126),(R Z6411 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,(R Z4864 u117 117),Z641,Z641⟩,⟨Z1579,Z5267,Z1579,Z1579⟩,⟨Z2467,(R Z5784 u117 117),Z2467,Z2467⟩,⟨Z3422,(R Z6594 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z866,(R (R Z4966 u14 14) u78 78),Z866,Z866⟩,⟨Z1750,(R Z5398 u90 90),Z1750,Z1750⟩,⟨Z2681,Z6044,Z2681,Z2681⟩,⟨Z3616,(R (R Z6844 u28 28) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z6898,(R u1 Z18 1)⟩,⟨Z919,(R (R Z4990 u14 14) u78 78),Z919,Z919⟩,⟨Z1833,(R Z5435 u91 91),Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z6100,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R Z7384 u108 108),(R u7 Z305 7)⟩,⟨Z1128,(R (R Z5080 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5535,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6311 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4754 u84 84),(R (R Z7648 u28 28) u108 108),(R Z517 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5182 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z5688,Z2339,Z2339⟩,⟨Z3259,Z6462,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,(R (R Z5320 u90 90) u91 91),Z1635,Z1635⟩,⟨(R u121 Z2548 121),Z5862,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,(R Z6692 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7012 u108 108),(R u1 Z43 1)⟩,⟨Z974,(R (R Z5010 u14 14) u78 78),Z974,Z974⟩,⟨Z1894,(R Z5454 u91 91),Z1894,Z1894⟩,⟨Z2840,(R Z6164 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4083 u14 14) u78 78),(R Z7457 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5103 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,(R Z5573 u117 117),Z2160,Z2160⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6350,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z559,(R Z4787 u90 90),(R (R Z7728 u108 108) u116 116),Z559⟩,⟨(R Z1472 u30 30),(R Z5206 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),Z5716,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3321,Z6512,Z3321,Z3321⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5346 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u116 116),Z5972,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3546,(R Z6754 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3805,(R Z7124 u108 108),Z141⟩,⟨Z1054,(R (R Z5037 u14 14) u78 78),Z1054,Z1054⟩,⟨(R u104 Z1953 104),(R Z5489 u91 91),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2938 57),Z6212,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4283 u90 90),(R Z7518 u108 108),(R u1 Z405 1)⟩,⟨(R Z1206 u56 56),(R Z5128 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5613 u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6392,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z596 u108 108),Z4836,(R Z7793 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5241,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2430,Z5762,Z2430,Z2430⟩,⟨Z3375,(R (R Z6555 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1724,(R Z5371 u90 90),Z1724,Z1724⟩,⟨(R u99 Z2655 99),(R Z6016 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3591,Z6807,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7248 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5059 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 Z2071 104),Z5514,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2954 121),Z6264,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4736 u14 14) u78 78) u91 91),(R Z7584 u108 108),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5153 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2300,Z5658,Z2300,Z2300⟩,⟨(R u126 Z3205 126),Z6418,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4884,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1588,Z5275,Z1588,Z1588⟩,⟨(R (R Z2480 u40 40) u64 64),Z5822,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3428,Z6608,Z3428,Z3428⟩⟩,⟨⟨Z877,(R (R Z4971 u14 14) u78 78),Z877,Z877⟩,⟨Z1755,(R Z5407 u90 90),Z1755,Z1755⟩,⟨(R Z2691 u56 56),Z6052,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3632,(R Z6870 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,Z6926,(R u65 Z31 65)⟩,⟨Z938,(R (R Z4995 u14 14) u78 78),Z938,Z938⟩,⟨(R u104 (R u99 Z1845 99) 104),(R (R Z5439 u91 91) u117 117),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u62 Z2790 62),Z6112,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3884,(R Z7413 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5540,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z6318,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4761 u84 84),(R Z7674 u108 108),(R u107 Z523 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5188 u84 84) u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2346,Z5693,Z2346,Z2346⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6479 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,(R (R Z5325 u90 90) u91 91),Z1642,Z1642⟩,⟨Z2572,Z5895,Z2572,Z2572⟩,⟨Z3510,(R Z6702 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R (R Z7032 u108 108) u116 116),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5015 u14 14) u78 78),Z982,Z982⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5462 u91 91),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2849 u56 56),Z6176,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4095 u14 14) u78 78),(R Z7485 u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5108 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z5582 u117 117),Z2180,Z2180⟩,⟨(R (R Z3093 u28 28) u64 64),Z6358,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z574,(R Z4798 u90 90),(R (R Z7737 u28 28) u108 108),Z574⟩,⟨Z1481,(R Z5211 u91 91),Z1481,Z1481⟩,⟨Z2401,Z5732,Z2401,Z2401⟩,⟨Z3326,Z6522,Z3326,Z3326⟩⟩,⟨⟨Z794,(R (R (R Z4938 u14 14) u78 78) u90 90),Z794,Z794⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5353 u90 90),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2613,Z5980,Z2613,Z2613⟩,⟨Z3563,Z6782,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3818,(R Z7148 u108 108),Z163⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5042 u14 14) u78 78),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z1963 104),(R Z5494 u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2942 57),(R Z6226 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4339 u91 91),(R (R Z7527 u28 28) u108 108),(R u65 Z422 65)⟩,⟨(R u120 Z1217 120),(R (R Z5134 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2256,Z5631,Z2256,Z2256⟩,⟨(R u62 Z3181 62),Z6399,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z615,(R Z4845 u117 117),(R Z7837 u108 108),Z615⟩,⟨Z1560,Z5251,Z1560,Z1560⟩,⟨(R u107 Z2440 107),(R Z5770 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3384,(R Z6568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5376 u90 90),Z1735,Z1735⟩,⟨(R Z2661 u116 116),Z6028,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3606,(R Z6816 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3862,(R Z7279 u108 108),(R Z268 u14 14)⟩,⟨Z1107,(R Z5065 u84 84),Z1107,Z1107⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5519,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2958 121),(R Z6288 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z481,(R (R Z4740 u14 14) u78 78),(R Z7591 u28 28),Z481⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5167 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2308,Z5665,Z2308,Z2308⟩,⟨(R u126 Z3209 126),(R Z6436 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4899 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u91 91),(R Z5294 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u104 Z2495 104),Z5838,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3445,(R Z6622 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z882,(R (R (R Z4975 u14 14) u78 78) u117 117),Z882,Z882⟩,⟨Z1759,(R Z5419 u91 91),Z1759,Z1759⟩,⟨Z2723,Z6060,Z2723,Z2723⟩,⟨Z3656,Z6884,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z6889,(R u1 Z7 1)⟩,⟨Z909,(R (R Z4981 u14 14) u78 78),Z909,Z909⟩,⟨Z1764,(R Z5425 u91 91),Z1764,Z1764⟩,⟨Z2735,Z6078,Z2735,Z2735⟩⟩,⟨⟨Z292,Z3873,(R Z7322 u28 28),Z292⟩,⟨Z1116,(R Z5072 u84 84),Z1116,Z1116⟩,⟨(R u57 Z2100 57),Z5525,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),Z6298,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4746 u14 14) u78 78),(R Z7619 u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨Z1355,(R Z5173 u84 84),Z1355,Z1355⟩,⟨Z2320,Z5671,Z2320,Z2320⟩,⟨(R Z3232 u64 64),Z6447,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u91 91),Z5302,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2512 57),(R Z5849 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,Z6662,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R Z6955 u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5001 u14 14) u78 78),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1873,(R Z5446 u91 91),Z1873,Z1873⟩,⟨(R u126 Z2815 126),(R Z6130 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R (R (R Z4061 u14 14) u78 78) u91 91),(R Z7440 u108 108),Z334⟩,⟨(R u7 Z1146 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2143,Z5549,Z2143,Z2143⟩,⟨(R u57 Z3033 57),(R Z6336 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z547,(R Z4769 u91 91),(R Z7688 u28 28),Z547⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5196 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z5700,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3303 126),Z6492,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z758,(R (R Z4925 u14 14) u78 78),Z758,Z758⟩,⟨Z1650,(R Z5333 u90 90),Z1650,Z1650⟩,⟨Z2582,Z5942,Z2582,Z2582⟩,⟨Z3522,Z6713,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R Z7064 u108 108),(R u65 Z68 65)⟩,⟨(R Z996 u28 28),(R (R Z5029 u14 14) u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1924,(R Z5471 u91 91),Z1924,Z1924⟩,⟨Z2869,Z6188,Z2869,Z2869⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4119 u14 14) u78 78),(R Z7499 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1187,(R Z5117 u84 84),Z1187,Z1187⟩,⟨(R Z2188 u108 108),Z5596,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3120 u108 108),Z6368,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z583,(R Z4812 u91 91),(R (R Z7744 u28 28) u108 108),Z583⟩,⟨Z1496,Z5222,Z1496,Z1496⟩,⟨Z2417,(R Z5739 u117 117),Z2417,Z2417⟩,⟨Z3352,Z6532,Z3352,Z3352⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5361 u90 90),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2622,(R Z5992 u28 28),Z2622,Z2622⟩,⟨Z3570,Z6794,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3830,(R Z7192 u28 28),(R (R Z188 u67 67) u84 84)⟩,⟨Z1079,(R (R Z5049 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6240,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4467,(R Z7561 u108 108),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R Z5142 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,Z5646,Z2261,Z2261⟩,⟨(R u126 Z3198 126),Z6407,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,Z4861,Z625,Z625⟩,⟨Z1574,Z5262,Z1574,Z1574⟩,⟨Z2455,(R Z5779 u117 117),Z2455,Z2455⟩,⟨Z3413,(R Z6588 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5395 u90 90),Z1744,Z1744⟩,⟨Z2675,Z6038,Z2675,Z2675⟩,⟨Z3613,(R Z6835 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z6893,(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4986 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z5430 u91 91),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨Z2743,Z6092,Z2743,Z2743⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3877,(R (R Z7358 u28 28) u108 108),(R (R Z297 u69 69) u78 78)⟩,⟨Z1125,(R (R Z5076 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u121 Z2115 121),Z5531,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6306,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,(R Z4751 u84 84),(R Z7629 u108 108),Z514⟩,⟨Z1361,(R Z5178 u84 84),Z1361,Z1361⟩,⟨Z2332,(R Z5683 u117 117),Z2332,Z2332⟩,⟨Z3256,(R Z6454 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z5856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3491,Z6670,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z6988 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z5006 u14 14) u78 78),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1885,(R (R Z5450 u91 91) u117 117),Z1885,Z1885⟩,⟨Z2836,(R Z6154 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4069 u14 14) u78 78),(R Z7447 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5100 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2154,Z5565,Z2154,Z2154⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6344 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z553,Z4777,(R Z7708 u108 108),Z553⟩,⟨Z1464,(R Z5202 u90 90),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z5712,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z6500,Z3317,Z3317⟩⟩,⟨⟨Z778,(R (R Z4930 u14 14) u78 78),Z778,Z778⟩,⟨Z1656,(R Z5342 u90 90),Z1656,Z1656⟩,⟨Z2596,Z5962,Z2596,Z2596⟩,⟨Z3531,(R Z6738 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,(R Z7091 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5034 u14 14) u78 78),Z1046,Z1046⟩,⟨(R Z1950 u40 40),(R (R Z5484 u91 91) u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6196 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4187 u84 84),(R Z7508 u108 108),(R u1 Z395 1)⟩,⟨Z1199,(R (R Z5123 u84 84) u117 117),Z1199,Z1199⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5609,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6386 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z593,Z4824,(R (R Z7765 u28 28) u108 108),Z593⟩,⟨(R u126 Z1530 126),(R Z5231 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2426 u43 43),(R Z5748 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3359,(R Z6546 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z811,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z811,Z811⟩,⟨Z1712,(R Z5366 u90 90),Z1712,Z1712⟩,⟨(R Z2636 u35 35),Z6000,(R Z2636 u35 35),(R Z2636 u35 35)⟩,⟨Z3578,(R Z6802 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3839,Z7232,(R (R Z192 u67 67) u84 84)⟩,⟨Z1089,(R (R Z5056 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5510,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2951 121),(R Z6254 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,(R (R (R Z4733 u14 14) u78 78) u84 84),Z7572,Z456⟩,⟨(R u57 Z1244 57),(R Z5150 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,Z5653,Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R Z6412 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,Z4866,Z644,Z644⟩,⟨Z1581,Z5270,Z1581,Z1581⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5785 u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3424,(R Z6596 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z869,(R (R Z4967 u14 14) u78 78),Z869,Z869⟩,⟨Z1752,(R Z5401 u90 90),Z1752,Z1752⟩,⟨Z2682,Z6046,Z2682,Z2682⟩,⟨Z3618,(R (R Z6846 u28 28) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R Z6899 u116 116),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4991 u14 14) u78 78),Z922,Z922⟩,⟨Z1834,(R Z5436 u91 91),Z1834,Z1834⟩,⟨(R u62 Z2780 62),Z6102,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R Z7401 u28 28),(R u7 Z306 7)⟩,⟨Z1129,(R (R Z5081 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5536,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6312 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4757 u84 84),Z7654,(R Z518 u43 43)⟩,⟨(R Z1365 u28 28),(R (R Z5183 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,(R Z5689 u117 117),Z2342,Z2342⟩,⟨Z3260,Z6464,Z3260,Z3260⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,(R (R Z5321 u90 90) u91 91),Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z5871 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3503,(R (R Z6694 u108 108) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7023 u108 108),(R u1 Z44 1)⟩,⟨Z976,(R (R Z5011 u14 14) u78 78),Z976,Z976⟩,⟨Z1895,(R Z5457 u91 91),Z1895,Z1895⟩,⟨Z2842,Z6168,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4089 u14 14) u78 78),(R Z7464 u108 108),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5104 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2161,Z5576,Z2161,Z2161⟩,⟨Z3071,Z6352,Z3071,Z3071⟩⟩,⟨⟨Z561,(R Z4789 u90 90),(R Z7729 u108 108),Z561⟩,⟨Z1475,(R Z5207 u90 90),Z1475,Z1475⟩,⟨(R u126 Z2388 126),Z5726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3322,(R Z6518 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z783,(R (R Z4935 u14 14) u78 78),Z783,Z783⟩,⟨(R u1 Z1668 1),(R Z5347 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2610 u116 116),Z5974,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3547,(R Z6760 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z157,Z3806,(R Z7128 u28 28),Z157⟩,⟨Z1060,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1060,Z1060⟩,⟨(R u104 Z1954 104),(R (R Z5490 u91 91) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2939 57),(R Z6218 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4311 u90 90),(R Z7520 u116 116),(R u65 Z415 65)⟩,⟨(R Z1207 u56 56),(R Z5131 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,Z5615,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4837,(R Z7806 u116 116),(R Z597 u108 108)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R u107 Z2433 107),Z5767,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3376,(R Z6560 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5372 u90 90),Z1726,Z1726⟩,⟨(R u99 Z2656 99),Z6020,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3593,(R Z6808 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7251 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5060 u84 84),Z1103,Z1103⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5515,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4737 u14 14) u78 78),(R Z7586 u116 116),(R Z463 u14 14)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5155 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2302,(R Z5659 u117 117),Z2302,Z2302⟩,⟨(R u126 Z3206 126),Z6426,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4887,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1589,Z5276,Z1589,Z1589⟩,⟨(R u104 Z2482 104),(R Z5824 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3430,(R Z6614 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z878,(R (R Z4972 u14 14) u78 78),Z878,Z878⟩,⟨Z1756,(R (R Z5414 u90 90) u117 117),Z1756,Z1756⟩,⟨(R Z2692 u56 56),Z6054,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3633,(R Z6878 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R Z6928 u108 108),(R u65 Z32 65)⟩,⟨Z940,(R (R Z4996 u14 14) u78 78),Z940,Z940⟩,⟨(R u99 Z1848 99),(R Z5441 u91 91),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2792 62),Z6114,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R Z7419 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4762 u84 84),(R Z7676 u116 116),(R u107 Z526 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5192 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2347,(R Z5694 u117 117),Z2347,Z2347⟩,⟨(R u126 Z3293 126),(R Z6480 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R (R Z5326 u90 90) u91 91),Z1643,Z1643⟩,⟨Z2573,Z5902,Z2573,Z2573⟩,⟨Z3512,(R Z6704 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7033 u108 108),(R u65 Z64 65)⟩,⟨Z983,(R (R Z5016 u14 14) u78 78),Z983,Z983⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5466 u91 91),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2850 u56 56),Z6178,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4099 u14 14) u78 78),Z7490,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5109 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u108 108),(R Z5583 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6360,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z575,(R Z4799 u91 91),(R Z7738 u28 28),Z575⟩,⟨Z1484,(R Z5214 u91 91),Z1484,Z1484⟩,⟨Z2403,(R Z5734 u117 117),Z2403,Z2403⟩,⟨Z3333,Z6524,Z3333,Z3333⟩⟩,⟨⟨Z801,(R (R (R Z4939 u14 14) u78 78) u90 90),Z801,Z801⟩,⟨(R u65 Z1692 65),(R Z5355 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2614,Z5984,Z2614,Z2614⟩,⟨Z3564,(R Z6783 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3820,(R Z7159 u108 108),Z164⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z1965 104),(R (R Z5495 u91 91) u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2943 57),(R Z6228 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4347 u91 91),(R (R Z7529 u28 28) u116 116),(R u65 Z424 65)⟩,⟨Z1222,(R Z5136 u84 84),Z1222,Z1222⟩,⟨Z2257,Z5633,Z2257,Z2257⟩,⟨(R u62 Z3191 62),Z6400,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z618,Z4847,(R Z7839 u108 108),Z618⟩,⟨Z1563,Z5252,Z1563,Z1563⟩,⟨Z2443,Z5772,Z2443,Z2443⟩,⟨Z3385,Z6570,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R Z5377 u90 90),Z1736,Z1736⟩,⟨Z2668,Z6029,Z2668,Z2668⟩,⟨Z3608,Z6817,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3863,(R Z7287 u108 108),(R Z269 u14 14)⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5520,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u121 Z2959 121),Z6291,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4741 u14 14) u78 78),(R (R Z7593 u28 28) u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1312 u28 28),(R (R Z5168 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,Z5666,Z2310,Z2310⟩,⟨(R u126 Z3210 126),Z6440,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4903,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u91 91),Z5296,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u104 Z2500 104),(R Z5839 u117 117),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3446,Z6626,Z3446,Z3446⟩⟩,⟨⟨Z885,(R (R Z4977 u14 14) u78 78),Z885,Z885⟩,⟨Z1760,(R Z5420 u91 91),Z1760,Z1760⟩,⟨Z2726,(R Z6062 u28 28),Z2726,Z2726⟩,⟨Z3661,Z6885,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39751 ok39751)
