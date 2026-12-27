import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s10975 : Store4 := (node (node (node (node (node (lf 155653) (lf 6510223437) (lf 1835104) (lf 155653)) (node (lf 10805797013) (lf 53332287299617) (lf 909828290939273254) (lf 10805797013)) (node (lf 7449468971) (lf 2023603) (lf 7449468971) (lf 7449468971)) (node (lf 1630405) (lf 3309887) (lf 1630405) (lf 1630405))) (node (node (lf 4630585349) (lf 9003002018649834406084) (lf 126459138850916) (lf 4630585349)) (node (lf 6375596059) (lf 1035953273856082082) (lf 6375596059) (lf 6375596059)) (node (lf 135802102669479) (lf 2039929) (lf 135802102669479) (lf 135802102669479)) (node (lf 1712265) (lf 3490133) (lf 1712265) (lf 1712265))) (node (node (lf 1679501) (lf 66526963769431) (lf 134702523777060) (lf 1679501)) (node (lf 11476967587) (lf 1892581) (lf 11476967587) (lf 11476967587)) (node (lf 1515681) (lf 3178761) (lf 1515681) (lf 1515681)) (node (lf 114912724082885) (lf 3285391) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 1812127763) (lf 15101305045) (lf 7453151215494289850380) (lf 1812127763)) (node (lf 12215181474) (lf 16040902862) (lf 12215181474) (lf 12215181474)) (node (lf 15369543875) (lf 3227925) (lf 15369543875) (lf 15369543875)) (node (lf 6375989323) (lf 112162400469046) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 548899) (lf 123159329751244) (lf 112162400469046) (lf 548899)) (node (lf 10805747853) (lf 123709622460577) (lf 1071957877524906022) (lf 10805747853)) (node (lf 450611) (lf 2040053) (lf 450611) (lf 450611)) (node (lf 14027382921) (lf 3227973) (lf 14027382921) (lf 14027382921))) (node (node (lf 9463472261) (lf 52232775721031) (lf 1103512759717183496) (lf 9463472261)) (node (lf 10805829787) (lf 195719848296484) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 25233924184) (lf 16711622839) (lf 16711622839)) (node (lf 630859) (lf 3391835) (lf 630859) (lf 630859))) (node (node (lf 1216014783430770704) (lf 1549304248956297302) (lf 828753600028393480) (lf 1216014783430770704)) (node (lf 12013854883) (lf 7449698347) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 3326217) (lf 5033746499) (lf 5033746499)) (node (lf 112713566560397) (lf 3482023) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 1220629) (lf 1810645) (lf 8781316788803793485836) (lf 1220629)) (node (lf 2617548809) (lf 974947) (lf 2617548809) (lf 2617548809)) (node (lf 125908377247941) (lf 3293463) (lf 125908377247941) (lf 125908377247941)) (node (lf 14027448523) (lf 117661971955796) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1597573) (lf 14430150867) (lf 126456051843126) (lf 1597573)) (node (lf 120957017686156) (lf 6913040483) (lf 120957017686156) (lf 120957017686156)) (node (lf 12282388627) (lf 8121147479) (lf 12282388627) (lf 12282388627)) (node (lf 14564335813) (lf 3227975) (lf 14564335813) (lf 14564335813))) (node (node (lf 13221666949) (lf 122610110881991) (lf 16443179030) (lf 13221666949)) (node (lf 14966579355) (lf 61029808136231) (lf 14966579355) (lf 14966579355)) (node (lf 12752142506) (lf 2007261) (lf 12752142506) (lf 12752142506)) (node (lf 13691871426) (lf 3375461) (lf 13691871426) (lf 13691871426))) (node (node (lf 2214731789) (lf 15101272279) (lf 5903624713299868942348) (lf 2214731789)) (node (lf 827429) (lf 1941709) (lf 827429) (lf 827429)) (node (lf 14161600707) (lf 3326221) (lf 14161600707) (lf 14161600707)) (node (lf 8707854107422429315212) (lf 3375481) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 116558232961156) (lf 123160269340878) (lf 101166210138134) (lf 116558232961156)) (node (lf 1400973) (lf 811059) (lf 1400973) (lf 1400973)) (node (lf 1468229559387799623) (lf 3244321) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13893198023) (lf 1736788) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 106663500726404) (lf 963886882651390098) (lf 117661971955796) (lf 106663500726404)) (node (lf 4228128799) (lf 15369789635) (lf 4228128799) (lf 4228128799)) (node (lf 1499191) (lf 16712130743) (lf 1499191) (lf 1499191)) (node (lf 14564237449) (lf 3178833) (lf 14564237449) (lf 14564237449))) (node (node (lf 1122436) (lf 1108004270019068102) (lf 134702523744288) (lf 1122436)) (node (lf 1297089471455674384) (lf 16040911015) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1564855) (lf 3318163) (lf 1564855) (lf 1564855)) (node (lf 44535388921869) (lf 3539301) (lf 44535388921869) (lf 44535388921869))) (node (node (lf 5436088337) (lf 1117015867454570708) (lf 828743704692031500) (lf 5436088337)) (node (lf 1368103) (lf 1958118) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 3293455) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 5436465223) (lf 3187075) (lf 5436465223) (lf 5436465223))) (node (node (lf 10256777044239291965458) (lf 1843297) (lf 828755801064947750) (lf 10256777044239291965458)) (node (lf 1941645) (lf 2007251) (lf 1941645) (lf 1941645)) (node (lf 15503909063) (lf 3457321) (lf 15503909063) (lf 15503909063)) (node (lf 16040714439) (lf 1753174) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 548869) (lf 12396644407632502292496) (lf 1867876) (lf 548869)) (node (lf 10805797005) (lf 123710025179345) (lf 936849888703545382) (lf 10805797005)) (node (lf 4228243495) (lf 1859795) (lf 4228243495) (lf 4228243495)) (node (lf 13356277897) (lf 3350935) (lf 13356277897) (lf 13356277897))) (node (node (lf 1409392645) (lf 9003002018649834406036) (lf 134699301388296) (lf 1409392645)) (node (lf 4228112407) (lf 1876069) (lf 4228112407) (lf 4228112407)) (node (lf 1107989974287311026) (lf 206716307161176) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1777801) (lf 3178841) (lf 1777801) (lf 1777801))) (node (node (lf 253969) (lf 66526963769429) (lf 134702523793446) (lf 253969)) (node (lf 12013838499) (lf 2040039) (lf 12013838499) (lf 12013838499)) (node (lf 12752191648) (lf 3211529) (lf 12752191648) (lf 12752191648)) (node (lf 121510062301387) (lf 3408241) (lf 121510062301387) (lf 121510062301387))) (node (node (lf 10403094675) (lf 15101305037) (lf 7674512144379207122956) (lf 10403094675)) (node (lf 15436406946) (lf 24696963152) (lf 15436406946) (lf 15436406946)) (node (lf 14295867589) (lf 3162391) (lf 14295867589) (lf 14295867589)) (node (lf 6375989319) (lf 123157516910646) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1161964990027153412) (lf 5839167571) (lf 116560447045686) (lf 1161964990027153412)) (node (lf 87971266199692) (lf 1013431976714764448) (lf 1071978769453793374) (lf 87971266199692)) (node (lf 417827) (lf 2007269) (lf 417827) (lf 417827)) (node (lf 1777863) (lf 3342661) (lf 1777863) (lf 1777863))) (node (node (lf 10000343173) (lf 52232775720983) (lf 1103463281961631756) (lf 10000343173)) (node (lf 12819112095) (lf 9003074083391570215076) (lf 12819112095) (lf 12819112095)) (node (lf 16644513974) (lf 16712130777) (lf 16644513974) (lf 16644513974)) (node (lf 113263389532354) (lf 3277151) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 1695903) (lf 123709622509781) (lf 999900281473581064) (lf 1695903)) (node (lf 15235080355) (lf 199018987405386) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 3178765) (lf 5570617411) (lf 5570617411)) (node (lf 121509793849485) (lf 3359091) (lf 121509793849485) (lf 121509793849485))) (node (node (lf 1243039678052057092) (lf 1810637) (lf 828753600296828940) (lf 1243039678052057092)) (node (lf 19864535076) (lf 974931) (lf 19864535076) (lf 19864535076)) (node (lf 1468220762757849154) (lf 3326231) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14027448519) (lf 123159530176596) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1335443) (lf 14295916739) (lf 117661435084876) (lf 1335443)) (node (lf 1302559) (lf 827491) (lf 1302559) (lf 1302559)) (node (lf 1466531) (lf 8121147447) (lf 1466531) (lf 1466531)) (node (lf 1712325) (lf 3260743) (lf 1712325) (lf 1712325))) (node (node (lf 7231862348606289805445) (lf 122609976631495) (lf 134702925594646) (lf 7231862348606289805445)) (node (lf 14966841503) (lf 13208400242012121219110) (lf 14966841503) (lf 14966841503)) (node (lf 12752142490) (lf 1941725) (lf 12752142490) (lf 12752142490)) (node (lf 13826089154) (lf 3391845) (lf 13826089154) (lf 13826089154))) (node (node (lf 5435957261) (lf 16711885015) (lf 6051198665889813790732) (lf 5435957261)) (node (lf 15369281699) (lf 1957999) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 3162383) (lf 15235342531) (lf 15235342531)) (node (lf 8707854109071898083468) (lf 3408249) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 1252030385236402194) (lf 1008928926440472734) (lf 828753601236353050) (lf 1252030385236402194)) (node (lf 1941675) (lf 1666396739890462770) (lf 1941675) (lf 1941675)) (node (lf 12027736550504854511682) (lf 3277089) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 14966972619) (lf 123159664394326) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 872488965) (lf 46734814781461) (lf 126458065109076) (lf 872488965)) (node (lf 6375612447) (lf 15369789603) (lf 6375612447) (lf 6375612447)) (node (lf 34638307581975) (lf 16577781975) (lf 34638307581975) (lf 34638307581975)) (node (lf 1613961) (lf 3244369) (lf 1613961) (lf 1613961))) (node (node (lf 1155085) (lf 1777753) (lf 1103486373048336416) (lf 1155085)) (node (lf 1319071) (lf 15503777959) (lf 1319071) (lf 1319071)) (node (lf 1564831) (lf 3350935) (lf 1564831) (lf 1564831)) (node (lf 42336231399437) (lf 3359079) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 1204243) (lf 6375956507) (lf 7010429357724455305228) (lf 1204243)) (node (lf 6912598055) (lf 16040902862) (lf 6912598055) (lf 6912598055)) (node (lf 11953940561512599404548) (lf 3326223) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6376005711) (lf 3219847) (lf 6376005711) (lf 6376005711))) (node (node (lf 1269787) (lf 53332690018385) (lf 855785095410728998) (lf 1269787)) (node (lf 129753781928076) (lf 2007219) (lf 129753781928076) (lf 129753781928076)) (node (lf 1035945575865442498) (lf 3391797) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040845519) (lf 125359358771296) (lf 16040845519) (lf 16040845519))))) (node (node (node (node (lf 286739) (lf 14027448525) (lf 1884262) (lf 286739)) (node (lf 10403094669) (lf 123710025179297) (lf 972878685722574886) (lf 10403094669)) (node (lf 7449468967) (lf 1859763) (lf 7449468967) (lf 7449468967)) (node (lf 14564335815) (lf 3547567) (lf 14564335815) (lf 14564335815))) (node (node (lf 4630618117) (lf 9003002018649834291348) (lf 1103490769484300296) (lf 4630618117)) (node (lf 6375596055) (lf 195719848542276) (lf 6375596055) (lf 6375596055)) (node (lf 1107986675685277862) (lf 25233924214) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1663051) (lf 3277145) (lf 1663051) (lf 1663051))) (node (node (lf 385041) (lf 1549291054346977364) (lf 134704671424600) (lf 385041)) (node (lf 15235063971) (lf 2040037) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 3227913) (lf 4765294659) (lf 4765294659)) (node (lf 130306155323595) (lf 3441009) (lf 130306155323595) (lf 130306155323595))) (node (node (lf 14161240211) (lf 1843421) (lf 7969660049559096819724) (lf 14161240211)) (node (lf 126456052375714) (lf 3014766) (lf 126456052375714) (lf 126456052375714)) (node (lf 15369674949) (lf 3227927) (lf 15369674949) (lf 15369674949)) (node (lf 7449731143) (lf 1490998) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 1204357) (lf 696403) (lf 123157516910646) (lf 1204357)) (node (lf 120957017735316) (lf 1013430876934635680) (lf 120957017735316) (lf 120957017735316)) (node (lf 1499315) (lf 2007253) (lf 1499315) (lf 1499315)) (node (lf 14564253833) (lf 3162439) (lf 14564253833) (lf 14564253833))) (node (node (lf 10000375941) (lf 48934106488855) (lf 1103500665357533196) (lf 10000375941)) (node (lf 14966595743) (lf 1892455) (lf 14966595743) (lf 14966595743)) (node (lf 12819259547) (lf 16711884985) (lf 12819259547) (lf 12819259547)) (node (lf 113263389532354) (lf 3318163) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 1687710) (lf 14564384981) (lf 666609712141336588) (lf 1687710)) (node (lf 1351717) (lf 15906676941) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 3195149) (lf 13624713411) (lf 13624713411)) (node (lf 130305886871693) (lf 3391859) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 14295408787) (lf 6510338135) (lf 828753600833699860) (lf 14295408787)) (node (lf 1400995) (lf 974899) (lf 1400995) (lf 1400995)) (node (lf 1468229558850871362) (lf 3178785) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 14966989007) (lf 125358553464916) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1597587) (lf 14295916691) (lf 123158993305676) (lf 1597587)) (node (lf 2214846491) (lf 843875) (lf 2214846491) (lf 2214846491)) (node (lf 1466515) (lf 7986798679) (lf 1466515) (lf 1466515)) (node (lf 14027366537) (lf 3342663) (lf 14027366537) (lf 14027366537))) (node (node (lf 1122313) (lf 135804653068487) (lf 134703462531094) (lf 1122313)) (node (lf 158331889238032) (lf 15504007335) (lf 158331889238032) (lf 158331889238032)) (node (lf 12752076954) (lf 16376496348) (lf 12752076954) (lf 12752076954)) (node (lf 1679437) (lf 3457381) (lf 1679437) (lf 1679437))) (node (node (lf 2214731785) (lf 16711885013) (lf 6124985642184786214924) (lf 2214731785)) (node (lf 15369281669) (lf 909415) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 3244303) (lf 1613893) (lf 1613893)) (node (lf 1695823) (lf 3424633) (lf 1695823) (lf 1695823))) (node (node (lf 1252047977422446610) (lf 123160269340830) (lf 828753601639006240) (lf 1252047977422446610)) (node (lf 1351821) (lf 2023669) (lf 1351821) (lf 1351821)) (node (lf 13893165251) (lf 3227943) (lf 13893165251) (lf 13893165251)) (node (lf 16040714443) (lf 125358687682646) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 1409359877) (lf 48933972254741) (lf 123159664394326) (lf 1409359877)) (node (lf 2080595991) (lf 15504007363) (lf 2080595991) (lf 2080595991)) (node (lf 101717107957927) (lf 16577781943) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777873) (lf 3342673) (lf 1777873) (lf 1777873))) (node (node (lf 147335631970308) (lf 53332287348821) (lf 1103490771094913056) (lf 147335631970308)) (node (lf 1843361) (lf 131407143297191) (lf 1843361) (lf 1843361)) (node (lf 1564857) (lf 3449251) (lf 1564857) (lf 1564857)) (node (lf 44535388872717) (lf 3457383) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 1543675923) (lf 190221820510234) (lf 7231790286609372577804) (lf 1543675923)) (node (lf 6912663591) (lf 1958094) (lf 6912663591) (lf 6912663591)) (node (lf 11953940565910645915652) (lf 3178773) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449747535) (lf 3416479) (lf 7449747535) (lf 7449747535))) (node (node (lf 1302683) (lf 53332690018337) (lf 882806693175001126) (lf 1302683)) (node (lf 3154468903) (lf 2023651) (lf 3154468903) (lf 3154468903)) (node (lf 14027382981) (lf 3473717) (lf 14027382981) (lf 14027382981)) (node (lf 8781650092566125297862) (lf 126458870415456) (lf 8781650092566125297862) (lf 8781650092566125297862))))) (node (node (node (node (lf 548883) (lf 15101206733) (lf 2031736) (lf 548883)) (node (lf 14832328845) (lf 123710025113761) (lf 999900283486847014) (lf 14832328845)) (node (lf 7449600047) (lf 1108019663920054450) (lf 7449600047) (lf 7449600047)) (node (lf 1712327) (lf 3195205) (lf 1712327) (lf 1712327))) (node (node (lf 4630683653) (lf 1761367) (lf 1103500665089097736) (lf 4630683653)) (node (lf 6375858207) (lf 195719848542244) (lf 6375858207) (lf 6375858207)) (node (lf 1107989974220161190) (lf 206716307161176) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5302231115) (lf 3359067) (lf 5302231115) (lf 5302231115))) (node (node (lf 647199) (lf 1549304248486510676) (lf 5460866824533992112136) (lf 647199)) (node (lf 11476983971) (lf 16644882660) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 3260681) (lf 5033730115) (lf 5033730115)) (node (lf 114912724082829) (lf 3457393) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 945853788618653843) (lf 14832804045) (lf 8191020978444014092300) (lf 945853788618653843)) (node (lf 15436529831) (lf 3014736) (lf 15436529831) (lf 15436529831)) (node (lf 15369543813) (lf 3277079) (lf 15369543813) (lf 15369543813)) (node (lf 7449862223) (lf 1671244) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 1335429) (lf 712787) (lf 125356540198966) (lf 1335429)) (node (lf 120957017735308) (lf 1859683) (lf 120957017735308) (lf 120957017735308)) (node (lf 12282388643) (lf 8121147495) (lf 12282388643) (lf 12282388643)) (node (lf 1630345) (lf 3211591) (lf 1630345) (lf 1630345))) (node (node (lf 11074183301) (lf 52232641372183) (lf 134700912082966) (lf 11074183301)) (node (lf 12819095707) (lf 65428391780423) (lf 12819095707) (lf 12819095707)) (node (lf 12819194011) (lf 1121531563521802424) (lf 12819194011) (lf 12819194011)) (node (lf 13826097355) (lf 3514795) (lf 13826097355) (lf 13826097355))) (node (node (lf 1140957193) (lf 136903762043093) (lf 5682263784414951669772) (lf 1140957193)) (node (lf 6778298403) (lf 1941733) (lf 6778298403) (lf 6778298403)) (node (lf 13624729795) (lf 3244301) (lf 13624729795) (lf 13624729795)) (node (lf 8707854109071898132620) (lf 3252619) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 14295408773) (lf 12913153249393488019486) (lf 7674755343157132083220) (lf 14295408773)) (node (lf 1400997) (lf 811091) (lf 1400997) (lf 1400997)) (node (lf 1468229559387742274) (lf 3211553) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16040730831) (lf 136353669906516) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 1597603) (lf 14430134467) (lf 126457528238156) (lf 1597603)) (node (lf 2214846487) (lf 15504023779) (lf 2214846487) (lf 2214846487)) (node (lf 169328146415636) (lf 7986798647) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777861) (lf 3490125) (lf 1777861) (lf 1777861))) (node (node (lf 145136608681988) (lf 1108007568621101266) (lf 134706147213334) (lf 145136608681988)) (node (lf 1297089471455674384) (lf 16040911047) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1432179319744348190) (lf 3162371) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 44535388921925) (lf 3506533) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 5435957257) (lf 16711950553) (lf 6272559594774731063308) (lf 5435957257)) (node (lf 125355399856260) (lf 7449927727) (lf 125355399856260) (lf 125355399856260)) (node (lf 55531042086981) (lf 3260687) (lf 55531042086981) (lf 55531042086981)) (node (lf 5436465227) (lf 3473785) (lf 5436465227) (lf 5436465227))) (node (node (lf 1252047979033116695) (lf 123160269275294) (lf 999900283352629284) (lf 1252047979033116695)) (node (lf 1941669) (lf 2007267) (lf 1941669) (lf 1941669)) (node (lf 14430101703) (lf 3309863) (lf 14430101703) (lf 14430101703)) (node (lf 14966972615) (lf 136353804124246) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 2483101701) (lf 1531272257522516036) (lf 126458870415456) (lf 2483101701)) (node (lf 4228112411) (lf 15504007331) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091751) (lf 16577650871) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564335753) (lf 3391829) (lf 14564335753) (lf 14564335753))) (node (node (lf 1207006482650996740) (lf 66526426882133) (lf 1103512761327796256) (lf 1207006482650996740)) (node (lf 11208532131) (lf 9076870067985174806694) (lf 11208532131) (lf 11208532131)) (node (lf 1564833) (lf 3482023) (lf 1564833) (lf 1564833)) (node (lf 1495239061920104516) (lf 3391851) (lf 1495239061920104516) (lf 1495239061920104516))) (node (node (lf 1812111379) (lf 190221015138330) (lf 7305577262904345001996) (lf 1812111379)) (node (lf 10847144912193109418018) (lf 16040902862) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14295802051) (lf 3195157) (lf 14295802051) (lf 14295802051)) (node (lf 5302214727) (lf 3383707) (lf 5302214727) (lf 5302214727))) (node (node (lf 1269907) (lf 53332689952801) (lf 891813892429758502) (lf 1269907)) (node (lf 4228243499) (lf 2023635) (lf 4228243499) (lf 4228243499)) (node (lf 14564253893) (lf 3522869) (lf 14564253893) (lf 14564253893)) (node (lf 1712209) (lf 136354475212896) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 524288 in
private def p10975 : Prog := (q (q (ReplayFast.packedGroup 6 0x8ac183451f83c6129a28bc1d9045a129a27fc1df029205aa261c27d0136130a1afc01d06bd0f3605283cc896f08740ac40b580aa02d425b803689bb0af407144cb83b2132a248c04109210b3616684dc807b014401e44d7812e0c1a1dac4cb018a0ed4003800109ad0aa61d982a8860303bc09842ff80960b72033c2ff0602019a26ac30505fa048a25dc091011e018c0174113803201fc0894217863e085a183c05d00e9043e18e8307021e044400c44a384d2085400c806d0445073e02081ce84db09b41fc4031806201c2248c26b09a912361328334838b071419a429f84820fd214ec29d053d0eae1d582a6837f12ec10141a9835206fa1d5c3ab09fd0fce1f9832888330c8c1f9c49109e50c5e11f83f2841708f410542b384d2145a06ec295062e0b5406e82b2840b0814026415182a205ea13bc237047207dc13b427383f609ca1eac1f3035d085e10b8306871f0f541c7420f801e004c0384133841e104c099841888230b5420f41ad83e606b21d6c3d7075a0aca099c20d09190456189830f0821044e0998113022a00620e8c4a303a11476035836f016d146e09c810d024d146603d848c8a2f084412782208a2b04341be451386360c1a10fc21f076d021e04380fa87a30e741e8451185220c3c249450f861e0c9226dc10d027204ca109c4db057d082e0ab820a8383099c0e081e90442084c0d9450d86360afa251c1b303d2074a12fc4a304bd004600a801100e10e861d083b68a1707d416e40d78022035a20dc2d508350fa612083e8879f026c1e744cb80ae132a261c055016d01e605280788677015c19d437d861a0df201ec0230079130602984c0823b006c26140c981920472282c0b10a0913f613584fc8a13034415345078026003406b411d823a0392252c4a5006d05be0a2816e85b707d416d429f853e0062282c1f304ed140e0528501845e01d227fc3d7065113f6168804103a513660a284d889f7084411c44f9866e0562265c3470726132a0e4c1c909ef05340d6437d84220c7c18342f185e2045a1bdc37d07560a9c17482f1064a0dec08b437d86fa0f5c08b82ed064913d623c84810592122210fc3a1043d073e13581ce89e70a4c15342cb83520b2a278c0c701c5029e08180a7096513be055804c89db02b402641b9837206dc22e44d789ae05aa275c01b037200fa017c02f00e10f0601383c089d30874122435f843a0d7c01b44e780ba0184227435f86be01aa257c097095e01da098c139021a04c2272c26b00820242146c4d305190f2e14883ca89c7098411042ef873e0ecc15282ef043d138618f812289bf084411144dd82d20972193c0bd02850a6e1e9832685330a6c14c801889b70bd419a4079845e05cc1b3807889b300840b684d7872200da26ac2d103a10f6e029802507b50a86150830682a709a419a415182a6054418344c1803606f401b84c1007d134e05984ce897f02cc24e44a98502080a253c14502d50026004816c85bf07ec16f43df87ba080a1edc1bd007d0f6614080b6879f09f411580b7097e01d21e6c22f00f10f261c284a68783087403543bd828a05b2050c0a107090cee0ef833a8777015c101417383c205ca1dac09700e90ebe0ec816c837f08040df4361879e0d821c2c3d90799002e1ec800a86ff0e141bf43a1875e0e821cbc3af072d0eb61e483bc87570f241da439d87be0eea1c1c38307390e2e1c1838a874b0f041d5438787820e921b9c3c106e50cde1ed838680170cdc00542ab80c212a2111c30d0445097618582aa844b0c341124221861a088204fc09f02360972143c28709350e061d6838086af0344249404986ae0122014c029007113460f5804c899f07b402644cd801e00e2256c2b901c50e461c6834086770cec26340b9897e02e21aac049095a01d21a9c04906a60d541ec83cf06820e44265c037000605aa264c4b70171131e0eb814902d90d6e1ad804887bb0d141cd43cd86a60122179c3dd079a0bca262c021006d0b8602582b905c10e261e78388872b0e0c1ca44c3809e00f401b84c1868a0d3a12ec06100e5083e107826d04b90de6106821e81d703ac1bc83d6897f0d941b844bd805600e225dc39d07060d421bcc3c906f10ea61ee83a886b30d64024439f87ba0e7a1afc35f07b60d0a25cc1ef00990dd61e78374896f0dc41a2c3cf068912d602484ad00f10d361ed834c87970a9c17983cb07610dde0f4837686770e54024833b06b512ce1aa804889630f3c1c84173829208bc0b944af895a0122255c4ab00910d961e78364895b0d941e7835489570d5c062807286c70f641b143c780920f1c1a044a9813a01ca1c6c3d90719129e1b680b6894b0d8c1ec834086df0dbc1eac3db06bd0f2e1ef83ca86ef071c0d7433986720dda1dfc3dd077d0f1e1ec8352817f02fc07043c5817e038a19fc33f078d0cf61ea833d078a0b92065c0c901960c1a1bdc3d3065f0f741bd431986320c24094832e874f0f7c1d344a3874e0f7c1e844a185ee1252105c20b043d06ae0a781aa893f07c40a781b286cf0e4c062c3c106cd030e06180c5060d12760fd804c893707b424cc0ad04e5125e13181d2835707c40d54275829a125a138c275009609c224bc1c103d206aa24ac26b0669124e19282a709230f4c1d9c3dd0765123e17c82d104c60cd2246c1a904bd085610982150031) (q (ReplayFast.packedGroup 6 0x31c0ea81f503f60d6c2308467072a0524117816a801302a422f806708aa0ac42268009023601e2088c53908b50026226806708aa046c00440df898e1182004c0a908be0794226809d018e0d6c1ca83590672019c22a82b10012037a03cc0a908be113402d8005095e013423181ed03d2119c03c846080cf04a400980670a620382033c07b00ce004c0d984af08c603840d081110246111c0a0805508a106ce15682b902da02a422f846903ca113404e80c700b600141ad84b5072a08bc23384cf08c6131c064c0c908c102a622681b30152115408dc459023605ee09e845a81530aec29e81dd089a02a404b80a308a213bc22d40a9802a07740bd818f088e12bc113844d00b602a403a41e7818e016c1aa41dd889a031c02d81d503ee07ac2338463014a12bc1aa81eb08c612bc22681d503ee119c05280c7070a0d04115846502fe063422e84c5088d06ce22680c700b6036c0ea81f703d6119c23180a5095e12d4115818b08c905b60098544829f077c0d98460826f0014257804d03de118a094c01301c5031e063801301c2031c0948469020e05b2094c0c7002612b2063c455020a11a416e8455020a11a40fa846103f6119c07e84570206116c097825b089d030608284690173001425c409f84f6076c257838507320eec11a80b880e711a40638457093e0b242304003802e053c2a1846108d2000c22a80c7013d000e0c7844701d2114c060809e8003028c257800100060d041a2838d06c601dc0398227000e04a423484dd08be07641d784a9055a08ca001c4af006d000605184af0006000400f807308a60dac1b283c5072a0ab41d7845f057a11a4094c1dd020e12ca080c27f0136117c0ec81a303ce119206dc0050099032600281f3009902e625781ff08c211bc0eb82028157015401b40498a7612bc0f2810100920d6c0628395017202ac158845501ce0464226822f0a520f32055c10103ca12bc1ad8395015502e6257835b072a0ab4055c0c90899024e0f9800f08c2024c04fc2c908ad024e0f9846100e204e422d8107089a028c19d400f855a003c22a80e70a560b3c163812908b1003e15682b105be11a2002c09f08c612bc09b845f001e115400281db08ce02cc058844d08b6113c08d8093088e0aac054c0c5068e02aa049c13708be14fc0078455013e118c00281db08ce02cc22d844d023602b422880b109ce12bc14080b8800b027c23184af01521144002845b015e02cc22684e708ce024c1e7846481270adc2238137031a117a002c09f08c612bc06d844d001e115404f8463095e024c08184b306ea046c06f800509550ade0548451013e118c257813708be003c22a836908d20adc0c0845d0702040c22d80b305b6119c262846f04fe0f7a1c0c13708be060422e809f08c612bc1c04369813e118c257813708be003c22a8093020a12cc1a280ab898a0f62054c09f08c612bc0078455012602a40558369089912be02c83a481b704dc22f80db031e111a06dc4af001e036c22a44af826e117c1c083d9830211721c0c093078e131209bc44d013e118c0ec800f08aa024c29b845100b204dc1178467016602c41b4c45b09ce040c170c11b095504de04f84630a6e11440ec8059076a111c29a83a5013e118c049813706ca0dc40d64137801e115429682e107b1027e04f81a1088d027e04f845b015602bc0598451089a139c23380550326061c22e845f00421294281409f813e1132065c18708bd027e00784550236024c09b809f00ee113c0588467045608bc0658464826f003c22a811b0206024c1b48381026d0f6608d845a874b14dc22842e1812602bc059844d09ce1404233416d8a62116a025c2bb01c5003e226800f02da012a137c36b072a05c2007c0e1001e00e4025416d84de0ab415c82bb08d2117c0cd845d023214dc228852f03ca051402c854702da116c1c980af0166031427383cd08cd09be26680e28097113422c8141027a012c22841e78452147c13783a50725032e0c2845e819308bc0b8404b888e015422d80930096046405f807101ce114c22b82bb0572117c23481e509520d141ec404b888e015422d804b085611641708469020e151c22f82bb01c6032411380cb08ce079c25745478126041c0f284af045e119c05884e70955151608c80e08a8707e40bd454183e6119a29fc18d08c914f60c38462895303fc25941b9833606e422e805903ae068c23284a9073612c428b844c8a7702942264539827a116229bc14108b114d60d184648a67116c051844c8a63047c22c452f8342118a11ac1b5035508ce2788456819708cc11a80ca88df14bc23781bb08c514be0de81b708c113760fc84dd057a005c0bd452d812e08b403b452b89e20f1407d41c7838e06aa294c00702d5149e1858525859e0cd2286c05d014a01d21d1c38d07450e461c884fe851702f4145431d81460c1a177c057098909b6136840085370c74093426782f214320a9c30d02a50886177829a82d3099c0b482208a3b017404b851c82a309a40a8452386260c9224ac22d09ad0f6600f80368243039c0718121019501860308074871705240ef816c86a3006c01b40b9812e02e4039421587160d420d6c05907b101c606380e0805700ac038414f83e2053c0bd414d829a06b20a8c215044103961688494819303240bd8151002e04840724521814a) (ReplayFast.packedGroup 6 0x2741a08343069a00fc27581b5090211c4090814d090d070e0e080b58112130423540a5816a1122040c4cb014a031423a8061010211ca0e0c4bd089100e601c8448816b008405a41bf85de06dc0a384f9068506e6030847283670e4404e41a98342120a012c1bd0049064e014846a830306f40df83da82f7063423f40a5845a02920bcc18108fd05de1408169899202aa0b3c4430669058e0c1847e82c30534240415d831611fa0aac19b08f9054e117847082a3080c0da84f68273060423e4033833a1212018c0bd00820b441318139006200ca0a7c26b0a4d043e187810f0a1d006618580188003000401b408d85fa0c1404684d480c7077c259402b8122023c031802a8273081c0ae413783ae06dc1dd412186c60e3411781e30a52140a08bc1c30389044e26882be821311fc0f18486802708ec060801281af04dc0a84031808209ac2728031011d016e0bb83f0801f016c0078163001e016c27e849101960702018c0630061003e02d826b021202ec168804106420a8c007804d0942035c102800903e2084c163410980b61394020826b011e018c16880110062074206bc2ff0972142c00440cb832e067427e40b3884e0474216405b80d2033406b823b0166032c174832507a6016c0b482a88167042403480cd052602ca06bc069019a0fca00bc01701ad042603480bd04ca041607a84ba8197124c18983e48167124c1d58313029d029e10880b2811b0484093406d84b21112034c00d011a032c2018069082a034414980a70a220d5c1d58413082e0c4c11d806d081101a613480d1052613cc1d58493076e0ee411d82ed06220e5c1bf811700d2041426f815503521072065c08d01960422046c10901a20f9c05e8265052613cc1bd8493076201a417583a70a320232084c00d080503ce0a980f30261031e0bc82510171003616080c70272031c09880ed09e2042400682fd0a35031e08d80c70226053c063811306520f5c19f840d01ce1022089c30b04ca1492084c16702c2044a063c11b02120b0418980c682130b04167830b091a04241218174821305ec00682970626031c189832307a604240bd800d051e0834179417b862605ec16080c78836031a0bdc15506460f4c1cf837882ef090c200417587fa05cc1f140c381860a820b9c52307a20372065c3e707e2032c200417185aa108208ac1150649000600e801b000105b60c0823880db01b428a416982aa01a408240cb8486032a052c0550149057e14f83fa82bb058c0e94157863605e412684fa829f1034121840a8033006414c82168167093411b80b304ed038607083f4826f057c251406d84d20c0c036822282530fe411f83f081c308fc1f640c984960382060c0bd01920302065c15701960ba4175821f054903ee168804101f5048e16980c6823f07640b5411b859e054a021c043006d044604d80b6821f0a441d6410584d2089207ec0fd00ed040e0f281708203087404940ff843a009c0ae40a78622029a019c2d1006503f60f2826e81df05a418182cc81cf080417340e18422138a06fc10301fe11e206dc1d9094d0276027835080df08a428f4061813a0182036c06f00da0a72065c15704860882025c29104160e8402540c984ca0a3419340c7867a0c92060c265051502e618d823881530a5c2894025804a056410a803e814f090420c40a583b20ed204fc097016d024e0f1827d045205ac1d1824480f306b41b783c080e7017c1af406784020b8a02dc3b3065e0bc4153404b82ae0a92024c1f309d900ce10384968027004c1ff83ef047a0fda009c013062e0faa009c24307d10036167825c80130b440e74005850a0292001c34709890006000800300261152001c0db0006115c00081f103f2118416484688007012c22380e901de114a000c0db08be00240ea80030096111c00084550a6e114402a800508c600cc23481fb001a119c25880a7022100ce0258447020a03a4229845901de04f422b853300920cec02d40058096111c29b845100aa075400284cf03d203042338461013612cc25881730899003605c81f501be118a000c3330006075429582b908d20004231800d0749003e03880bf01f50036025844700aa136400640018096111c04984670092115c0008070801311640a080908007003c22a82ad000a019c231807308be000c22b80fd0012119c0fb804c8013060422e818b08ca012c223853b013d000e0c0804b00120014077804d006605d40bb8003003101ce0078455055a0ac416c846880cf02e423482b10195003e15683c509e2039c007846301f60b3c163819d0631003e15684f108ae0b64234801308be0124007846680b71504230404b833611740d084630a6e11440c7845f020206e40648466802b07641de401381b607e4039804a8003116408c811f089a000422d400d83261172004c0150152117c00481d5029d0026033846700f211340048097014604a2004c45902f611340048455018e016c17040098012113c0328015001a004c21580e101c60ad408740a583e6126203cc005095e01340f6846280cf029422a80130236019c03c82ad01c5046e052816d08a90296226811b0152117c091846905621134052822f018e016c03c84b48253114409f845a824704dc033c44d014a02a422f822f03cd00260048469000a04dc026800908d2113404e80a908be))) (q (q (ReplayFast.packedGroup 6 0x12c408f4007800a026c0008481003611b4003847d004e002c010819f030a112423f8055006e0d140314021890a0004240800708fa00140f0809b00160084224801b08da08740a38189012611fa00ac1530009002e0058005030e11fc1148032801701140058449003611b4003847d004e0004240800503c200dc1a08347071a0e1c253847f030a121413e84e880170004240800708fa051c002801b08da06240cf847f02021212003c005003611b423881950892007402a80370682048400540058002120400381df03ae11fc241800502fa11f2002c005000212040038485003611b400a8449003a02ac1a18337043a051c0d38158802b0004240800703be11fc0eb8024800f001c23d8099003611b400a8449003a015405580390686037c1a6803b01e211aa00ac1a1003611b424380150912001c23d8023093a02c4239805f08e20264002848509060a0403c803f02c611f201dc01b007a11b200ac00708f6041c04c801b08da0054224801d00aa00e61e380aa802b005423e800708f6041c0028485014a026402c8281079100960c48482802b0014242800708f60264083802108920054011c0590351005600084810132041c0a3801b08da087401384b3071205640dd801508d5008602a83c70041001e24384d3090e0004240800708d612fc244801581e20b2423c4005890e062c23f80010902006c236800504e2089c27f802308e100160cb847d0002120413c8283090600d40d18448800300042358005000d0006035800108ea00142418059035e07cc2438015013609fc05b402386ce135a00ac02308fa00541b8834505de11240bd836d090e04842384005833a0052000c015033a0054241815d08e20094011847d00021124177834106c6140c02484868003064c00a80010007067c0034001800a00ec011847d002a112402780010462121c04280c5000500062248227004611f400d846d08fe00041a0838d06c6129c023830708e10016011847d002a006c236847100ba0014243805100a611fc084803880a7061400a4051802a11c40028487003611b402e802308fa120c0ae81d90073140c117836b072a129a011c197002b00540118039030611f201cc05108e601bc243801b08da017c24283c106ba0d8c029402380de121c242847f002a006c236805108e6017c01c8154802b01bc243805108e6008c2358485034a005424181c700ea11fa037c3d5004611ac035c1cd0396059a028c05109061214011846b00d6121c0f981c908fa006c236847100ba0f041ae838d0a2e127c23f406b80a2120c011846b090a006c236827b010611d404d8059016e0dc41b280538a4211c200ac44900ae0052028c02306ee11aa011c485003611b4011805308ea01440358007090e01bc239827508fa0874238851d04f21412037c05308ea001c039848480a701bc2248485093e11fc04e8347070e0d0c19b8341071a06940298487003611b40038275050e11f4113821d028a129c0b7824701fe0794087406f8342001a035c1a500a61214028809b04fa001c05b819506e211f4258806f0101014e224804f002b1214240801b08da112400e8053090609ec0ed803706820d1c1a4838d070e0e0c10181b5011201ac00a4089871a076c13d848103e207d423f84890452040c157811f04920b5c192814b0142097a035c48500a6120c13d844903b6006c236801d006e0d241c1815080a7006c2368449003a014c01b8341071a09d42428015802a11f2029c443022d005603781ab08fd002e0be847e800f001c08e8448800f066c241847d0982112400d846d004602242428007043600940bd83db069e0e24258834b037a051406d801502b6002c18a80cf02160f2a012c01b08da0174238400787b60d3c1b0805300460094003806a81130f6c1a7836100a608741e080070049021600d846d044e14342384073803611b4042844900aa01cc13a847c810b006c238846d00be065423e83c106ba0d8c24a8081831211fa03ac01b08da017c13a847d007301bc1c783c0806b0bbc1ee8136805b061c2414021804202aa00dc03504f2006c235802d0112021423a8473012a020423e80750906016405b8371068a0bbc01c4075810211f400d846b011211d40428473012a00d413c81a10892008402a8168803700d413c807508fa12f4224809f08ea02d4241804f013a006c1a3848706e6044205ac09f08ea12f4224807508fa00d405a8191090902d60278279013a0d1c1b980b70986026424384d308f5027e05e8034807f025c04f822d007e0db2052c195090501d603a804f038101d601a827900ea121423880a5033e0634241847f03b20602052c27908921304241828908ea027c1b88345013901d611d80c1006b110c01a8075022e00d403a81e9041101d6240803508e206740c381a1090a11fc224822d00e9020601a8191032a05f4242844908fe11c41168275090201d60d984ff08d60e4c0628085037100d62388483006a1214052847d00ea11fc116819b0102112203ac0a5027100fe1c6836302d6001c03a401b80b2006c04e8343069a00fc27581b502c1029625e80a508ea120c05a8448814b11c40e08097090600d42428059004205da01ac483029a07040cb847d006a11d4260846b010a11cc04a80a4829b120c0e1847d033205fc241844900ae11fc044846b0036) (ReplayFast.packedGroup 5 0x4cc002402b8582003e201800f003e01a400183d307660334279400588220012014c265002603dc003803100d2101a013c2530041002600480c2804b0954010401f80120392009c3350013007c0048309061a0504009401f86620c3400f80290055007e00f82f505f60c24012812b027a009c01980d9024d009e00f800906160c24186840700d20344065804101c202ca012c30b004a110200fc331061a0412009c0bd002601b2004c01f001200b417a82fb024a04f414d401f805a0aec15c800902320ab411382fb05f202e4017801f004e068c2118429084a025c07e401f80120364184801f0067101c0758002803f0bec004802f003e009a017c141027e1382013c02d05760ae40048119055a089c21c843d087e10bc09e843b014603f200fc02d05760ae41138055003e10c421a8437027a07942198099020e0d4a00fc055003e002408c8227012e129403b4009805a0c2c17b8033001e103c1898009017e048c1334009805a00cc013804d05ee01a407d807104ce00bc0fa8008804f0cc405d802680670c24203402f85ee0bd425c8112805b0c2c18482c6800b107c002841480170454001c00b000600b4192830f080a00bc24780c6805f0c04034402d80b60ca2013c13b00fa023c07881348017002c194400784ae0082001c1570006009c1634003821a0df41088003063e0c340b280070119009e108831f0566093c0b6402581a2100a010c2c300421012011c2d500ce0f82010c2c50046008420140238632103c148850907660f0c16a82e480430a4428483b1073a037200ec507005d006e23b80e90895002e094801b003a057c11d800b01a6035406b401d825200741308526803b100c00dc12901e6003a00ac333010d002e077800c800f03240534005852a0b2a001c30b015100060018139000e121400d846d000a112400e80030002120410e81bf0059001e0c58002800b063c001c47f08e20014003822d090a00a4001846a800f11c4000848108fe13fc00d846d00ba00041c980c50a06018418e848708e611ec25f812f09e90016238847f0002120400d846d08920074002800709fd0016224847108fe089c117822d090e12140028475050a02b400d846d003a0004240847f0016120c02b803706820e341c582d504e61222005c00508ea0a1424d400787260e54062834900860c1a002c005000e120c13f8059000212040f0801b08da002c23f801508fa009c0a381b7006a080c224839b031a0e2425b8484802b05e4005c007000a120c04d800109020524005847d032e1214114811f07260dcc0d6400b800212040a48005000e120c13f805903c206dc101839b002a)) (q (ReplayFast.packedGroup 3 0x101402582c50805000600080bd0801000600182c5000a0b0c01380070002022c07a82d904e209b423b848b01a205c2000c003004e001c01081a3058a0b0c006800f01c6000400e827104da006a002c0030586009c0a1800d004204b4097832b058a001400a801700160022002c003004206740c58143015e01340138007001a09c4161801f000a0b6404881fd002206c2007c20f001b0094001400b80ca0862002c0f90025000e203800f023600ac007814f0052000c0ba800b07ae0cfc002800b07ae0cfc0738416800b05cc01140038052003c00183d3077e0ea4086813109b6053c16080ed00f601fc00680d50032) (ReplayFast.packedGroup 0 0x18021065a0004001802707f1000600180010586007c00683f107ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10975 : (runProg 5 (evenMask 217) (s10975,get4 s10975 0) p10975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z4798 u12 12) u63 63) u76 76) u90 90) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u78 := (R (R (R (R (R Z4750 u12 12) u14 14) u63 63) u76 76) u127 127)
  have u86 := (R (R (R (R (R Z4783 u12 12) u22 22) u63 63) u76 76) u127 127)
  have u93 := (R (R (R (R (R Z4825 u12 12) u29 29) u63 63) u76 76) u127 127)
  have u96 := (R (R (R (R (R Z4837 u12 12) u32 32) u63 63) u76 76) u127 127)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u56 := (R (R (R (R (R Z4902 u12 12) u63 63) u76 76) u120 120) u127 127)
  have good : Claims4 f s10975 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2044 56),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R u1 Z5 1)⟩,⟨(R u78 Z679 78),Z2472,(R Z7591 u28 28),(R u78 Z679 78)⟩,⟨(R u7 Z1145 7),(R u121 Z2957 121),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z3611,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩⟩,⟨⟨(R u1 Z39 1),Z2183,(R (R Z5856 u63 63) u127 127),(R u1 Z39 1)⟩,⟨(R u7 Z720 7),(R Z2556 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1376,Z3071,Z1376,Z1376⟩,⟨(R u116 (R u100 Z1863 100) 116),Z3713,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z2248,(R Z6362 u28 28),(R u86 (R u78 Z293 78) 86)⟩,⟨(R u65 Z843 65),(R u116 (R u100 Z2695 100) 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z3351,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z1951,Z3823,Z1951,Z1951⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z2386 126),Z6895,(R u1 Z398 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u100 Z1741 100),Z3415,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u7 Z1992 7),(R (R Z4802 u12 12) u76 76),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z2080 u72 72) u120 120),(R (R Z5463 u63 63) u127 127),(R u1 Z17 1)⟩,⟨(R u78 Z689 78),Z2498,(R Z7596 u28 28),(R u78 Z689 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u126 (R u121 Z2992 121) 126),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u100 Z1851 100),Z3635,(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩,⟨⟨(R u65 Z62 65),Z2194,Z6026,(R u65 Z62 65)⟩,⟨(R u71 Z733 71),(R (R (R Z2586 u52 52) u54 54) u58 58),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1427 96),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z3735,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z2267 u12 12) u36 36),(R Z6808 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u65 Z851 65),(R u53 Z2735 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z3359,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z1957,Z3830,Z1957,Z1957⟩⟩,⟨⟨Z440,(R u126 (R u78 Z2393 78) 126),Z6900,Z440⟩,⟨(R u20 Z973 20),(R u57 Z2939 57),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1755,Z3428,Z1755,Z1755⟩,⟨(R u71 Z2007 71),(R (R Z4859 u12 12) u76 76),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z2112 121),(R (R Z5502 u63 63) u127 127),(R u65 Z23 65)⟩,⟨(R (R u78 Z704 78) u94 94),(R u57 Z2509 57),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u121 Z1277 121),(R u57 Z3021 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1855 100),Z3645,(R u100 Z1855 100),(R u100 Z1855 100)⟩⟩,⟨⟨(R u65 Z70 65),Z2220,(R (R Z6194 u28 28) u75 75),(R u65 Z70 65)⟩,⟨(R u71 Z746 71),Z2632,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R u126 Z3205 126),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z3775,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R u7 Z336 7),(R u100 Z2273 100),Z6886,(R u7 Z336 7)⟩,⟨(R u26 (R u20 Z879 20) 26),(R u126 (R u86 Z2818 86) 126),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u65 Z1700 65),Z3380,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z1975,Z3858,Z1975,Z1975⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z2448 u109 109) u127 127),(R (R Z7217 u28 28) u75 75),(R (R Z490 u76 76) u90 90)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R u57 Z2946 57),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z1790 u3 3) u36 36),Z3471,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u71 Z2016 71),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z2131 u109 109),(R (R Z5760 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z713 7),(R u121 Z2541 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1341,(R u121 Z3048 121),Z1341,Z1341⟩,⟨(R u100 Z1859 100),Z3689,(R u100 Z1859 100),(R u100 Z1859 100)⟩⟩,⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z2239 u75 75),(R Z6310 u28 28),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z783 u12 12) u32 32),(R u116 Z2646 116),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z3326,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z1928,Z3783,Z1928,Z1928⟩⟩,⟨⟨(R u7 Z343 7),(R Z2291 u76 76),(R Z6891 u28 28),(R u7 Z343 7)⟩,⟨Z917,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z917,Z917⟩,⟨(R Z1734 u36 36),Z3388,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u7 Z1984 7),Z3866,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R Z519 u3 3),Z2454,(R Z7568 u28 28),(R Z519 u3 3)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R u121 Z2952 121),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u100 Z1799 100),Z3512,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2052 u36 36),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R u1 Z7 1)⟩,⟨(R u78 Z680 78),Z2485,(R Z7592 u28 28),(R u78 Z680 78)⟩,⟨(R u7 Z1146 7),(R u121 Z2961 121),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z1848 100),Z3613,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨(R u1 Z40 1),Z2185,(R Z5962 u75 75),(R u1 Z40 1)⟩,⟨(R u7 Z722 7),Z2560,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1390 u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z3725,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z2254,(R Z6410 u28 28),(R u7 Z304 7)⟩,⟨(R u65 Z845 65),(R u116 (R u100 Z2700 100) 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z3352,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z1952,Z3827,Z1952,Z1952⟩⟩,⟨⟨(R u65 Z418 65),(R u126 Z2388 126),Z6896,(R u65 Z418 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u100 Z1749 100),Z3422,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u7 Z1995 7),(R (R Z4806 u12 12) u76 76),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u57 Z2086 57),(R (R Z5472 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u78 Z699 78) u94 94),(R Z2503 u128 128),(R Z7767 u28 28),(R (R u78 Z699 78) u94 94)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u126 (R u121 Z2996 121) 126),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z3641,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩⟩,⟨⟨(R u65 Z63 65),Z2196,Z6030,(R u65 Z63 65)⟩,⟨(R u71 Z739 71),Z2611,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u116 Z3105 116),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z1919 u69 69) u109 109),Z3754,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩⟩,⟨⟨(R u71 Z331 71),Z2269,(R Z6845 u28 28),(R u71 Z331 71)⟩,⟨(R u65 Z853 65),(R (R (R u53 Z2740 53) u54 54) u61 61),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z3372,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z1959,Z3833,Z1959,Z1959⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R u126 (R u78 Z2394 78) 126),(R Z6961 u28 28),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R u57 Z2940 57),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R (R Z1787 u3 3) u36 36),Z3430,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u71 Z2010 71),(R (R Z4861 u12 12) u76 76),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2117 121),(R (R Z5724 u63 63) u127 127),(R u65 Z31 65)⟩,⟨Z705,(R u57 (R u53 Z2512 53) 57),Z705,Z705⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u57 Z3022 57),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z3647,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩⟩,⟨⟨Z87,Z2226,(R Z6198 u75 75),Z87⟩,⟨(R u71 Z751 71),(R Z2635 u52 52),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R u126 Z3207 126),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z3776,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R u7 Z338 7),(R u100 Z2276 100),Z6887,(R u7 Z338 7)⟩,⟨(R u86 Z897 86),Z2825,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1701 65),Z3382,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z1976,Z3859,Z1976,Z1976⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z2449 u109 109),(R Z7322 u28 28),(R (R Z514 u3 3) u12 12)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1791 u3 3),Z3472,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u71 Z2018 71),(R (R Z4869 u12 12) u76 76),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2145,(R (R Z5782 u63 63) u127 127),(R u1 Z36 1)⟩,⟨(R u7 Z714 7),(R u121 Z2542 121),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1358,(R u121 Z3058 121),Z1358,Z1358⟩,⟨(R u116 (R u100 Z1860 100) 116),Z3691,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩⟩,⟨⟨Z247,Z2242,Z6314,Z247⟩,⟨(R u96 (R u78 Z787 78) 96),(R u116 Z2649 116),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z3328,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z1931,Z3784,Z1931,Z1931⟩⟩,⟨⟨Z387,(R u45 Z2310 45),Z6892,Z387⟩,⟨(R u20 Z924 20),(R (R (R Z2874 u87 87) u117 117) u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1735 u36 36),Z3390,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u7 Z1986 7),Z3868,(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨Z599,Z2459,(R Z7588 u28 28),Z599⟩,⟨(R (R u86 Z1127 86) u94 94),(R u121 Z2953 121),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z1817 u67 67),Z3564,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u71 Z2023 71),(R (R Z4883 u12 12) u76 76),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u100 Z2057 100),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),(R u1 Z15 1)⟩,⟨(R u78 Z683 78),Z2487,(R Z7593 u28 28),(R u78 Z683 78)⟩,⟨(R u7 Z1148 7),(R u121 Z2962 121),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z1849 100),Z3620,(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩,⟨⟨(R u1 Z42 1),Z2188,Z6002,(R u1 Z42 1)⟩,⟨(R u7 Z723 7),(R (R (R Z2581 u52 52) u54 54) u58 58),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1391 u75 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z1871,Z3729,Z1871,Z1871⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z2264 u12 12) u36 36),(R Z6554 u28 28),(R u7 Z305 7)⟩,⟨(R u65 Z847 65),(R u116 (R u100 Z2706 100) 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z3353,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z1953,Z3828,Z1953,Z1953⟩⟩,⟨⟨(R u65 Z431 65),(R u126 (R u78 Z2390 78) 126),Z6897,(R u65 Z431 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 Z1752 100),Z3425,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u7 Z1996 7),(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 (R u45 Z2089 45) 57),(R (R Z5493 u63 63) u127 127),(R u65 Z21 65)⟩,⟨(R (R u78 Z701 78) u94 94),(R Z2506 u128 128),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u126 (R u121 Z2997 121) 126),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u100 Z1853 100),Z3642,(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩,⟨⟨(R u65 Z66 65),Z2198,Z6086,(R u65 Z66 65)⟩,⟨(R u71 Z740 71),Z2613,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1485 93),(R u116 Z3117 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3756,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u87 87),(R u100 Z2270 100),(R Z6884 u75 75),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u87 87)⟩,⟨Z864,(R u126 Z2815 126),Z864,Z864⟩,⟨(R u65 Z1692 65),Z3373,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z1960,Z3835,Z1960,Z1960⟩⟩,⟨⟨(R u78 Z473 78),(R u45 Z2402 45),(R Z7097 u28 28),(R u78 Z473 78)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R u57 Z2941 57),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R (R Z1788 u3 3) u36 36),Z3469,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u71 Z2012 71),(R (R Z4862 u12 12) u76 76),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2119 121),(R (R Z5737 u63 63) u127 127),(R u65 Z32 65)⟩,⟨(R u7 Z707 7),(R u57 (R u53 Z2518 53) 57),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u57 Z3032 57),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u100 Z1857 100),Z3651,(R u100 Z1857 100),(R u100 Z1857 100)⟩⟩,⟨⟨Z141,Z2232,(R Z6206 u75 75),Z141⟩,⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R u116 Z2643 116),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z1924,Z3780,Z1924,Z1924⟩⟩,⟨⟨(R u7 Z339 7),(R u100 Z2282 100),Z6888,(R u7 Z339 7)⟩,⟨(R u86 Z909 86),(R u56 (R u53 Z2826 53) 56),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1712,Z3385,Z1712,Z1712⟩,⟨Z1977,Z3860,Z1977,Z1977⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z2450 u109 109) u127 127),(R Z7413 u28 28),(R (R Z515 u3 3) u12 12)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R u121 Z2949 121),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u100 Z1792 100),Z3501,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u71 Z2019 71),(R (R Z4870 u12 12) u76 76),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2151,(R (R Z5801 u63 63) u127 127),(R u1 Z37 1)⟩,⟨(R u7 Z716 7),(R u121 Z2547 121),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1369,(R u121 Z3059 121),Z1369,Z1369⟩,⟨(R u116 (R u100 Z1861 100) 116),Z3696,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z2243,Z6322,(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨(R u96 (R u78 Z800 78) 96),Z2658,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z3333,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z1937,Z3789,Z1937,Z1937⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R u45 Z2318 45) u46 46) u61 61),Z6893,(R u1 Z389 1)⟩,⟨(R u20 Z926 20),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1736 u36 36),Z3412,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u7 Z1987 7),Z3875,(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z2461,(R Z7589 u28 28),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u7 Z1141 7),(R u121 Z2955 121),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z1845 100),Z3568,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2024,(R (R Z4884 u12 12) u76 76),Z2024,Z2024⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u100 Z2067 100),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R u1 Z16 1)⟩,⟨(R u78 Z687 78),Z2489,(R Z7594 u28 28),(R u78 Z687 78)⟩,⟨(R u7 Z1149 7),(R (R u121 Z2964 121) u125 125),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z3633,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩⟩,⟨⟨(R u1 Z44 1),Z2189,Z6014,(R u1 Z44 1)⟩,⟨(R u7 Z725 7),(R (R (R Z2582 u52 52) u54 54) u58 58),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1393 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u45 Z1873 45),Z3733,(R u45 Z1873 45),(R u45 Z1873 45)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z2266 u12 12) u36 36),Z6713,(R u7 Z315 7)⟩,⟨(R u65 Z849 65),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z3355,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z1954,Z3829,Z1954,Z1954⟩⟩,⟨⟨(R Z436 u75 75),(R u126 Z2391 126),Z6898,(R Z436 u75 75)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u100 Z1754 100),Z3427,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u7 Z1997 7),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 (R u45 Z2095 45) 57),(R (R Z5498 u63 63) u127 127),(R u65 Z22 65)⟩,⟨(R (R u78 Z702 78) u94 94),Z2507,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u121 Z1276 121),(R u57 Z3020 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z3644,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩⟩,⟨⟨(R u65 Z69 65),Z2207,(R Z6174 u75 75),(R u65 Z69 65)⟩,⟨(R u71 Z745 71),Z2630,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1487 93),(R Z3120 u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z3763,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z2271,Z6885,(R u7 Z335 7)⟩,⟨(R u26 Z873 26),(R u126 (R u86 Z2816 86) 126),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1698 65),Z3375,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z1974,Z3854,Z1974,Z1974⟩⟩,⟨⟨(R u78 Z484 78),(R Z2426 u63 63),Z7158,(R u78 Z484 78)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R u57 Z2945 57),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R Z1789 u3 3) u36 36),Z3470,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u71 Z2013 71),(R (R Z4866 u12 12) u76 76),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2123 121),(R (R Z5746 u63 63) u127 127),(R u65 Z33 65)⟩,⟨(R u7 Z710 7),(R u121 Z2535 121),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z3033 57),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z3677,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R Z2238 u75 75),(R Z6230 u75 75),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R (R Z780 u12 12) u14 14),(R u116 Z2645 116),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R (R Z1578 u32 32) u63 63),Z3317,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z1925,Z3782,Z1925,Z1925⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z2285 100),Z6889,(R u7 Z341 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R u56 Z2832 56),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1729,Z3386,Z1729,Z1729⟩,⟨(R u7 Z1981 7),Z3862,(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z2451 u109 109) u127 127),(R Z7528 u28 28),(R (R Z518 u3 3) u12 12)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R u121 Z2951 121),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u100 Z1796 100),Z3505,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u71 Z2021 71),(R (R Z4874 u12 12) u76 76),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2157 u46 46) u58 58),(R (R Z5846 u63 63) u127 127),(R u1 Z38 1)⟩,⟨(R u7 Z719 7),(R u121 Z2548 121),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1372,(R u121 Z3060 121),Z1372,Z1372⟩,⟨(R u100 Z1862 100),Z3708,(R u100 Z1862 100),(R u100 Z1862 100)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z2245,Z6346,(R (R Z269 u5 5) u14 14)⟩,⟨(R u65 Z840 65),Z2665,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u88 Z1640 88) 96),Z3335,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z3803,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R u45 Z2320 45) u46 46) u61 61),Z6894,(R u1 Z392 1)⟩,⟨(R Z943 u3 3),(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u100 Z1740 100),Z3413,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u7 Z1990 7),Z3881,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z2463,(R Z7590 u28 28),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u7 Z1143 7),(R u121 Z2956 121),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z1846 100),Z3570,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2030,(R (R Z4887 u12 12) u76 76),Z2030,Z2030⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10975 ok10975)
