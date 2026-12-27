import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s14439 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1117024657037197402) (lf 286725) (lf 286725)) (lf 855785096216887446) (lf 140203907735727) (lf 139646433181720)) (node (node (lf 1695879) (lf 8191075027137100775446) (lf 1695879) (lf 1695879)) (lf 1613893) (lf 69826907979838) (lf 98962489688116)) (node (lf 1318945) (lf 16040714439) (lf 1144013270727770164) (lf 109956800544840)) (node (lf 24741830492172) (lf 15369789603) (lf 139646433148939) (lf 128649974775884))) (node (node (node (lf 1597587) (lf 9150639029324633423974) (lf 1597587) (lf 1597587)) (lf 34638576115755) (lf 62129789599792) (lf 900814489111822380)) (node (node (lf 14027202705) (lf 972874287273082912) (lf 14027202705) (lf 14027202705)) (lf 98531217785703672605851654) (lf 3211535) (lf 9372026952319524274228)) (node (lf 125905692565667) (lf 6107603027) (lf 1116998269764829248) (lf 1117002666804412488)) (node (lf 12819226795) (lf 125909249589412) (lf 1080989264223535204) (lf 131948912230484))) (node (node (node (lf 581639) (lf 972865489569316872) (lf 581639) (lf 581639)) (lf 17114341567) (lf 2023635) (lf 9150422829054728552500)) (node (node (lf 10256524826167014998022) (lf 972885283060613162) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 57729796874249) (lf 3187075) (lf 1116994970223116346)) (node (lf 12416508069) (lf 16644776136) (lf 9060384844) (lf 1035937872303882312)) (node (lf 16174686381) (lf 57731273498697) (lf 98961818288152) (lf 1144042956669141076))) (node (node (node (lf 9887652990688889487364) (lf 972870987395973132) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 106115691389089) (lf 17114783975) (lf 1116991671688069172)) (node (node (lf 1319061) (lf 122060287705182) (lf 1319061) (lf 1319061)) (lf 43985633099844) (lf 94567328809004) (lf 1116998268757901376)) (node (lf 90068884478223274941366282) (lf 14966964382) (lf 136348502523988) (lf 6040485964)) (node (lf 1466531) (lf 130857656139978) (lf 139646433067032) (lf 1053968763756265558)))) (node (node (node (node (lf 1106053) (lf 1117021358502264928) (lf 1106053) (lf 1106053)) (lf 1107989974287171734) (lf 140203773485263) (lf 1080989262411497496)) (node (node (lf 7600842271574581133446) (lf 118759605059606) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 55530505183301) (lf 140204243271870) (lf 1053941275965521972)) (node (lf 105563922088080) (lf 62127843418185) (lf 102263910252602) (lf 1035937872303718472)) (node (lf 792728653582860428) (lf 15772442819) (lf 126453166162010) (lf 1080989262411497548))) (node (node (node (lf 4630683653) (lf 9372063008604333998182) (lf 4630683653) (lf 4630683653)) (lf 105015911276699) (lf 16175186096) (lf 94564040474668)) (node (node (lf 10134659219) (lf 8191246169420499304480) (lf 10134659219) (lf 10134659219)) (lf 8486430125394151096454) (lf 3244315) (lf 900822185693216826)) (node (lf 15369347237) (lf 5704925252) (lf 109960491597896) (lf 1026930672914841672)) (node (lf 1450033) (lf 57731273252903) (lf 1117019160754192486) (lf 131948912263252))) (node (node (node (lf 1630343) (lf 972874285662470152) (lf 1630343) (lf 1630343)) (lf 12819325087) (lf 1728691) (lf 900818887158333492)) (node (node (lf 18143619768341) (lf 118759605272624) (lf 18143619768341) (lf 18143619768341)) (lf 114912455598217) (lf 9328820248) (lf 9372062984415078187066)) (node (lf 12416508041) (lf 51683154083914) (lf 125353654517836) (lf 8486529204579442917448)) (node (lf 16174817457) (lf 66528037642341) (lf 1116994970222805016) (lf 126450683035734))) (node (node (node (lf 774698310208405636) (lf 101164465848332) (lf 774698310208405636) (lf 774698310208405636)) (lf 106115624206496) (lf 8121139304) (lf 98962489638964)) (node (node (lf 6375612447) (lf 999917877283504190) (lf 6375612447) (lf 6375612447)) (lf 6376005711) (lf 1116987274916986924) (lf 1035933474257289280)) (node (lf 129205167055019) (lf 6510329936) (lf 9060483158) (lf 131948912214092)) (node (lf 1482805) (lf 1957999) (lf 139646433132568) (lf 1117021358502264918)))) (node (node (node (node (lf 1597573) (lf 8855473108646722584676) (lf 1597573) (lf 1597573)) (lf 1581241) (lf 9372026984762365821102) (lf 1117021358502264856)) (node (node (lf 5436088337) (lf 7453205266386399789082) (lf 5436088337) (lf 5436088337)) (lf 55531042021381) (lf 3187075) (lf 8855464075059188760628)) (node (lf 11476983971) (lf 132505178546321) (lf 1116994971498381370) (lf 1144024264971223112)) (node (lf 3288719403) (lf 57731139018789) (lf 136347495645195) (lf 1117019159478976588))) (node (node (node (lf 11074117765) (lf 972854494452875272) (lf 11074117765) (lf 11074117765)) (lf 104466155389082) (lf 974947) (lf 1116987273641672748)) (node (node (lf 14161207443) (lf 972870989006585892) (lf 14161207443) (lf 14161207443)) (lf 57729259987013) (lf 3178801) (lf 8486403096093294919738)) (node (lf 125906229502117) (lf 52232641372183) (lf 1026930672914726923) (lf 109957605965896)) (node (lf 11215908654132681342992) (lf 131407143297191) (lf 1117021359777448042) (lf 128649974775892))) (node (node (node (lf 221195) (lf 972885280778911752) (lf 221195) (lf 221195)) (lf 17114325167) (lf 8121147495) (lf 8412616116499787612212)) (node (node (lf 1269787) (lf 118760007991358) (lf 1269787) (lf 1269787)) (lf 972891882211819656) (lf 126452897726488) (lf 9150485886046581620800)) (node (lf 96768164659336) (lf 423388398255423514) (lf 139647037456460) (lf 8855473093253559795784)) (node (lf 3959857203) (lf 1925227) (lf 109956800512024) (lf 125351037239382))) (node (node (node (lf 1302673) (lf 828750302298767380) (lf 1302673) (lf 1302673)) (lf 13624713411) (lf 16712122584) (lf 1144013269855010868)) (node (node (lf 12819112095) (lf 118760409989188) (lf 12819112095) (lf 12819112095)) (lf 14027448523) (lf 98965106982964) (lf 1053947873035239488)) (node (lf 8633913991695816810634) (lf 1859683) (lf 126453166162006) (lf 6443155532)) (node (lf 101716973625493) (lf 69826438324327) (lf 126450683002904) (lf 1144050653250650198)))) (node (node (node (node (lf 1204363) (lf 9150639028225121796196) (lf 1204363) (lf 1204363)) (lf 136902151184565) (lf 62129856913489) (lf 810742496966901804)) (node (node (lf 10805715081) (lf 972867690203217952) (lf 10805715081) (lf 10805715081)) (lf 109964384813188) (lf 3178761) (lf 9371981916323250487348)) (node (lf 55528894341157) (lf 1080978823360086160) (lf 105562176700480) (lf 1026930672914825288)) (node (lf 11879702699) (lf 125909316706469) (lf 128651921014880) (lf 6040502356))) (node (node (node (lf 13221798021) (lf 828744803935240200) (lf 13221798021) (lf 13221798021)) (lf 12953575611) (lf 811059) (lf 9150638997438796218412)) (node (node (lf 46732801155093) (lf 972874287944171562) (lf 46732801155093) (lf 46732801155093)) (lf 57729259986953) (lf 3293511) (lf 1116994970222952506)) (node (lf 10847144907794593103878) (lf 16644776136) (lf 1080973870792310856) (lf 1080973869248626760)) (node (lf 16174686383) (lf 1108012517094375590) (lf 1144050653854679160) (lf 1053968763756265556))) (node (node (node (lf 1269899) (lf 118756383457288) (lf 1269899) (lf 1269899)) (lf 35738356162593) (lf 7986798679) (lf 98961684267060)) (node (node (lf 12550660251) (lf 118760544862278) (lf 12550660251) (lf 12550660251)) (lf 113263322349706) (lf 139647037456408) (lf 1116998268757835840)) (node (lf 1400875) (lf 69825498701915) (lf 125353654517844) (lf 9371999941716876279880)) (node (lf 12550840499) (lf 60480320978986) (lf 1117002666804314136) (lf 1035953265466703958))) (node (node (node (lf 1433739) (lf 118759605043220) (lf 1433739) (lf 1433739)) (lf 14161600707) (lf 2089087) (lf 1053941275965440052)) (node (node (lf 14966579355) (lf 118761215295568) (lf 14966579355) (lf 14966579355)) (lf 13893198023) (lf 1080962874132037643) (lf 9150611986836148224064)) (node (lf 26941055131661) (lf 7181459523) (lf 136347495612427) (lf 6443188300)) (node (lf 101167217803412) (lf 132507192090799) (lf 6443188248) (lf 1117018059967332442))))) (node (node (node (node (node (lf 548869) (lf 1144050653250650202) (lf 548869) (lf 548869)) (lf 1107989974287270054) (lf 140203773485287) (lf 136347495694360)) (node (node (lf 1433759) (lf 972867689532129302) (lf 1433759) (lf 1433759)) (lf 46734412128323) (lf 69826371108926) (lf 1080962874132348980)) (node (lf 53330676293657) (lf 16040845519) (lf 102263910137914) (lf 109956934762568)) (node (lf 97318390292645) (lf 15772475619) (lf 139647305891926) (lf 136347495694412))) (node (node (node (lf 1597603) (lf 9371999958209550696550) (lf 1597603) (lf 1597603)) (lf 34638576050203) (lf 62129386946608) (lf 9150485875051465343020)) (node (node (lf 1543675923) (lf 118759605141536) (lf 1543675923) (lf 1543675923)) (lf 127007083520195) (lf 3260687) (lf 9372062981116543303732)) (node (lf 125906229436579) (lf 6107619411) (lf 1116998270033264704) (lf 1144024264971288648)) (node (lf 16040452267) (lf 15369535652) (lf 1144039659006836836) (lf 136347495612500))) (node (node (node (lf 1122439) (lf 8191075019440519381000) (lf 1122439) (lf 1122439)) (lf 140200686117039) (lf 2023603) (lf 864790090541957172)) (node (node (lf 84023517438318590189256710) (lf 891806191687614506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 114912455614661) (lf 3219847) (lf 9150611983537613340730)) (node (lf 11208532105) (lf 16644776136) (lf 9328820300) (lf 1053952271081799752)) (node (lf 132504104607917) (lf 66528037642343) (lf 1035926877187244056) (lf 1117024657037197396))) (node (node (node (lf 9887797105876965343236) (lf 828759097855049740) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 106115691323553) (lf 2089207) (lf 1144013269854945332)) (node (node (lf 1319053) (lf 14497022056) (lf 1319053) (lf 1319053)) (lf 43985633099788) (lf 94567328858156) (lf 1144019866924777536)) (node (lf 102816082665643) (lf 17047478430) (lf 136348770959444) (lf 6443139148)) (node (lf 1466515) (lf 130857656139946) (lf 6040485912) (lf 1080990361923141718)))) (node (node (node (node (lf 1138821) (lf 1144042956669141088) (lf 1138821) (lf 1138821)) (lf 1107989973884518550) (lf 140203773452495) (lf 1117018059967332376)) (node (node (lf 3288473613) (lf 999900282413105174) (lf 3288473613) (lf 3288473613)) (lf 55531042054213) (lf 140204243140798) (lf 1116991671688233012)) (node (lf 3422904355) (lf 62128917192781) (lf 1026922978950807610) (lf 1053952271081635912)) (node (lf 96768634470540) (lf 15772442787) (lf 128652189450330) (lf 1117018059967332428))) (node (node (node (lf 10000343173) (lf 9150666053121420951658) (lf 10000343173) (lf 10000343173)) (lf 105015911211163) (lf 132507124760752) (lf 1116987273641623596)) (node (node (lf 12013707411) (lf 972888580924456992) (lf 12013707411) (lf 12013707411)) (lf 1035941177349128326) (lf 3162407) (lf 900822185827434554)) (node (lf 12148056197) (lf 5704925204) (lf 109960223178824) (lf 1035937872303800392)) (node (lf 35737416622125) (lf 61029808136231) (lf 1144040758250029158) (lf 136347495645268))) (node (node (node (lf 9740205138888510980100) (lf 118759604944904) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 17114325179) (lf 135255098540210) (lf 900818887292551220)) (node (node (lf 13745439023113) (lf 999900284157935664) (lf 13745439023113) (lf 13745439023113)) (lf 119311039013001) (lf 9060401176) (lf 900825484228100160)) (node (lf 12416589989) (lf 51683154083866) (lf 131950724382796) (lf 8634103157169387765832)) (node (lf 16174686353) (lf 62129454227529) (lf 1116998268757737496) (lf 128649974726742))) (node (node (node (lf 81605370723245044590002182) (lf 828744804740546580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 106115221553312) (lf 8121139304) (lf 1053941275965423668)) (node (node (lf 2080595991) (lf 972886384317087812) (lf 2080595991) (lf 2080595991)) (lf 7449747535) (lf 98965375254580) (lf 1116998268757917760)) (node (lf 129205167022243) (lf 6510329888) (lf 9328918614) (lf 136347495596108)) (node (lf 3557179428) (lf 62129856929895) (lf 6040502296) (lf 1144042956669141078)))) (node (node (node (node (lf 1204359) (lf 9150621013826612281444) (lf 1204359) (lf 1204359)) (lf 16711688377) (lf 9372026984762097385646) (lf 1117024657037197336)) (node (node (lf 5436219409) (lf 828759098794573850) (lf 5436219409) (lf 5436219409)) (lf 125907571876035) (lf 3195139) (lf 9150611980239078457396)) (node (lf 12013887651) (lf 131955422773448) (lf 105562445021248) (lf 109956934828104)) (node (lf 3288719399) (lf 57181383442500) (lf 136348770959450) (lf 1117021358502264908))) (node (node (node (lf 13221601413) (lf 828743704423596040) (lf 13221601413) (lf 13221601413)) (lf 102816283967642) (lf 974931) (lf 1144008871808548908)) (node (node (lf 12013756563) (lf 972874287541518372) (lf 12013756563) (lf 12013756563)) (lf 40136939708425) (lf 3211569) (lf 8633977048683239768122)) (node (lf 125905692565637) (lf 531476438915366982) (lf 1026930675532202056) (lf 1026930672914874440)) (node (lf 11216124826914795126800) (lf 1108016365720846534) (lf 1144042957273284714) (lf 136347495694420))) (node (node (node (lf 352267) (lf 972886380290555912) (lf 352267) (lf 352267)) (lf 17114325151) (lf 8121147479) (lf 8633977045384704884788)) (node (node (lf 50031738740763) (lf 104465953521726) (lf 50031738740763) (lf 50031738740763)) (lf 1663051) (lf 131950724382744) (lf 9371846814931498893376)) (node (lf 101166211170440) (lf 1826911) (lf 9328869460) (lf 9150620998433449492552)) (node (lf 3557187619) (lf 61030076801099) (lf 109956934729752) (lf 126450683084886))) (node (node (node (lf 1433745) (lf 972865490374623252) (lf 1433745) (lf 1433745)) (lf 14161584323) (lf 16712122552) (lf 98962087002164)) (node (node (lf 14966595743) (lf 972891882009526342) (lf 14966595743) (lf 14966595743)) (lf 14027448519) (lf 98965375418420) (lf 1116998268757950528)) (node (lf 8633913990596238000266) (lf 6913040483) (lf 131950455947350) (lf 125351037157452)) (node (lf 101167217918116) (lf 132507192090855) (lf 131948912230424) (lf 128649974775898)))) (node (node (node (node (lf 1335435) (lf 9150666049822886068324) (lf 1335435) (lf 1335435)) (lf 16711622837) (lf 62129454063665) (lf 9150395803058917769260)) (node (node (lf 14026940553) (lf 972868789714862112) (lf 14026940553) (lf 14026940553)) (lf 125357547602052) (lf 3178765) (lf 9150639001836842729524)) (node (lf 11611185315) (lf 131955422724240) (lf 105562445135936) (lf 1035937872303784008)) (node (lf 12819243183) (lf 15369781444) (lf 136348502524000) (lf 6443155540))) (node (node (node (lf 73735) (lf 972859992011096072) (lf 73735) (lf 73735)) (lf 140200686117051) (lf 679987) (lf 9150666019036560490540)) (node (node (lf 12147925139) (lf 909828291207708714) (lf 12147925139) (lf 12147925139)) (lf 57729796874309) (lf 3162443) (lf 1116994970223018042)) (node (lf 1368227) (lf 1777864) (lf 1117002667811340360) (lf 1117002666804461640)) (node (lf 132504104607919) (lf 1108016365720617126) (lf 1144050654123114616) (lf 1117019159478976596))) (node (node (node (lf 1400971) (lf 972859992279531532) (lf 1400971) (lf 1400971)) (lf 4362584112) (lf 17114800375) (lf 98962086920244)) (node (node (lf 12550627475) (lf 118760813297738) (lf 12550627475) (lf 12550627475)) (lf 128656485138570) (lf 139647305891864) (lf 1144019866924712000)) (node (lf 58827831877675) (lf 69825498701911) (lf 126453166162004) (lf 9150666034429723279432)) (node (lf 12148170915) (lf 58830449360938) (lf 5637767192) (lf 1080989262411497558))) (node (node (node (lf 1695883) (lf 972891878654083092) (lf 1695883) (lf 1695883)) (lf 15235342531) (lf 69826438225983) (lf 1080962874132316212)) (node (lf 12819095703) (lf 14966972619) (lf 1080962875944468532) (lf 9371981922920320254016)) (node (lf 24741897609229) (lf 15504023779) (lf 136348770959446) (lf 128649974726732)) (node (lf 12416606375) (lf 140203907735783) (lf 126450683035672) (lf 1117019159478976602))))) (node (node (node (node (node (lf 548899) (lf 1117018059967332448) (lf 548899) (lf 548899)) (lf 1107989974287270038) (lf 131407411994831) (lf 139646433230872)) (node (node (lf 1695903) (lf 972868789043773462) (lf 1695903) (lf 1695903)) (lf 55531042021443) (lf 140203773386943) (lf 1116991671688183860)) (node (lf 12953329823) (lf 1712209) (lf 102263910203450) (lf 109957203198024)) (node (lf 97318390292621) (lf 15504007363) (lf 9060483162) (lf 139646433230924))) (node (node (node (lf 7158066364012550996100) (lf 9150666050922397696102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 32439015923739) (lf 132507191877809) (lf 94563771973676)) (node (node (lf 3422724115) (lf 972881983854592032) (lf 3422724115) (lf 3422724115)) (lf 127007486189767) (lf 3227927) (lf 9150449853951027707962)) (node (lf 12148121765) (lf 14161559698) (lf 109960491532360) (lf 109957203279944)) (node (lf 12819226791) (lf 61029942616135) (lf 1080990363735162982) (lf 139646433149012))) (node (node (node (lf 1237127) (lf 972867688592605192) (lf 1237127) (lf 1237127)) (lf 140200686117023) (lf 1859795) (lf 9150449850652492824628)) (node (node (lf 10671546515) (lf 118758665158698) (lf 10671546515) (lf 10671546515)) (lf 119310502125765) (lf 109960223064088) (lf 9150639005135377612858)) (node (lf 12416589991) (lf 52232909840411) (lf 9328869452) (lf 1117002666804510792)) (node (lf 132503030833297) (lf 62129454243913) (lf 1116991671687872536) (lf 1144050653250650196))) (node (node (node (lf 11611021453) (lf 972874285930905612) (lf 11611021453) (lf 11611021453)) (lf 106115624272048) (lf 2023655) (lf 98961818550324)) (node (node (lf 87971266199692) (lf 130856380727406) (lf 87971266199692) (lf 87971266199692)) (lf 42336164282380) (lf 1026915282369413164) (lf 105559156768832)) (node (lf 129204361732267) (lf 139652943691934) (lf 139647037456468) (lf 126450682986572)) (node (lf 12550824099) (lf 130857655943338) (lf 126450682986520) (lf 1117019159478976598)))) (node (node (node (node (lf 1204357) (lf 1117024657037197408) (lf 1204357) (lf 1204357)) (lf 12953526453) (lf 9372026984762366017742) (lf 1080990361923141656)) (node (node (lf 3288473609) (lf 972881983183503382) (lf 3288473609) (lf 3288473609)) (lf 55531042086981) (lf 140203706269886) (lf 1144013269855109172)) (node (lf 11476967587) (lf 62128917192777) (lf 1035930178205564986) (lf 1080973869248512072)) (node (lf 95119165653132) (lf 8634112179769926238370) (lf 131950724382810) (lf 1053968763756265548))) (node (node (node (lf 11074084997) (lf 9372063010803357253738) (lf 11074084997) (lf 11074084997)) (lf 104466155454634) (lf 132507124760752) (lf 1144008871808499756)) (node (node (lf 14161191059) (lf 999917875270238240) (lf 14161191059) (lf 14161191059)) (lf 1646665) (lf 3309863) (lf 900822186095870010)) (node (lf 15369412773) (lf 46734747664404) (lf 1026930672914726919) (lf 1080973869248593992)) (node (lf 35737416605713) (lf 131407143526599) (lf 1144040758518464614) (lf 139646433181780))) (node (node (node (lf 900799099506311300) (lf 999900281473581064) (lf 900799099506311300) (lf 900799099506311300)) (lf 140200551866543) (lf 2023543) (lf 900818887560986676)) (node (node (lf 18143619768329) (lf 101166881767472) (lf 18143619768329) (lf 18143619768329)) (lf 936859236700815496) (lf 9328869400) (lf 900825484630753344)) (node (lf 11879620745) (lf 51683154018330) (lf 136348502523980) (lf 8855464086054305038408)) (node (lf 132504104607889) (lf 66527500738633) (lf 1144019866924613656) (lf 136347495645270))) (node (node (node (lf 1187979) (lf 972859992816402452) (lf 1187979) (lf 1187979)) (lf 5033746499) (lf 991350) (lf 1080962874132299828)) (node (node (lf 6375858207) (lf 972891881875308612) (lf 6375858207) (lf 6375858207)) (lf 5302214727) (lf 98965106901044) (lf 1144019866924793920)) (node (lf 6862972516324592599178) (lf 53332622835744) (lf 125353386082390) (lf 139646433132620)) (node (lf 3557179412) (lf 69826572574827) (lf 6443155480) (lf 1117024657037197398)))) (node (node (node (node (lf 1335431) (lf 9371981942711529554020) (lf 1335431) (lf 1335431)) (lf 2039993) (lf 9372022478413690945710) (lf 1144050653250650136)) (node (node (lf 11879456909) (lf 118759605092378) (lf 11879456909) (lf 11879456909)) (lf 125907571875973) (lf 3260675) (lf 8855473082258443518004)) (node (lf 15235113123) (lf 114912791167120) (lf 105562445086784) (lf 109957203263560)) (node (lf 4228259887) (lf 57181383442468) (lf 139647037456474) (lf 1117024657037197388))) (node (node (node (lf 11074183301) (lf 972858892499451912) (lf 11074183301) (lf 11074183301)) (lf 1564735) (lf 974899) (lf 1116987273641721900)) (node (node (lf 1220629) (lf 118759605190694) (lf 1220629) (lf 1220629)) (lf 57729796874311) (lf 3277107) (lf 8855337977568157040698)) (node (lf 125906229436549) (lf 531476438915366934) (lf 1035937874518523976) (lf 1035937872303833160)) (node (lf 132503030849709) (lf 1108016365720846502) (lf 1117024658043895920) (lf 139646433230932))) (node (node (node (lf 614411) (lf 972891877848776712) (lf 614411) (lf 614411)) (lf 9371810785588751483038) (lf 8523800679) (lf 9150485879449511854132)) (node (node (lf 50031738707987) (lf 118760410644548) (lf 50031738707987) (lf 50031738707987)) (lf 58829979623499) (lf 136348502523928) (lf 105558754033728)) (node (lf 101166882275464) (lf 53332690034775) (lf 9060483156) (lf 8855491107652069310536)) (node (lf 11289668610479358230546) (lf 61030076604459) (lf 109957203165208) (lf 136347495694422))) (node (node (node (lf 1695889) (lf 8191075026037589147668) (lf 1695889) (lf 1695889)) (lf 15235326147) (lf 136905708208312) (lf 98962489655348)) (node (node (lf 10671579287) (lf 999917877820375110) (lf 10671579287) (lf 10671579287)) (lf 14966989007) (lf 1026919680415924276) (lf 1144019866924826688)) (node (lf 8633913991695749628042) (lf 7181475939) (lf 136347495612423) (lf 136347495612492)) (node (lf 101167217918100) (lf 140203907735787) (lf 136347495612440) (lf 136347495694426)))) (node (node (node (node (lf 1597579) (lf 9372026978707803340900) (lf 1597579) (lf 1597579)) (lf 16711688377) (lf 62129789796432) (lf 9150422824656682041388)) (node (node (lf 11879587985) (lf 8191102054232423186464) (lf 11879587985) (lf 11879587985)) (lf 125357748953220) (lf 3195149) (lf 9371999930721760002100)) (node (lf 12148056227) (lf 1728595) (lf 1026926277485690944) (lf 1053952271081701448)) (node (lf 16040468655) (lf 15369781412) (lf 136347495694347) (lf 126450683002964))) (node (node (node (lf 188423) (lf 8191029983444245594120) (lf 188423) (lf 188423)) (lf 12953575599) (lf 64877763379250) (lf 9372062976718496792620)) (node (node (lf 12147925125) (lf 118759605223466) (lf 12147925125) (lf 12147925125)) (lf 44535120437257) (lf 3285391) (lf 102261024538682)) (node (lf 1892519) (lf 2031833) (lf 1117002668079775816) (lf 1144024264971337800)) (node (lf 12953460909) (lf 62129454243941) (lf 1116987273641295896) (lf 1144040757645852756))) (node (node (node (lf 1663115) (lf 972865489837752332) (lf 1663115) (lf 1663115)) (lf 4362584096) (lf 16712130791) (lf 98962489573428)) (node (node (lf 837756402512576650) (lf 111063023288394) (lf 837756402512576650) (lf 837756402512576650)) (lf 1053955576127045770) (lf 837764098019508268) (lf 105559156752448)) (node (lf 58827831894059) (lf 69825364451415) (lf 128652189450324) (lf 9372062992111659581512)) (node (lf 12148170899) (lf 131407411962027) (lf 126450682920984) (lf 1117018059967332438))) (node (node (node (lf 1302663) (lf 828750302432985110) (lf 1302663) (lf 1302663)) (lf 14161633475) (lf 69826908110942) (lf 1116991671688151092)) (node (lf 14966579351) (lf 16040714443) (lf 1116991672695062580) (lf 9150639008433912496192)) (node (lf 26941055082509) (lf 15772459235) (lf 139646433148935) (lf 136347495645260)) (node (lf 12819308711) (lf 132507192058031) (lf 128649974726680) (lf 1144040757645852762))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1107986675349635222) (lf 131407411994799) (lf 1035953265466703896)) (node (node (lf 1695919) (lf 972874286601994262) (lf 1695919) (lf 1695919)) (lf 46734412161093) (lf 140204243271902) (lf 1144013269855060020)) (node (lf 12953329809) (lf 53331750395977) (lf 102263641784378) (lf 1026930672914759752)) (node (lf 96768634470564) (lf 15504007331) (lf 125353654517850) (lf 1035953265466703948))) (node (node (node (lf 2483134469) (lf 9372026979807314968678) (lf 2483134469) (lf 2483134469)) (lf 34088820293674) (lf 16175186128) (lf 1116987273641558060)) (node (node (lf 1812127763) (lf 972886381901168672) (lf 1812127763) (lf 1812127763)) (lf 927851487757353094) (lf 3277079) (lf 900822185156345914)) (node (lf 11611185285) (lf 46734814781461) (lf 109960223162440) (lf 109957605933128)) (node (lf 16040583343) (lf 61029942616103) (lf 1117019160485757030) (lf 6443188308))) (node (node (node (lf 1368199) (lf 972868788104249352) (lf 1368199) (lf 1368199)) (lf 12819325103) (lf 1859763) (lf 900818886621462580)) (node (node (lf 86871553228934) (lf 909828291610361904) (lf 86871553228934) (lf 86871553228934)) (lf 110514274869385) (lf 9328754712) (lf 9150666026733141884986)) (node (lf 11879637129) (lf 50033349713947) (lf 9060483148) (lf 1144024264971386952)) (node (lf 12953460881) (lf 66527500755017) (lf 102260353220632) (lf 6443188310))) (node (node (node (lf 11610988677) (lf 118759604977676) (lf 11610988677) (lf 11610988677)) (lf 106115624272032) (lf 2039929) (lf 98962086985780)) (node (node (lf 4228128799) (lf 1071978769453793374) (lf 4228128799) (lf 4228128799)) (lf 43985633050636) (lf 1080958477897957420) (lf 1026926274868330560)) (node (lf 129205167038635) (lf 139652943691934) (lf 139647305891924) (lf 128649974677580)) (node (lf 12550824083) (lf 129207784521898) (lf 136347495596056) (lf 1144040757645852758)))) (node (node (node (node (lf 1335429) (lf 1144050653250650208) (lf 1335429) (lf 1335429)) (lf 1515701) (lf 9372026984762366017710) (lf 1117019159478976536)) (node (node (lf 3288604689) (lf 999917874599149590) (lf 3288604689) (lf 3288604689)) (lf 46734412128261) (lf 1148553160883421374) (lf 8486529193584326639668)) (node (lf 12013838499) (lf 132505178595529) (lf 1116994971229945914) (lf 1117002666804346952)) (node (lf 96768634421388) (lf 1876069) (lf 136348502523994) (lf 1080990361923141708))) (node (node (node (lf 13221568645) (lf 9372063014101892137072) (lf 13221568645) (lf 13221568645)) (lf 104466155454618) (lf 16174940336) (lf 1116987273641639980)) (node (node (lf 10403111059) (lf 118757994070048) (lf 10403111059) (lf 10403111059)) (lf 44535120453701) (lf 3162411) (lf 8412616119798322495546)) (node (lf 15369281669) (lf 5704810516) (lf 1026930675263766600) (lf 1117002666804428872)) (node (lf 62126769446957) (lf 135805726941383) (lf 1080992562758418538) (lf 126450683084884))) (node (node (node (lf 106507) (lf 972881982243979272) (lf 106507) (lf 106507)) (lf 140200551866527) (lf 8523817079) (lf 900818887963639860)) (node (node (lf 18143619751945) (lf 999917876343980080) (lf 18143619751945) (lf 18143619751945)) (lf 972888033719779464) (lf 125353654517784) (lf 900825485033406528)) (node (lf 101166882275492) (lf 50033282596890) (lf 136348770959436) (lf 9150611991234194735176)) (node (lf 1466419) (lf 66528037642313) (lf 109956263641112) (lf 139646433181782))) (node (node (node (lf 1187975) (lf 8191029990041315360788) (lf 1187975) (lf 1187975)) (lf 13356277955) (lf 991336) (lf 1116991671688134708)) (node (node (lf 10805829783) (lf 936856481612562500) (lf 10805829783) (lf 10805829783)) (lf 6375989323) (lf 98965375369268) (lf 1035933474257322048)) (node (lf 8633859947400709554314) (lf 6510215200) (lf 125353654517846) (lf 6040502348)) (node (lf 3557064724) (lf 69826572574823) (lf 125351037157400) (lf 1144046255204073558)))) (node (node (node (node (lf 1597575) (lf 8855491123045232099428) (lf 1597575) (lf 1597575)) (lf 12953526453) (lf 1974385) (lf 810742496698466348)) (node (node (lf 14026940557) (lf 101165405372442) (lf 14026940557) (lf 14026940557)) (lf 125357748953282) (lf 3318163) (lf 9150620987438333214772)) (node (lf 1351717) (lf 131955422773392) (lf 105562176667712) (lf 109957605916744)) (node (lf 7449600047) (lf 55531914428452) (lf 125353654517856) (lf 1144050653250650188))) (node (node (node (lf 13221666949) (lf 8191020976244990836744) (lf 13221666949) (lf 13221666949)) (lf 69823350956091) (lf 811091) (lf 9150611975841031946284)) (node (node (lf 46732801122323) (lf 828759099868315690) (lf 46732801122323) (lf 46732801122323)) (lf 44535120453641) (lf 3162439) (lf 9150485882748046737466)) (node (lf 8412526040113556504708) (lf 531472590289027094) (lf 1053952273028038728) (lf 1053952271081750600)) (node (lf 12953460911) (lf 1071983720075411622) (lf 1117024658312331376) (lf 1117018059967332436))) (node (node (node (lf 1155211) (lf 999917873659625480) (lf 1155211) (lf 1155211)) (lf 1581121) (lf 8523800663) (lf 9371846808334429126708)) (node (node (lf 10404224882845061103626) (lf 107764488405060) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 99740291179273090748661770) (lf 136348770959384) (lf 1035933474257207360)) (node (lf 101166882259080) (lf 53332690034767) (lf 9328918612) (lf 9150639012831959007304)) (node (lf 1482931) (lf 60480320979018) (lf 1026930672914726936) (lf 139646433230934))) (node (node (node (lf 1302667) (lf 972874286467776532) (lf 1302667) (lf 1302667)) (lf 13624729795) (lf 16711876792) (lf 1035926877187522612)) (node (node (lf 12819095707) (lf 118760544206918) (lf 12819095707) (lf 12819095707)) (lf 16040730831) (lf 1080962874132037639) (lf 1116998268757999680)) (node (lf 26941055131685) (lf 7181492323) (lf 136348502523990) (lf 139646433149004)) (node (lf 99517749035156) (lf 132507192090831) (lf 139646433148952) (lf 139646433230938)))) (node (node (node (node (lf 1335443) (lf 9372063007504822370404) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 62129789796400) (lf 9150449846254446313516)) (node (node (lf 14027071633) (lf 7453250305681208459296) (lf 14027071633) (lf 14027071633)) (lf 56630687899719) (lf 3162383) (lf 9150666023434607001652)) (node (lf 15369281699) (lf 5839167571) (lf 1035933476740448320) (lf 1080973869248577608)) (node (lf 11745452199) (lf 125909249589412) (lf 1035953267949748324) (lf 128649974693972))) (node (node (node (lf 319495) (lf 828750301493461000) (lf 319495) (lf 319495)) (lf 12953575583) (lf 2023651) (lf 837768492509249588)) (node (node (lf 98966046916740) (lf 101166479114282) (lf 98966046916740) (lf 98966046916740)) (lf 57729259970569) (lf 3252619) (lf 1116994970223034426)) (node (lf 11879637157) (lf 16644776136) (lf 1144024265575612488) (lf 1026930672914923592)) (node (lf 11879686289) (lf 66527500755045) (lf 1144008871808172056) (lf 1117021358502264916))) (node (node (node (lf 1155085) (lf 972867688861040652) (lf 1155085) (lf 1155085)) (lf 4362469408) (lf 2040055) (lf 1080962874132234292)) (node (node (lf 1269909) (lf 114361558171728) (lf 1269909) (lf 1269909)) (lf 44535388921925) (lf 864785695783780396) (lf 1035933474257272896)) (node (lf 58827831861283) (lf 17047478478) (lf 131950724382804) (lf 5772050508)) (node (lf 1532083) (lf 131407411765419) (lf 136347495530520) (lf 1144039658134208598))) (node (node (node (lf 1433735) (lf 972865490508840982) (lf 1433735) (lf 1433735)) (lf 15235375299) (lf 69826908110910) (lf 1144013269855027252)) (node (lf 14966841503) (lf 14966972615) (lf 1116991672963498036) (lf 9372062987713613070400)) (node (lf 26391299309604) (lf 15369789635) (lf 139647037456470) (lf 139646433181772)) (node (lf 16577405079) (lf 140203907735759) (lf 136347495645208) (lf 1117021358502264922))))))
set_option maxRecDepth 524288 in
private def p14439 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x210e227847c906701240b0804310a60ad615689e3067105864f18043056a0adc0b08858807711844f0400580fa01bc084883280030014000803a907f070c1354833808a010c419483d81720cba41cc047008a010c4238885019a226a419c83d107e20cc0228043019220e241fc045107a010c41f483d907a0334067886a907b21c4065887c906f0114021883d1086032441b49e3842a0a724f0c049008e0fec1dd49df808e011412581df04152776023804503ae081a4edc049008e27661bd83b893af011c022824101ad00fe05c89308007000c01f49d583be08ba07ac0f5018d274e04280750211274620283830765273e2318488939b031c10549cb88b611c24e4c3fb08c2121a4e3c45108d127161ba83929387118c120848a938326f421b83d6864f10dc1938396937f0dec1cd4971873a0e6c01c8970937b0d641a449bb87d60ddc1eb491585260a5401248cd80ba016c48a413180ae016c098818c90d322fc4348179119924de230893688e7116c23949b988ba11ca136c26d00d526de1858368936b0a341c949b38232125a4d8c1c9085d26be1b0848c935b04b41ce456f920615ba4d5c05700b6070c0c549a985aa0f5a4d3c37502b60b541ed49a58642268e05c832a9343015c00c800b00b202fc072499f86a60d2a4cec05d00b6248a4cdc125031926661ac834a932f0c841954069806601a24cac3f1127106160ad82268227044c08a844a812b02540c28068932703c4044409d813a03cc04441998332060c4c8c10d02d9263e016804c931b0f341e4875093170f0c1e383bf0e992626190834a930f0dd41cb4985835e096a249c035017d03ae190890a8187016c0d08088816702cc06e405181d6014424980c2893b119422541b3893a06ca4c1c22b098526061ec897f846a0564116497d886211f24bdc0e104cd25e611c81df045925de16f8368872b0dcc1ca4975837a09aa4b9c12503e50a7622f8472852f0a5c008829c92e309c414c496f83b208ca1a8c35d06a125b60e4842892d704b40fc4273888a0e741cd803904e60a624b4c1670465259e1be83e092cb08d4117434d86b20d324b1c44f08d925860e4826a92bf0cac4aec43308d912861c0837f004906d60da84a092b71004044495988c6122a4abc12d03e5255611a825c92a7059c1f1495186fa0e724a7c167045925360e1842a929711342364949837a0992171c30b05c512fe1ba83da89330c841a742a184de0b14153403b8542126401d44bd87060f821d7c0fb018d0eb620984bd08210e2e1c584be84f7008405580ad05560eb41d7844a84f309ec13c844a928f09d414c41b185e606c24a2c3ff090d250e19083489283075c0f9493f8812121a492c37d0735248e1fa83e492330dcc1cb44b783be08ca0cdc19b01fe12da48ac38307cd24261fb808889830df41f344bd87060ee225dc1d1044d0646179826f054d014e05d811d0049013e04b8068809705e40c8805300960004027427584ea09cc22544a5813e0c52104c32104030a1c1944161855a0d0206bc20108860822027c19102c1012e02784a480070104001403b8076012a028c05101ad0a8602082a080c3013c03042d780aa0b5a061c03d0185018e0278062896b0c2c1704495898212ea0eac4bd096a0752003c495000d241e02d89248637016c18d44c380b6248a16cc05d05b101a602b806885b7017416d417580b605d20b6c05b02d905be02d816e82e3016c0b842a980b6241a0b9c05b02e506c602482a8809b010c02640c7808a031a0b0c1b102c112fe1c480248557012415542c980b62422017c02f05910d1e0d1841482730d1c21e403f807e04e225bc0a105ea0222254c1b90111126625b84988947016c0cc80888943071404442dd80ba0b72112c2250879124e25184a880d7001c03584a1092512e602280fd018d12ce149812283fb07f413444af86460d541a544ad83a207b20d8c4af123206c2255c13f0405129e22b835b090105060a0820a893f0bdc044449783a207aa015c02b1229124624f81b2800712ac2568491092e126425c80030095129603081b1093b127426184b28183030403544a3897e1292060c4a3094e0302001c003054124f6108826a896f130425b44a189861282258c05b096124ee1ba83d6896306840b8449f80d612c4260849e9273115423f4789825a1e2206ec05901b924de1fd8488926b11441e384689267113c2404931863e0caa497c45f042611ca496c1d703e924ae081825c92530c14213492788b612220ddc1cd037602221c6c01f00420e32492c115034605ba491c1a102d90c6e0cf816e86270c4c03a831a92430c7c194491f801a008414c410f821e0434119491d845e08cc02d810d034205ba1b1c27706c51e3e02e82f904ee0b723c4c21703e51e1e3c38789077a0f243c847898f2a0efc3c747878f161e241e187869237215415a885292331304258491780e201d41b042a780920a9a48ac04301320132253c4bd094d244e0ec81f2922301ec04080248597010c04f82cb0099243e079836088eb117423a490d86b20db21b1c05d05f20b621afc363010a0d7a164c04301360b240264123826a048c012490b85aa0d22484c1a302e1241e088816c920b0b541a7490388a611b2480c46d086a07aa47fc1af084523f61aa88fb86460d22186c1af02fd0c26184830d0f05) (q (ReplayFast.packedGroup 6 0x258c405410f8a821d7c0878a7314e203440ac84af069e1e7a3afc541021e1d7c16a8a5b14b11d7e0ef87c1089e0d642408235045e0344257879e8a83043c2a0876d14e60344257875e8ecb040c12f45418a8615043b3835914961d944df829505262a9c156410f8ec6043c3da8a7314e203440ac8ab2821f1ec416a85570aaa28c43d789bf055a0a541498117152a043c0688a171209273653980d901b62732557cab113ca034414083a1955e24741d04ab19332126433182d50d392aae104868094f70d64533439f95620e7a2ecc0b90bb10e7e53d839f14e603445558a2706a626243be8a670e752aae3c18aab0fea2414404439f94f6077c55f8ac3001f2abc48e8a69001e008c14c839e95870344560877d0e760a1c49087cc9583266424c879705aa20b255fc78315561fd44048abd920a03445514a7b8f561ecc3df876b05aa296c3e28a7314f629c255dc321120927364bc811108c62732558ca8b15612ae61258a27139e0ffc1b04ab38ec61e9c3d8834f85aa0d3a558cab105022acc55bc46d08660ca2559cab10502258c3b687ad0e461ed43e0830705aa0b8224ec37b09392ac655a8ab08fef1fdc55989e493330c844cc4ab5825e0e8a559c785050e1d1a1c0c38106fe2a52558c1df15520e6c1c0837f152a05844b1853e8ef71dec1438736955f111c1c08a68955b1f143df89950f752aae3fa83210f652a1e00f8325150d05be0b78a949553016400d8a68954f047c54a4aa5945e08e406c80c701ad2a8e53489fb04652a861bb83eb07b12a7e1aa867c953b2a7434383550cfd2a761ad83590ce52a6e16a8a1c82df01fc0b74a9984ce052c13446898d0219744828688952308bc118805b15212a5e02c805b04612a5654880251527036c5344a8b94e6036c5398a8b01b2031a548c1e503ce0092547c23509152a36097839e9517077c125846314d6082a154c1df1416092c231822d0552112a51fc24b147d09c613882dc95130b5452d4a8783ca0e04225435185aa0d42542c35b06d126061bb83f1130224e24f4c35b13d129060ac8a4095070d6c4214a8188ca04f41bd83b48dcb0d6c3724a7f85aa28c24e6c23903be273253ec35d13d128a6514839e94730e6c51c83a294f703440ac834e94f3291c0f54a7787720ed418082a681eb03d43cd4a5b86b20d344de80d1086e10cc1ed848102b2296a53ac35d08f928761918a1c94e7077c125822e94e3077c125822c902f0dec1cf47558eaa0f241e7874a8eab205c1e6875494df0d642404a6d86ba0d643ea4a6b822208b2534c233045e06840b74a67860e0da2532c23114c705641ed4a61888e08b252fc381023e0e72423c84708d904861c081210739201e4078a31100d2596068896485b709fc16d4a5d91fa1e8a52dc2350461296647e87a494af0c8c3d1466591fa199252ac32114a70c7c3e64a51851a0a2c385492988fa24a41b44a4f851a0ca2526c45108d9292e1f8845508f9292608c8900948f073c1164a458172257a521c28d0659290606882308767110c22383b28427077c4bc823908be084c0888202947f11042454a3d8392099251dc10306dd0cce22b831f06b60cca51cc447123928b62328a2c946f278c34d44a9839612a251ac45b090d0b9614684bf05ca05ec4f34a33822e0ab2518c37707e20f5a517c1df047208ba516c13d077128ae0e08a2092530fa44944a29822e07aa4ffc2f113fd289e1258958892312441964a25851a2482511c35b06d52886094818693ef09c44fb4a1f849208b250ec35d0691286e22b835d09010f2e1e483cb0ead286610880d68a77058429d453782c214da50bc43b03d5285609e83b69417092c246434f869e0f6a13fc27f141527ee08a89fa940b073c5024a138786271a508c2810735283e14089be941b10ec1954a0b84e20e6a504c82d14021ffa234c3c908d1281e1e4846e940b0344117439386e60ef41c94a0388aa22161f7847c8f330d641ad879886670ca419982af06d10ad615a888494030c844de49ff85fa10aa4fec1bd031d27ee086839c93f30fbc49c49f782520e824fac129074527ce094839c9383116c245498d838210ba248c43b03d9024e0ca80930921014e095805290d70efc4e3427b860209ea025c08b00950ae615c886a86a30fb44e040a7877e2632028c0a700a103d61918350815f02bc07a49f1877a0e524b5c21712d5241e0ec822c85530f74483419f833e0aa21a7c437069d27be18181a3011127b61bb83da830304640c049eb83be080a4f4c45708f9023622383b880030234000400383b208ba000c0010005279e14689869317116422984571051246e1e583c5079e204a15ac2b51235221642c82b5910a0ad23a9c7bb051a1e42207c3bd07960f243a943878e9e262c3a4431b870e0092088c111063510362068087081d2796190832893c30fcc1db49df93c6135247bc14b07390ae615982b911e1221615c82b711f10ac642988510562216243ec46313bd21c6229846890d723ac15f88f6908f10d40f643bb802e002414c42b591e60b0447b416187760582156c37b073905861568161010201bc18a416182c2010c15a885487770584156808100de01241dd833b062a23ca1ddc2b902c20ab44f1808100de0d0c18a88f8876f0eec21f83b6906701f4037810882c320cc1608161055a278c024834111ed) (ReplayFast.packedGroup 6 0x16144f18a8b0a9a18f431c863106ea296c09c862e8a9b077c4f18a8b0b32153441687ff1332034411782350bb515364f18a8b0b3216cc2f189810bd21df43c885271332153423283e901a204441da811514d117a654489e702321a122f1c6a31006269430a45db894e1fa22d9c9e30b6616162c285988b6716cc2cc8a8b03b2278c2f181d913c617a42ed899901a200522edc5ff0206176c1b545e993c61bcc2f485eb81a226622f4c1d9002b247400a45e3900607960f285e1816a265a2edc35b0f9916ce0ec855112f208340888aa48b33278c3df83750f662a2c3e287ab14b604e43d1449b920227941c8846e892b0fec4e484290336109a16bc2d7092a126a247c3e9091d155610785548b2b092c49b458f83960c44216458590121fd431a82e50f051596146828b0e1915560ef8a6b13d5154600f8a928273115c25384af027208d450242e585aa0b922a6c359045a08cc11a80d10902151e219834a8a6f0c2c1b7452786b225f429341ed817228340f6452786b2120c4cc83d9046a2902278c0b903dd12ce1ac835b0bd511761ac86e486670ccc1b543a186ea0f62192c2fb06c1008e0118324873f04640f5438187820e52199c35312aa2702109c28d13c9080610d847282df09e4155410f851a271207ac0b50655037e0428314802b083c489400f9516005407a8467021e076400780df154615542a3858508ba166200ac0f508ce043c007801501be258c2d9401581ea119c08781d9026a2aa400780df1546005400b80d102de241c11a820112c61652100c2010aa22aec2b2420186b224ca0f2c20f03e903d607a89e30f7e0e7c3ff40f58cb20794100868101ea1fd2100c1e5001e0804087858f01bd080632c80f50cb61a1c10086830f5e19ca100c3ed0616084c30c82010c8507960f2800f0666043c2cd80de8667003c32c80f50cd20c8427841e5801e079419985bb0b721f141d08ac08667196419980f50ce10cce32c832101ea198c54e890a83cb003c0f2810f0666158406f433383ca043c1ac800f0642037c485854c83cb196407a869d0ebe18a207ac1d901e9037e0ec8aa9026a0e040f2839b01be0e7207ac21b12ad037e06d84b2801f037c08781d90f12037c08781d90666149c3d887b50f4e1d8c16a800f01a203d2293c33301be1fdc29b85270f0208243a1453792c61fd2293c0df021e0764199800f01a22aec4b1878288bb034455d433381be0ccc293853708ba0d643b38a670e3914de36e85e30ec1149e3b687230dc60c1c51d85e888bb117453d89630ed5117654487008667037c087833308ba1dec49087ca88bb0c840ec813515520ca4140839b0a6e0e02199c33308ba1dfc37a873d060e28ec300445d8666037c22e89630ef9117606f810f066611740ec8273060e127429386f3126a1bba293c10f03b228ec4c085fa88bb258c39d433381be043c0ec8135001e03445548999066608242a8838114222792199c5fd0e2108060d7842081bf037c32c82010cba1d8c3c2877903b20c84007877101a20d741a5420181be24bc100876d0ec21b541ac81230bb5080606f82010efe1c14199876e8403196410081df155d080649780df03b2003c06889990db61ddc2f083550247040c1b540df8cb2193c06f81230f361ec43da8a9b0f4d048e09187310fe60a1c3294123864208043a187470e4e0d7448540df8cb2193c0ec800f01b6034455481230cce037c1838369095e1e643d240df8e3a1c8c29382d514621c6c22e80de8ccf196432781d9001e034409185fd95761d62091c92f0246178c36e4123925e048c2fe4135817a04d40fb45fd8e7a1754366810306d60d6c39241238cb224bc3278287060e194c2fe8a3b0de1037e06f827303ee112c1bf81228ca707645548329063a0c7c19780b503ee04d40b08381089611743e489810f9d193e329864f155619a2329c6670ca61a74335465384121f0432946678d0e199c32683330ce51f0616a832114b6080432b4759933208243ac47af88ae0d6c494465983d219623cfc33b1395178e38a85e3060e28ea344c915073519664f1810e8c53077c22f8a6900462a1a154c0b903d9043e08782a90d0a240c33942a9821e0aa433786610d160c8434d8a9f12150aa608786890c521e7c15486588ccb0a044f246598cb20b5433247a987d2121a3cfc2a90cd51a2608786290d12077c0878aaf0d391d7e0688ab08d3b196454486708d13258c34e4629920619d2278c4f109e61a241d0c0d103cb2a8c51c81e503ce24521a7c3ff061e109a087c10f069e1df41d087f5139a29cc37980d915722004185836f020617fa1d0c7ab10061ffc0ef89810ff6127418e8a0f06510d3e1d082a9069d0e861a789e505020e7c1d08ac101a228e21d0c78305aa26fc403439f93ca2024416879314120d644bb434f8f661efc3b582d514b9043e087834f073e092c5388159108e02e42fe846d08620f641f489ce873f2574194828112c611b421a84510ffa0dec514434f869e258c3d6862914e6273406c8ab90dba1ea40d7825f0206178a1a7c9030f8d043e1cf810f069e0e84154ca7301a226241a98a3f05510e863af81df0642279414083a101a2266425789050fd51d7e0ef89e505020e840688999095e1dda1a7c34f064229cc068834b06a6289a2a0c35309150d3e0ef834f06422af44b18784869f))) (q (ReplayFast.packedGroup 6 0xcf4064444d819a220a091c2350a81033e22680cf06a6278c22e847b0246127e481852088f7032c10889d6819f032c4e180cf08f611741aa851888f71174226892b01960eac54743318212040c024804510fe0cc4453444d93c61132067c9e3019e113648184d4819f278c06580cf1206270c43e84b30a1e098605a84ac819f278c48184fc8197032c48180ce81af0e0c4a940cf8196258c2bf40cb8ad2113425389df010201f41b383ab08ba01144f1847b0966033c06582111115032e02180cb04222132067c0cf008e011406b8261093e082a067c045106e033c43a80cd10dd033e06580cf110112ce22e807d00de01140848521106e040c43a80cb1101129e0098009017d127e0ef84ad0a1d035e2dc8047008a035c11a84a688bf033445643ab88c60eac24f894b08be020403e836713c612cc22e80490b3622a408184d48b37127c41943ab893e252c22f808100fa0d9c4f184b308ba01bc02383ab09aa0424081889c8757252c22f89e3075616e22b4c9e30aed117e4a5845d08be118c23d44b393c61482251c2d307c1127e4a5849e889b278c27e43ab889a11f41d584650b4d127e4f1821108ba020403f807d093e16d423183670b7211ec23285a708260fbc473449f808e010c0e4815488f716e41ad857688bb15a44f189030b350f560ac81868773070c21443a7888e082a1ccc167120d0c560248047076d03064a9816714c100f601e80c085b70e1415342b982520ab215ac39b14be2452158c09f093d06761ff895a813b067404e4299848a090c044427f83c6078423289db06f6079448a8a8d0ca5087e43c884b0196222209ac083010a1042027c04f025a04d2104c23708fd050615c82b0827f0504102404f809e00ce09481c107460e740c78447087e00cc4a340f388ca04f453b40df87460e741bf8298812b035c09f839d00eb111c21f8204809f013c3698095137e01d404a839b087e111c1d1804f039206e409f814b0c6502b622785b2812b09cc02780950daa195c03a806d00de0ab41bd849d027a03bc097826f0ca502560278051039606e404a8117025e09fc1cc811f0dba053409f814b05320b6c13780ad084a037c077c4650771037e14c826f0dca105419c8085056a238412a864308ba2342056c29904de109c1db80df0c9e095419c88e5116a11ec47188db117a0e9c1ea8822812b072c03481b9009e014448f82ad073a111c21f837d128e00dc04a862d0829025621386cf13a60c52028c1c90cae041c49e404f801e0df41ce812f073625c41f38051009e02542174051801e0df44b8896707ee0fa41cd839d025e19ac08f800f07ce1bc414c826f002e247c1a186ef06be014432b842f00e2027c04d80c701ca03244c180ad096617dc302860106aa1a0a056c343015a1a0c421820880a3052c10f81cb029a128c06c80e501e603bc44488d911c221e4425889501960cc402846f18392195c0838239153118b604289d30c591bbe01b80be8dcb193c2138303082903c607880e48dbb06640ba8073010e068c18a842c8d9b009406d8a908bfb262c2fe41ff83fe112a343c3f307c509fe34386ab04fe04343664135826a0dfc1ce417d80b2016c119417982f222e4432817b116505e60bc817702fa21820bcc85f02f222c209ac39d0746111c09a82988da71b4c4a846d58daa254206fc07101bd01d632b807508511b6e08681728dab1a1c13f83f713fe259a369c37d12e21a1a367c39d0746109c214837f123e028418a8299010a00dc31646cd810e05b2064c0c910e620d4066886c8d570df41f183e707ee09fe13f82d88193032441d80cf10fd032606480cb1081197632e861a84fb09f416c43af840e0ebc101469d94da1f341ad87f48b67262c2d9469b834e1052343c37d12ce0f9c086865a8d0722b44748259119d11ee46888e108f62392339c13914a61eaa335c3f312cd195e2178657085117b623286530895117622e82370bd919a60b9865b12cd199e37082370d75198e10380b108951976320815b0d35196e1f383f902d9196605d802483bb076c0ee80248ca70784329404f8066013a03ac07300ea105232bc2f70629194e0f180248c9f0bd418a445d88ba1b3a321c75d1202195a319c203040e03ec12a45f993f605d22f6c6ad06ba1aaa259c6ff0df624d436940ad896617e41ae85ec815702ac056844a8c63078c101462d81ba0392314c37d13e5082636c86f30dc208243684619846e27e22fec4510fcd17ee032818a8bd3059c1be83e707c60bf44fb82d88bc7002400b804300920a6c16745db877e0f2434a45b388aa1f921e0c3c11049166610b89608b0b113c22987ee83ab0a342c2400783aa001a2c2c28b0e1d1556146828b0e0904e61908a56802b0ddc1ec400f951604e400a800f0aa3258c2a6c9030fbd00560ef801486370e1418d4015802a258c09c40158272005454589030fad149e068843b069512be1088a3c89370d4c3d443d3823a04ac01241e588ca04f41c282a30771005609c8963002a25e4088855104222a9200ac139151600540f283d30936084c33143d38c66292434341e5802a11bc1df84af03ca18043fe810308ca0f4a257c1e50de900563168015149219c200ac7ad002a034425787a487a7097411a8554827315344f1800f1516207c40287b710321fe452d852707a604e43ee454d93c6) (q (ReplayFast.packedGroup 6 0x11e405641b388ce06ca227c1e30cc50e1e01d84948367113c2fe4061811606cc03042af855e0e1c4754509864227944bb83488a0b084404e41cd839a1b3a273c3b909ce11fa281ca37120619e2280c13d1431069e17b81a6870f0e1c47944fb837a288227ac4f5104a0fc441544f587da0fbc41044f3905220bc1f5882c89df100c25e44eb88c6080c319820689cf0bdc51e8961013e069a1b2c3ef06c913961b989b4841b0904106409d813a122a211c30b0845138e4f1862e89c30fc400a41bb837609a226fc5650e3e0a243b444d3838e09aa1d6c4650759133e0668830899b111c0f181e10d1102761338265013a1222264c279054d0c6e05e80bb06350bc6230848a85b30bc416c426d80aa09b21e6c3470d3608b21e3c21b12e50f0634e880e814f029c48d83c1079a0f1c40843c19236206c1c7891b0781131e07f8936831b059c0c644b386161072255c3f5091106e60dc86d4856b0ad452f84a1122a2ad21f9c3f301ad11fe0e1842e88570fe4484422391a622fc1118896824b04942da420d83ae05c410684ab04c9104e22586870162031a207c63b0c6a0c2c313440d81f20c921edc1c304c90e1e15782bd10a50d961de841c868b1504451432382ce0f9a0d3c1a7132503c607b80f0814f0e1c053840f0eb50bf6206841305fa0f9a15bc487087e0f820ffc1e3016207fa089c11302e90ace18082aa833b02240ce894505ea10aa157c2af10a20adc47642af855e0acc42a42e583821a42051c753102500f6051803c858716940c641f187e612ca0bdc3f9085104c61bb89a881c30b0c1cd406d8646267a02ec13d02a9006e005801b026e169437d401986ca0064277801901c201742c981310b1a0f0c1568588803301b41a2805d0b2602d400c895f0abd006607085930032002c1e180bf02620ab41d186650ab504c609680e180ba11fc2c983c902f60f6c09888cd099a16bc27281f105ca038223fc56f0b250f6e02e83650b2613ec1e484f483e3164c2af83c90ab104c62c981310b420f0c2cf413189ce164a02ec59300b604c402e858b0de216e42c383bf0b11017603680570262016407280b500ba1bc40f8405d80da015c26f81310de6016407280b50b3201740f8c9970ab901762c9805d00b6248c2dc83e5098e0fa4227847e826301b402b84df0de6016407280b50b2604c40f884c90b320f6c28d85130a2a0b9428e43db89a60f6c0ad805d00b60b544d3889f099e040c2cb44d389d61512264c13100da137c2c984d30992133428c44c980ae016407280b507b61bcc0f882d500ae016407285e10992155c081872304b9134e26684d283e3141428485030426142a098c06d00ae137c02c80e50de602d40988505132e1422098c06d00ae137c098805901ca02d40f884e3132e13820f8c06d00ae016407280b50b260f6c0f884eb932e150a1edc95f0aa507c60ad806d00ba016c16a805709be016407283db06e20e740f888ba89bf01b44d044db841e24b2269c59909bd133602b805b133511fe23f8593099a0efc28582370a39133628682370a3d131e2c985ad077e168a1b2c06d03d226821a2c05700b203920bdc5930b1a0f242c340e18b26152c1e4854880db05ec2c9807700da04240708101068a0d94481856a86cb0d9426984cd098e0c2c1b6890d06a6270c26d436592c6211c1b580b906a6270c2b3434589e613ec29b84ea82f70384080807700da04241a2817b09e613bc1b5835306b2270c2804345935605f400784470de905ee0bd81a900ee01b4084859304220994120890312c6160a0bdc07700da04244d5807b00ba015c02d80590392084451e824106ca22dc46388931196218c1a284e30a1205ec24b474780ae016c0c645a58016006c3a340e180ee01b4070810889cf0efc1e485a481c303840c944e58b26139c1e484e48b27278c3ac85928ebf0d4c4e1475993c61d643b0875f03251d8603b806d00ae016408480e50ebf02d44cb85628eb3278c27f84d7134a158a3a3c1c1026d1d0e1aa83688e7b0704214473186a6242a393c20f03ae255a391c05d00b6016444f822311211c461bb83eb02b60f6237dc05700b6062a136c2ed04d90236221808c8deb017402d83e68de7016c02c896e8de3016c02e84c08d2304940c3468f8de219ba04cc099131d176e2ed868f07861a42378c28d0cc11bbe21c81ea8c130f0c30446e58b8a046430546dd8f6e1f0c1de87ba8dab100421446d3822e125a367c311085d1a1e232820a8d070e0c1f1466b87d20e82327c065031d190e16984bc8c67094c063462d827a181620183830c091896101820701f6198c063460588c20ed2181c24112910276181809c8c030c0c2b445b987061a1a2dac20f12810ac61f984bc8347016c0d182b08b6708442cdc13d029d151e1ac854708f915fe1e489c48ad3069c208454190960334444452190920334443444d889a211223bc1130985086610c847683230b0c0c8427185e209c213bc2f904ee0aaa28cc9e30a1f189c48186248a0f00e409b44ed85f60b62259c3830769129e0968170832708344964171841a25020b4c1c304d100060c9800082c705a40b1800e822b05c40b6811507c111ee201831484c30fd421440cf87ea0f8a065c0cb0756020403e80cf04820d8424540cf819e278c27680cb10fa141c13084cb00de01f408480450086) (ReplayFast.packedGroup 6 0x40cd408980020222012c0010049043e1fa895302ce111c21f89230466103424340d580fa0234004810f01aa1cba087c31f149e035438741099206192a06ac90310d6165439540d39206174a046c0d30d96035404640d393c6034a07fc16714e103d6021895281971d6c387804501961d1206ac7170666040c2e840bf88c602fa069c07d01a61d6c26f8ab681a7281c3878a250e5d032e18588ec8187110c22381db0956130c06740bf8002090428240a788c60832046c71f0e321c841e4846b08a61c4a03fc1170b6901f63a789030e5101260d0811501fe11da004c9e30011005e4918017019d002600480490e021c1419087070d4e1c3c03e83fb0c5a1c2c1ba808d00021184292843d03a2191c09e84db06360ed203ec07d0e1d0126024873300fe1c52024c0090092084c294872110d60e1c38d40a185aa24ea045c00107ea109c130899d056e0f840cd843f0955012602480090e321d3c190808b0e960b54482890b06a627243a4845106ee08944f6408b87ea14cc037c261084e000423189cf0336121a024c6af0d5a084c354400980de00243828701064211cc2e7821b1346191a004c06f0012012438a855508e6086c19785d501721932024c00900de012410982d512760fa40508a3480930024024871d14a22792004c04900de029c38c874b0e660b54190874d0a6214b4482890b01a603541a989bb146a1d241f4800907ae057c0ae873f06f212d41ab82e30a160a3c045806a814f1acc35786a90d5a1ad416a828d014e043a037c06f0e1e1c3438383c908d60236229870280df012403787150e3a1c6416a808d0e36118449d83e9090e02861a988fb0e2502364dd871e80df0124050808d00920284146806f0e7615fc39b406f80920284146806f07960b54053c0a7127501be14689c500de1d5a053c41905c102863a5874d0e660b54190890501a21cfc4cb853705c602d4080808180be039203fca250e4901be4da843108d5012605080ff09de012403780f50d4d01be050804901fe111403783e107ce102402d807f0102032c36540818e361c64061871e80ff01fc040807f011b084c39c4081851a084c05f407f811a0122011c01f004501be35780810d51012631680a700fe029c037804881ff110413e850d127d01be050831d149e01ba07ac7010e0a0c84383870906e61c344f8811701ea191c0e8843d08b21c0a07ac21b01ea07e2061c001077a27c408b8717061612cc28588ff07d206a43108927146a063c11a80ff00ca04240c382fb018504261f283e102b2111c25d83c70c9102864f180a081030a3404086b4811b023439940cb8002116c10e8513038e041c13540a1814211841c1840309de112c1b183b28143029c03f80a70092029c14b806f01960a341c980a081971d6c4e38750817f0e4c39a40a186261d0418588ee811b0c8410086511346175a040c3930d6101fe38789c70e1101f6383886b0e1101be3a7874d14261d22024c721138e1c6a023c28d0725011639081d50e9d010e000838a802f0e24276401380ca13d2004c46105e2121c11a83e9044e10e41ec4005800202f432c400193c601140048017053600040048013000a02fc10b80470086054a002c0050002032c4b5833d0bc501160028049008600ee19e82ce800b00ec0008045008600141a1806f068a087c131897a80df0d0c01d8081000207240508049008613141dd82ae8077011c0218155000b0844000c001000a119c19e4005800a085426a803b0ac202e410784fc807700141d58561126215da000c00102c20124021803b00fe11844ed806f00fa0b4429c852b0a5e114c234407d80de0124023803b000201fc23083b707d20c1403e8903053a107203ec9030ae501be0248045008e00ec000807f08f6272c1db808d0aee0b7403784790d0d01be4e584d500fa01bc0228043111e215c084845e85bb272c26a849f00fa01bc198845c80ff011c02483b7010201fc1d64271825a254201dc0010752010c0248161062e14d2000c3a902c2127c0248043000200ec29a84d105a20c1451d845c80030ea400281610092010c1d582dd0a7e16ac26c82cf05a20c5428b842504e2000216ec2dd12c614ea16ec45d0752020402480470086005c16884710a2e0edc16e83e9084a000426a8a830995000603e806f021211741d48161093e040c02480431072210445388ab11420bb4000447192c6169a1d5c21b0195085610a8004862f0b440378081062d0ea652683ab00fa01bc084845d093e012402384d502060ea21d5c3ab08e10ea644d88a7075222ba28bc049008e278214ec3c913b615b20a9c12d02a50016002829d09aa240c26540058026002428b80bf0009145e14e85170aee0a7428b8561125a02d449845179296277228ac3eb0839127e28b89e3093d144e14c809c80a7092c25540218042004c26d80530b690f2e3aa8819079620aa06ec0e5001e0372286c2fb04f9095603b86f304a9142e185842107d228d41a989b689eb059c0c5419f833e12c410144f380b627ba18cc829105e0ef440f40a181420c6224ac4f509e5049e09381211229048e081892b02460daa099c0570311049e1cd84a102660e8a08dc11b024e0092154c1d10551121622381e30d11112622184490225069e34e8802813f027c0d34387870e24da23cc4850c010c0e1088302815b)))) (q (q (ReplayFast.packedGroup 6 0x264203ac07701e61bd40638074815f118c539824b015d005e1fa8017090d086610689e50ff1085e3ab870f05aa1cea10ac613130a172a109c6c302b618da0b7c279122205ba097c7bf025e1aea106c32f064e0ca2069c38901a505ce1ef817283ef0fa421441f583ea07dc3db41ff8d86206c37c881f0c32204a0fcc1f50702261c41041f7850e0a2c3c541f585120a2c3b541c789d2056c288416186120582030c0610631069e1de861281a7196c1f040a7814e034a0d0ca550655018603083c3079220520c8c82d0f2e1f144f3881e81a724bc10b80d3000e053619e80cb86be032a069c217125e034a065c04d11c1026614687c2809b1a741e081a706aa1fc2015c02b042e032c04c81f88057085c06580bd0056134c02640cb925e0cfc10c80cb094e0a5a09ac85b099e2172065c727029a0c4c0a581350626032a0a5c14b03220aec15e88588323215415f88f882c31d6c387830b0e8905362cc81c9020e195a03fc07f107d02660a6809904d5055617e83e2829723c447682c110a101fe4d5807e826b001c10b88e2825f056c315412d860e1e52049c463027a27241fd809282570a04173412380b6015c161818a823f1d1c0aa864f0111042e0ee842e82130a7c46141038492084a020c04104d900de13a8037053503ce03c825481a70cf447140c9800e11ba037c3ed13d1018640e83bf104d00a6037812b023a00a2013c02700c101be0f981f9017a0582002c00503ed00a6002816103e900860d0869a800f001c01080290c5a2544096806e805300843938028815f02bc09f4029805201be236845308a201ba014c02106f626b4003802115020fa4231813d057200641bd80d3022e047c01480a5041a066c31281ff027e092c06440d3855a0082064c9010a0611b4218845307b218fc0ad8616814b0dec4ec826f14ed027e0e586ce805326fc01040078042001c4a8812d0192040a003c0210e4e001c1e180c90052258c34c4029800e03241e78021013e04d408440078192027c01080070e4e19b2003c0210e4e008404f80c904fe161433d831f0d421a5428183f10a060ddc27b84f90cbe0cac21e83d9065226540148221021602941418006819300840f4826312a2045c11c802104c62544097837d124a034c091801908ca04f4540821513b20a840c8826f04be057c07981c704f6113c07680b10422052c3438235051e03244b1810104ba1b8a147c0b910f6106c43b426381a6048c1e18263013e008413fc46506f604f409a89d901e6099e137839a81a7048c06981b300422544097837d13e6249400c8465027a2764137825f02be071c22780b10422082c11a89630b7e26142e640d3824606cc04f802101a604d609e801904fe04d2069c3cf01a5048e04f812284c729144b187bc84bf006411dc2ad004b297c0978024826b0dec23289d9076a0a9409a423988da258c11c413588ca04d42b4841282471614236409f8366027c010801903aa26fc1568281022e04b424e831d0652048a11cc43508a207ac34c42038566109a091c963120219c2076c2c70286276204fc02108ce013a03fc3b908fe027c1ed406f8f3a19dc52285f0804301bc131802100de0efc12f406f949a08ec076823900de00841df807f0fc21ee4512878c80ff00841df8239040601fc36f86e9063e293c36b407f80420efc2318267024617942ee85c300fe279a133c3bf024624042f28391156d08ee010823a80df00641fa806e84bf240c3e9425185ea109a11cc021036706cc2364207847212ba101c0ed0406081c0e4842f003208440e4809f04d5081e25780ec840725b407641e5820a099a08ac11507c90776187831101110576128808881f7091c124808881270edc1da82ff05b500860768093004204f42328019042207240ee85b300ba00b407d82030132166409b40fb805a084409e846503ca05741018136812704f4232801907f6272449b825304a20ed41db838505fe0a9c2c780888043258c0498903004219fa049c96301f6258c076854d120617dc3eb85810afa105c0494203803e0784101828f040d089e17984c88207258c481867e81f7240c37640938206024a076c227077e0f2407d89030fc5024e524836b06de097c12e80ed05d2024a07dc2270792008407d89030f4103ee07d827d920619ea07dca45120617ca054c13d08ca075c1078203040e03ec06380a91259089e1138262804311940eb80190042083c09e83ae844f09f4113428f847e031a13ec27d003202fc2a8427d84fa240c2f781030a6e1dca13ec9030dcd064e152840b142905760eb819302ba02a41034171847e02220aec15d02e1098e48187d08477240c3ec422792061f6a112c5d90ca908761f6893a843710142038088842b10144e882f909790336446884f019a2292109c1df01f208ba00bc3f5002e12aa024c2d511f9005e024801681ab1d6c481872c811b113444c40098012023411d8a97017d02364f18009011a035438c872110d6165438d40d58f3e0352000c00109e5046e000811a824f0004093420d8002121204fc001013d0276000809c83bb000427341db800212a20eac001099906ee00081ba83a30004215419d800206720e3c0010bd906d600084a0834700040d141a180020a620cdc0010569063e00086cc82c300040ee415f8002194a0aec00107a5055600081b482a7) (q (ReplayFast.packedGroup 6 0xd8c19185bd021208540ae830c80bb07c408380550342135c032808b0b7a005c0b985df0c16055414685e680ab005c0b9805d092e0424053809d0c2601540e082610c29029e00b817300ba125c0848141046e04f43028614813b105c00b81730bbe017430584ad020e03c403fc4e50bcd01e611a8537136e09641a9848f0841017600b819702e5016e0ac83d880af0ae40834055846e005c0a0817280971c3c39d875700921d12017c0c913c600bc2ce403783be25a2017c59100aa23f42bc401f8282064200dc0f9014d002e103801f12c203bc0e4802f00fe10bc05d800b00360b2c01b814e805f25840828a3d003e0724077823d005e042c00d8156805f258400f83d10392095c19d80e31192219c02588bd00b6032a016c23d02e1007e02b805d005a01fc00f80bc805b26c401789be803f00b4232801e80bb015c0e4805c80af015c065807912d9015e03f81c90482015c04e407380e601c4085413782a207ec0ab40578032015c02d8059044621a426e40f9820a09a201bc147085e03e4082814904ca00dc00c88e2806f06940a1802f0746077401b40f983fa09aa000c46314e6092c5388a2701f20004244401f826e084400f412b80be04aa078c16d002e03c405c817a82db05b4306860703670f2408341b18dde0e5a0d3c497031d06862e489030b8d067e1ac8482823f045c08f40f784fa1a7a059c0f70165066636881af0c45065e36989508307278c027407d93c601f2051c1830852028c21741918cea240c4f1868a81170df404586aa831f063c00388710d79063e4f186c0831b16f430d80b90c5505ee00386dc82e705cc00388710b81039e1d1839b06fe009203dc0170ca901e603c807b0829024622b835b063e288c4988a8508fa1204073809105d6065c01e833482e7278c2e240f18bb603c2033c067031505be4f187b3000e11ac229879a82db05b4304860a82db0efc0d340c38422030a0b1c3831459058611a80d113a905760ac823514f1052e11a848b09120d4c1f4836d04b210820a0c497022e096c25d81a907a9041e3dd81070fca00fc307413b83ba11fa057c359140202bc23e410d842225d2083c0170d2d03ee22b83ed14e903c609d869281df1bc406540e58f221e54501879681ab077c0be80ca814f06ec08380888117000c1ce4039844a1c8201ac9e301a900c64f180c90e5d00463ae86d1046e1ada001c0a702ba00d40188161028205bc0b18011011600b401c811700b605b415880ef060a077406c80f101ca000c1178101039e111c1f083e906de07ac340867514fa1a32077c2030599022e0b6808a814f0504086805b02de24940778311061e058407d80a681df05040b78925021a016c0a580a7033203bc216414b82de050402d810d0986109c1fb809f01f505060b789e30282013c1be8971011505060b7801713c6043408b815d0a0e0044016816d0562022c0b98339029606c40a04173802e08e43908045041a1d3a0b7c00f0db505b61ef825e82c304340b6819902f61b6a0aec10d002e04da0aac119123102ce11480b282a7052c1138140806f00dc233834102a500de4f18341052e00da065c92f04220cf405f88e3000e032a0a9c00711c505360d9849482131b942de401d80f60074155801900b616a42bd853d0212046e0e385b0822b056455040f388c60fd4255848712ce094c19240a588ca26fc09e80a481df0b241ee81730cd1030e061846506f62a0409e80ef060203cc0db8411014a2492079c13d06f6119422780ef0b36099c01240bb829a09ac1328107047a0452032c1df038213d44a7896902ce0194124804301e5004e0ef894f01fe25a41238043017606fc00940438712036c021811b00ce063208ac08903a227fc08a414d847e079209dc69f077a1a5a099c1df129d04b60b0880d025a1d6a014c1d10051049602d8132803f007c0f0813b075d047606d823280a7118c02940d3846a29ba061c2411386118406140cf823205fa061c211027a140431884b8817b07242d9407583c601d205dc16712a6287c10d81548003245c00040af87d2128a054c45308a215c204ec24108c60272053c2950526063a051c2f7068d01d6231807480ef094c0ae407584a60314105403b85ee0bd42464037808a2352014c1dd1299005e05489e3041e005c064814c802f005c0ec820f015e244a00bc9e300521c9c0538017019216d408b84db016a06440d08667155900a60928201002e083c0eb84630e4e136c2da8037017a02ec08e802908c6054c0b78143007500a62da81170192136c00b820f03ae118c0cf8727006e01141a188c103f201da00bc20f0192029c00b81250e4e136c2da80b50176045c08e80750052028c4f180d3067a09dc1af804d034223d43dd87b70f661e8c3e28395074a27a2051c117016a278c0ff4017841e028c06780c3002e07ca067c26312e5028e13880c909b616d405a81170402033c051825504260e52067c219019e1eda022c1f5008907fe0ff80cf014627c404c41f983f2002204cc0990f29084e0518787077a0262067c397086e0dcc19687ba80ef084c40c4017802e01dc067426383820b9413081b90891097e16c8426819f10fc067425583421eda110c2c9096212220f8c465027a07c20a9c46309d60e3431240f383a20f8a063c46307ea26742558487084e054c13040778372) (ReplayFast.packedGroup 6 0x143a006c017005200b4127824d08c6043c0068123009501ce0f5807a805b0154059802c80ab00a425b405183ce0472016c035005208cc068804d02720d2a014c1c102ce00cc0ac800d00e207dc1d04021822207b4085401b80a2006c10883da8037006c019802100aa05940148085135600b2014c9ab005101560e1818b01c60432010c9ab038601ca00dc3b900360f4423f89ab03860c3c188802102d203e407181a30315006e0e683b907fa26ac23f830f0112070c11f801a8067005c28180df0066015406e81ed0122036a064c2b9020d01c606480708057032401540538192014a082c0c902090576064818c820f032408340e5819203920abc0c90cb90556064868e8133032404c4153819219ca026c0c9009904be064812e82a30324271414f8192103a09cc0c9027105260648a6c828f03242a74145819213fa0a1c0c90ae904fe0648562827b03242db413b8192148a09bc0c90b7504d606487ec825b032435f412181921f5208dc0c90cf9045606486a48227032437b411181921daa085c0c90cc1042606487748207032436c40fd81921e52079c0c90f0503b6064864481cf032432040e1819219ba06fc0c90f7d0376064880881b703243f440cd819218aa062c0c90c75030e0648634817b032430f40bb819218f2058c0c909d102a6064880c814f032437f40a5819220ba051c0c90f2d027e06486c8813703243f840978192203a04ac0c90f89023606486b8810f032430e408381921b1a03fc0c90d7501f6064851080f703243514079819218ba036c0c90c350156064882c8067032403686fd0f7e00cc03880550f2501b606485b1017d015651287e8806701b402a8033019201543c986c508c6202400b850310560c2c03240558192202431c8019105606bc02a406d806a29cc068824b08c60324245806d0fd1011606486a3008a03da03ac1df089501c603f80170d2600d44d287b680cb052c0a0404380860c8a02fc7310915017606487c280af278c06486ea809f258c375404587da140a004c3c5001100d64f18034807317a40064035819202ea018c08b001d00ae1f483ef0205001e10880070185004e064807e80230ef40d9400993c6032403d803900561b4429e8045001200c401a80130d6e00440a04035807200d402280090eba01f43ab8217043900c601c802b006a011403e86230332046401840458e1e00e401a802b0da2011402786b7028200442318745025a01e2027c039006a01142f48757042e015a022c623005600e401a81990062045c4a88757008a014c35b4045805600e401a8623033200c408b8951001d00c601c803500561b4424b898502fe057435b402b8056035435b402b807200d401586550062188c022804f0eae014e24b81170e220172027c02b0caa00c4077804580e2188a018c02b0caa00e424b8031022e1d5c4fe870f025a017c4a8804505cd00c601c80350e8a013c004875d00de00c2027c2b909f6045408340398e761d1400b86550072077c0328623001e014c3ae804f06b201f408c81eb087610d41a5896514dd019601c853d00ca1cec3a28039001a00243ae8359042e1cec47d80308073005c32a86b7007212b2038c9b300f901a60c884bb031d012e0e0803d8bf6067201dc00d024200f4041803a807b00cc006812106ce021c01dc175145500ce05e800d93e6111c0be800100660034093818280670004019837b010a021c223817d036a036c11980a301be07744c6403386f6000422383cd0e79009e0d38190804b26c401e81c31356009401d801a804b00f44d58245027600ca00ec0c913c61b8200cc9e3067a03cc0138019014a009400e80a908d9009600c8463004a01c4129895901fa195c04a8145074e23da012c463015603cc00c81b9002e076c044842f094a025c04d8025026e078c24980dc804b00640dc84630156076c1398089085e026c04b80f3002e009c110844b06fe009448f81530095009601280e7019205e4140862b031a0cba013c0f3001d00660538027069e06e423180f30442032400c809f033601d40444027814e032404f80f302220d3c0dc8463082e006403f81d503360224062825312b204fc102890f074605140a480cd00d204240bc808d026a065401340198032046c462404b8062240c02540ab87fe09444a2404b809600c201ec083010e090c20089ae805f00bc01e4091805e0242035c02f00d5001e1bd839b06f628b423282ad01da0a4c0588019052a057c24e800706f60b1423a80ab004902c61bd8a2d15020dec23282a30762113c05886f1047502c6232837b15020ec422782a308de1e3c46e80b111be038416288e281c3205c46b802505be26e42a740b186f60382055c0b10156087c03f41098a422282082c7ed0c5e06bc02a87d482071a0c08340f1898e2722011c113004605d205dc017017502f651581b90bf102ee34287cd0f5600fc03f40a7849625641a7810306c102764a8811702fd01563b2805480ff01542e584d7019501562ef85ff0c06015430882d511fa17d202ec2ad020d015e4dd805680ab005c0b9825700aa068402e8613013a01fc4a8811703d6073c2f485bd042a25fc186407f820e177c305816d00fd027602a81a100ba184c04e860b02c60e0c1b1895109820c8c08b8159061a16f204ec383002e05cc02e861300aa068412b838f02c6))) (q (ReplayFast.packedGroup 6 0xd4000800d001e063c284807e8007003c01a800d000200b40018509031d000e01a800d001e00b40018509012d000e01a800d005a003c00182370a12044a016c00f001a000401a807f003a025411b8002804320f4009401f82de0c2c02e400f802e00840094003890202b4240843300050036026835308c6122c11a8017003200d4000800d001e0d54089801f031d003e000811b025a050402b400d801a0d540898069004e030c0bb825a801b015c09a898500f1000e485834909060fa4321803280030004004803100490006000803503be00341178235000628bc0078985014a286c09a400f814e286c027400d802e034401a800d001200040128003001e022c06a803b008626241ae823500f600b405340158066053400a400f8012003a012c009002e00d4000800f000601c4006802f007200dc1cb8119004900de21c8037008100e6006801701aa01c40aa828d0072040a021c03b143602944c280a6808301ec08c8072805f03540388003022600bc0c8403b820a015a002c95100e1000e06a80090002030c05d800307d227a403c40038012000c1828427029d000e0ef8035001a0c84004850f000202ec05e800f0162010416983e512ce0f840b5807100760e2401c8003000a01b2020c9bd018500ee00480bb00e2031400780cd051a0d940838465070601d418e8328807300240f48035064200bc287815d148500be0178235005900de1b88431015d00be01a81190642077c016825d04b606c40f781eb0202023c0d58291050a02d405b80b9086a074c01b823301a2262424c80e905de0104017806b066e050a01bc159045602040c0402d83be00d4004822f045a03440ac802d00e204640d880cf13120a341488285035a12640c0800f05de018c1e882d6805b00b4004803103be08bc068803513120004052835d026900b60ef81af130a08d41168159019e01c4016810715420274019402d94660c32015c98501990036015800d020d00ae015805d0002025422a802c80570024066801701c2000404a8035001e022c0b7807106b200ac293839e801b002400783830002025401a816f06b20024007800d05a60f841f4848302c2151a006c001006a02540b78359001900b60b78035000202541ac88848057002401a8001019a02541cf81cf086a034c1174025806a005c0c8800100f60d6401280f7136e042a012c009001e022c038801701c200d4190810b002e293c070400d82720d22004c00d14e20564231824b001201c4012866b0911009600680ff0065003601a8025005600b401b816712d208c42238235001a254c05483e9033d00de0158055001201c40198375005a00ac07e82d503be298c119402d804a0024038803700660fb401680a101e500b6019835102120d4420b802c806f00dc015c02501a200ec02180a901e600e40198167005629f409040438092034402c8025069a00e416980430065012601d802d021100ee0688025007603cc1ac8989022100ee0068025007204cc019403985aa0d3450e8120804b00240388025014600e400683f300660dd401a82d514ca0344019805f120900e601a80a30092025c01d8368804b00d401c803302ce0144012800d129e030411881cf07ee0fe406c811f00e5014600480a3012e04dc052804900c2059c028841d08460fa40d4806701e900e60518095064200ec48540098bd200e40198009006a016c052809701460b5425a8281137626fc083405b80660ae4083814d06ee29fc02d80a308aa04440378321046a291c21e406f9272028a02fc32101290126052830b012d00262f48035001204a45388a0b02b201241f4801500650026064803906a617a4019800905aa26ec075805c801317a4019803901fa0fac01c80fd028e0ae40948107154205640288187024e06a4004841e80970f440ab81ed025d00a608b801709220a0440b8071051a00a2022c0cd00da0aa4043403d8eca004a01dc149012e0d5404d4023808a008a005c0170015006e02580f7007601ec02580f7003603b4073819100be08dc01e848080bf01ec22b811a8097017c01a807b00de00cc02583ef020e12f41698a1d023501be03d803501f6046a02fc3e9009700d403d8a7d023500f61ad811a8047055c01980230079012615681068047039c019807b009203b40ab8145000e008a024c209046e10d40c2403d87a2011400a81068077003401a801901c2064403d85eb13a900b607e80a306b627a403780e507d2035c0194025801a0e62011c3a100e100664f180c7006a0004231802d020e00cc00c8071004600ec0128087073e10ec04481310936242a012c01900e2008c01d8025006a26cc061842f060a1d0c0a8403b806a005c0118001018e055c00c803300e212fc16a80888047031c019801900e2005c012803508520fa4011893b05aa042a011c001006a031c0198025007606e42318023092e045c0c3403b831e04b4024808c8033009400c86fb0002031c00c803b12b2094c0dc85f9004a118c01e4025818e118c0d4804b13c6006401d8025015607144ac8235010a01da025c9e30382072c000804b00e2054c00080c7006600d423180ab00ee017c044c0170a1e02344d9810a8097005c03880b100fa26cc0a2402d805a278c0d48937046a012c120808584b604ea025c09301e2064c0ed402d87f610a2014c10b0232) (q (ReplayFast.packedGroup 4 0x63c04f800b0572041c1f789e90259002e0098071000a0024001807f011a0a3441e40038da6001400181bd024a032a002c00103d2001c20b800b002a045c4a88033002601140258053000a01fc05c8028802b000400a400b804a002c00ac01309e2125c03f400b804a01c408c80870176033406182a90029001e00382110005001e001800b000e000c077805d01fa01c45128134801b03bc0014007802e017400380710132008407b400780660044001800709f60ae400640078022029409e8003000e0314270815902b625e40414015812201e2008c0170022005408540118026004400182a9027e02fa00ac0150006006400b80f70ebe26da003c007020d0056090801b002a05ba00dc01703210046000801100fa02fa008c0110032020c043818f022a06bc01e4015807e004a008c01b002a023418180190066063c041830b003a041c55083eb0a2a05642108011035201c409489f50256062200ec019022a063c041830b08c2052c4958012803718a403880ff011a01fc512812c802b278c004400f802e006a006c159000b00540834003801e005c001801908c600b400280e1003a05bc02e801f029601940154005806a00040068017001e000c00c894301d60b4c01984ef020e00bc01380a9022e011c002402f806a0034284800e805b) (ReplayFast.packedGroup 1 0x4f180110002000c00b80e102360c7c0028071149e042a002c005002e000c0368007082e003401140058006004400740038022001c00280090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14439 : (runProg 6 (evenMask 217) (s14439,get4 s14439 0) p14439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h58 h61 h64 h76 h78 h84 h91 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s14439 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5835 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1388 91),Z2860,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R u71 Z329 71),Z7199,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1712,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5390 u109 109) u112 112)⟩,⟨Z758,(R u71 Z2022 71),Z4312,(R (R Z5653 u102 102) u106 106)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u121 Z2542 121),(R Z4619 u107 107),(R (R Z5734 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1458,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5248 u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z7440 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1788,Z3384,Z5416⟩,⟨Z897,(R u57 Z2089 57),Z4462,(R Z5670 u106 106)⟩,⟨(R u71 Z1169 71),(R (R Z2611 u118 118) u122 122),Z4684,(R (R Z5758 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6789 u44 44),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 Z1586 91),(R u121 Z2956 121),Z5338⟩,⟨⟨(R Z514 u27 27),(R Z7663 u44 44),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1837,Z3866,(R Z5570 u112 112)⟩,⟨(R u84 Z998 84),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z4514 u102 102) u106 106),(R Z5688 u112 112)⟩,⟨(R u84 Z1221 84),Z2669,(R (R Z4790 u76 76) u107 107),(R Z5785 u106 106)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z6978 u44 44),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1638,(R u121 Z3055 121),(R Z5371 u102 102)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z7763 u28 28) u44 44),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z4216 u106 106),(R Z5615 u106 106)⟩,⟨Z1046,(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z4582 u106 106),(R (R (R Z5709 u102 102) u106 106) u109 109)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z2766 u118 118) u125 125),(R (R Z4858 u76 76) u102 102),(R Z5807 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5848 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1392 91),Z2865,(R Z4891 u76 76)⟩,⟨⟨(R u71 Z333 71),(R (R Z7253 u28 28) u44 44),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1724,(R (R Z3259 u125 125) u128 128),(R Z5399 u112 112)⟩,⟨(R (R Z809 u76 76) u112 112),Z2042,(R Z4392 u109 109),(R Z5658 u102 102)⟩,⟨(R Z1125 u118 118),(R u121 Z2550 121),(R Z4632 u109 109),(R Z5740 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5868,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1485,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z5269 u106 106) u109 109)⟩,⟨⟨(R u65 Z415 65),Z7471,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1814,Z3445,(R Z5522 u106 106)⟩,⟨(R u84 Z903 84),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z4476 u106 106),(R Z5674 u107 107)⟩,⟨Z1182,Z2623,Z4704,(R (R Z5765 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6835 u44 44),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z1591 91),(R u121 Z2963 121),(R Z5353 u106 106)⟩,⟨⟨Z547,(R (R Z7693 u28 28) u44 44),Z547,Z547⟩,Z1857,(R (R Z4012 u76 76) u106 106),Z5586⟩,⟨(R u84 Z1004 84),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4532 u102 102),Z5693⟩,⟨(R u84 Z1226 84),Z2677,(R Z4824 u76 76),(R (R Z5791 u107 107) u109 109)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z6999 u28 28) u116 116),(R Z296 u102 102),(R Z296 u102 102)⟩,(R (R Z1656 u94 94) u128 128),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R Z5375 u106 106) u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z7791 u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1986 7),Z4248,(R Z5620 u107 107)⟩,⟨Z1064,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R Z4594 u107 107) u112 112),(R (R Z5714 u102 102) u106 106)⟩,⟨Z1288,Z2825,(R (R Z4867 u76 76) u106 106),(R Z5812 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 (R u84 Z1425 84) 91),Z2875,(R Z4899 u76 76)⟩,⟨⟨(R u7 Z343 7),Z7301,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1732,Z3318,Z5405⟩,⟨(R u65 Z849 65),Z2075,Z4416,(R Z5662 u102 102)⟩,⟨(R u7 Z1132 7),Z2576,(R Z4643 u109 109),(R Z5745 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6727 u44 44),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z2939 57),(R Z5290 u109 109)⟩,⟨⟨(R u65 Z428 65),(R Z7508 u44 44),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1821,Z3545,Z5527⟩,⟨Z908,Z2207,Z4491,(R (R Z5680 u109 109) u112 112)⟩,⟨(R Z1203 u20 20),Z2658,Z4716,(R (R Z5770 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6859 u44 44),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u91 Z1597 91),(R u57 Z3020 57),Z5357⟩,⟨⟨Z599,(R (R Z7737 u28 28) u44 44),Z599,Z599⟩,(R Z1869 u116 116),(R Z4030 u76 76),Z5596⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2321 u61 61) u173 173),(R Z4550 u102 102),Z5699⟩,⟨(R u57 Z1242 57),Z2719,(R (R Z4839 u76 76) u106 106),(R (R Z5796 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7072 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1692 65),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5381 u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z7813 u44 44) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2007 71),(R Z4286 u112 112),(R Z5628 u109 109)⟩,⟨Z1073,Z2507,(R Z4604 u107 107),(R (R (R Z5718 u102 102) u107 107) u112 112)⟩,⟨Z1328,Z2836,(R (R Z4871 u76 76) u107 107),(R Z5816 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5858,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1433,Z2884,(R Z5200 u109 109)⟩,⟨⟨(R u71 Z365 71),(R Z7407 u44 44),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1760 u102 102) u106 106),Z3351,Z5411⟩,⟨Z882,(R Z2081 u112 112),(R Z4438 u109 109),(R Z5666 u106 106)⟩,⟨(R u71 Z1158 71),Z2596,(R Z4658 u112 112),(R (R (R Z5753 u106 106) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6754 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1580 91),(R u57 Z2946 57),Z5308⟩,⟨⟨Z456,(R Z7639 u44 44),Z456,Z456⟩,Z1828,Z3649,(R Z5540 u102 102)⟩,⟨(R Z940 u20 20),(R (R (R Z2289 u106 106) u107 107) u112 112),Z4502,(R Z5684 u109 109)⟩,⟨(R u84 Z1215 84),(R Z2663 u116 116),Z4730,(R Z5779 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6879 u44 44) u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1614,(R u57 Z3032 57),(R (R Z5363 u102 102) u106 106)⟩,⟨⟨(R u78 Z628 78),(R (R Z7750 u28 28) u44 44),(R u78 Z628 78),(R u78 Z628 78)⟩,(R (R Z1919 u102 102) u109 109),(R Z4046 u76 76),(R Z5606 u102 102)⟩,⟨Z1023,Z2404,(R Z4568 u106 106),Z5704⟩,⟨(R u121 Z1268 121),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4847 u76 76),(R Z5802 u107 107)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z7133 u28 28) u44 44),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u65 Z1700 65),Z3211,(R Z5386 u107 107)⟩,⟨⟨(R u71 Z746 71),(R (R Z7844 u44 44) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2016 71),Z4303,Z5641⟩,⟨Z1079,(R u57 Z2524 57),(R Z4615 u107 107),(R (R (R Z5725 u102 102) u109 109) u112 112)⟩,⟨(R (R Z1340 u94 94) u122 122),Z2855,(R (R (R Z4876 u76 76) u109 109) u112 112),(R Z5826 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5837 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1389 91),Z2862,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R u71 Z330 71),(R Z7211 u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1717,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5394 u109 109)⟩,⟨Z777,(R u71 Z2023 71),(R Z4380 u102 102),(R (R Z5654 u102 102) u107 107)⟩,⟨Z1103,(R u121 Z2544 121),(R Z4620 u107 107),(R (R Z5736 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5865,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1461,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5256⟩,⟨⟨(R u1 Z389 1),(R (R Z7449 u28 28) u44 44),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1794,Z3386,Z5417⟩,⟨Z899,(R u57 Z2095 57),Z4464,(R Z5671 u106 106)⟩,⟨(R u71 Z1171 71),(R (R (R Z2612 u116 116) u118 118) u122 122),Z4692,(R (R Z5759 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6790,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1588,(R u121 Z2957 121),(R Z5344 u109 109)⟩,⟨⟨Z515,(R Z7671 u116 116),Z515,Z515⟩,Z1845,Z3868,Z5575⟩,⟨(R u84 Z999 84),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z4516 u102 102) u106 106),(R Z5689 u112 112)⟩,⟨Z1223,Z2671,(R Z4794 u76 76),(R Z5786 u106 106)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z6982 u28 28),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1640,(R u121 (R u91 Z3057 91) 121),(R Z5372 u102 102)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4224 u109 109),(R Z5616 u106 106)⟩,⟨Z1051,(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z4584 u106 106),(R (R (R Z5710 u102 102) u106 106) u112 112)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2767 u118 118) u125 125),(R (R (R Z4860 u76 76) u106 106) u109 109),(R Z5808 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5849 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1393 91),Z2868,(R Z4892 u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z7254 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1726,(R (R Z3260 u125 125) u128 128),(R Z5401 u112 112)⟩,⟨(R u1 Z828 1),Z2044,Z4400,(R Z5659 u102 102)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2551 121),(R Z4636 u109 109),(R Z5741 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5869,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1487,(R (R Z2928 u118 118) u128 128),(R Z5275 u106 106)⟩,⟨⟨(R u65 Z421 65),(R Z7475 u44 44),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1817 u107 107),Z3498,(R Z5523 u107 107)⟩,⟨(R u84 Z904 84),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z4478 u107 107),(R Z5675 u107 107)⟩,⟨Z1184,Z2632,Z4706,(R (R Z5766 u106 106) u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6844 u28 28) u44 44),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u91 Z1592 91),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5354 u107 107)⟩,⟨⟨Z548,(R Z7694 u28 28),Z548,Z548⟩,Z1862,(R (R Z4014 u76 76) u107 107),(R Z5588 u106 106)⟩,⟨(R u84 Z1007 84),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4544 u102 102),Z5694⟩,⟨(R u84 Z1227 84),Z2678,(R Z4836 u76 76),(R (R Z5792 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7043 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1658 u94 94) u128 128),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5378 u106 106)⟩,⟨⟨(R u7 Z716 7),(R Z7799 u44 44),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1987 7),(R Z4272 u102 102),(R Z5623 u107 107)⟩,⟨Z1067,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R Z4596 u107 107) u112 112),(R (R Z5715 u102 102) u106 106)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2826,(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z5813 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5855,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1427 91),Z2876,(R Z4901 u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z7343 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1741,Z3319,Z5406⟩,⟨(R u65 Z854 65),(R (R Z2077 u102 102) u112 112),(R Z4428 u102 102),(R (R Z5663 u106 106) u107 107)⟩,⟨(R u7 Z1135 7),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4644 u109 109),(R Z5748 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6738 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z2940 57),(R Z5291 u109 109)⟩,⟨⟨(R u65 Z430 65),(R Z7518 u44 44),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1822,Z3546,Z5528⟩,⟨Z909,(R (R Z2210 u44 44) u171 171),Z4492,(R Z5681 u109 109)⟩,⟨(R Z1205 u20 20),(R Z2660 u116 116),Z4718,(R (R Z5772 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6865 u44 44),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u91 Z1598 91),(R u57 Z3021 57),Z5359⟩,⟨⟨Z615,(R (R Z7739 u28 28) u116 116),Z615,Z615⟩,Z1871,(R Z4040 u76 76),Z5597⟩,⟨(R (R u84 Z1020 84) u116 116),Z2401,(R (R Z4560 u106 106) u109 109),Z5700⟩,⟨(R u57 Z1244 57),Z2731,(R (R Z4840 u76 76) u107 107),(R (R Z5797 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7078 u44 44),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1694 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5382 u107 107) u109 109)⟩,⟨⟨(R u71 Z740 71),(R Z7823 u44 44),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2010 71),(R Z4288 u112 112),(R Z5630 u109 109)⟩,⟨Z1074,(R u57 Z2509 57),(R Z4610 u107 107),(R (R Z5719 u102 102) u107 107)⟩,⟨(R (R Z1336 u94 94) u122 122),Z2852,(R (R Z4873 u76 76) u107 107),(R (R Z5819 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5860,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u84 Z1435 84),Z2897,Z5206⟩,⟨⟨(R u71 Z367 71),(R Z7419 u44 44),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1763 u102 102) u106 106),Z3372,Z5413⟩,⟨(R u84 Z891 84),(R (R Z2082 u102 102) u112 112),(R Z4440 u109 109),(R Z5667 u106 106)⟩,⟨(R u71 Z1163 71),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4666 u112 112),(R (R (R Z5754 u106 106) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6760 u44 44),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1583,(R u57 Z2947 57),Z5310⟩,⟨⟨(R u78 Z472 78),(R Z7646 u28 28),(R u78 Z472 78),(R u78 Z472 78)⟩,Z1830,Z3661,(R Z5549 u106 106)⟩,⟨(R u91 (R u84 Z945 84) 91),(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),Z4506,(R Z5685 u109 109)⟩,⟨Z1217,(R Z2664 u116 116),Z4732,(R Z5781 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6913 u44 44),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3045 121),(R (R Z5365 u102 102) u109 109)⟩,⟨⟨(R u78 Z631 78),(R (R Z7755 u28 28) u44 44),(R u78 Z631 78),(R u78 Z631 78)⟩,(R (R Z1922 u102 102) u109 109),(R Z4048 u76 76),(R Z5607 u102 102)⟩,⟨Z1032,Z2407,(R Z4572 u106 106),Z5705⟩,⟨(R u121 Z1270 121),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z4849 u76 76) u102 102) u106 106),(R Z5804 u107 107)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z7163 u44 44),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u65 Z1701 65),Z3231,(R Z5387 u107 107)⟩,⟨(R u71 Z748 71),(R u71 Z2018 71),Z4304,Z5646⟩,⟨Z1082,(R u121 Z2535 121),(R Z4616 u107 107),(R (R Z5728 u102 102) u109 109)⟩,⟨(R u91 Z1369 91),Z2856,(R (R Z4878 u76 76) u109 109),(R Z5830 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5841 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1390 91),Z2863,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R u71 Z331 71),(R Z7223 u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1720,Z3257,(R Z5395 u109 109)⟩,⟨(R u78 Z787 78),Z2030,(R Z4384 u106 106),(R (R Z5655 u102 102) u109 109)⟩,⟨Z1105,(R u121 Z2547 121),(R (R Z4622 u109 109) u112 112),(R (R Z5737 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5866,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1464,Z2914,(R (R Z5259 u102 102) u107 107)⟩,⟨⟨(R u1 Z395 1),(R Z7457 u44 44),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1797,Z3425,Z5519⟩,⟨(R u84 Z901 84),(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z4472 u102 102),(R (R Z5672 u107 107) u109 109)⟩,⟨(R u71 Z1172 71),Z2619,Z4700,(R (R Z5760 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6802 u44 44),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1589,(R u121 Z2961 121),Z5350⟩,⟨⟨(R u91 Z531 91),(R (R Z7683 u44 44) u116 116),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1846,(R Z4002 u76 76),Z5582⟩,⟨(R u84 Z1001 84),Z2310,(R (R Z4524 u102 102) u109 109),(R Z5691 u112 112)⟩,⟨Z1224,Z2672,(R Z4797 u76 76),(R Z5788 u106 106)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z6988 u44 44),(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1654 u94 94) u128 128),(R u121 (R u91 Z3059 91) 121),(R (R Z5373 u106 106) u107 107)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z7765 u28 28) u44 44),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z4232,(R (R Z5617 u107 107) u109 109)⟩,⟨Z1053,(R (R Z2451 u109 109) u112 112),(R Z4586 u106 106),(R (R Z5712 u102 102) u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z2769 u118 118) u125 125),(R (R Z4863 u76 76) u106 106),(R Z5809 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5850 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1421 91),Z2872,(R Z4895 u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z7261 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1729,(R (R Z3261 u125 125) u128 128),(R Z5402 u112 112)⟩,⟨(R u65 Z843 65),Z2047,Z4404,(R Z5660 u102 102)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2556,(R Z4640 u109 109),(R Z5743 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5871,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2929 u116 116) u128 128),(R Z5276 u106 106)⟩,⟨⟨(R u65 Z422 65),(R Z7483 u44 44),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1818,Z3505,(R Z5524 u109 109)⟩,⟨(R u84 Z905 84),(R (R (R Z2161 u46 46) u58 58) u170 170),Z4489,(R Z5677 u107 107)⟩,⟨Z1196,Z2651,Z4708,(R (R Z5767 u106 106) u109 109)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6845 u28 28),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1594,Z3018,(R Z5355 u109 109)⟩,⟨⟨Z551,(R (R Z7695 u28 28) u116 116),Z551,Z551⟩,(R Z1867 u116 116),(R (R Z4020 u76 76) u109 109),(R Z5590 u109 109)⟩,⟨(R u84 Z1008 84),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4546 u102 102),Z5695⟩,⟨Z1228,Z2680,(R Z4837 u76 76),(R (R Z5794 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7049 u44 44),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u1 Z1672 1),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5379 u106 106)⟩,⟨⟨(R u7 Z725 7),(R Z7808 u44 44),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1990 7),(R Z4278 u107 107),(R Z5624 u107 107)⟩,⟨Z1070,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4598 u107 107),(R (R Z5716 u102 102) u106 106)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2827,(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z5814 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5856,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 (R u84 Z1429 84) 91),Z2877,(R Z4903 u76 76)⟩,⟨⟨(R u71 Z363 71),(R (R Z7358 u28 28) u44 44),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1754,Z3323,Z5409⟩,⟨(R u65 Z856 65),(R (R Z2078 u102 102) u112 112),(R Z4432 u106 106),(R (R Z5664 u106 106) u109 109)⟩,⟨(R u7 Z1137 7),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4646 u109 109),(R Z5750 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6744 u44 44),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1553,(R u57 Z2941 57),(R Z5296 u112 112)⟩,⟨⟨Z440,(R (R Z7593 u28 28) u44 44),Z440,Z440⟩,Z1824,Z3559,Z5529⟩,⟨Z910,(R (R Z2212 u44 44) u171 171),Z4494,(R Z5682 u109 109)⟩,⟨Z1212,(R Z2661 u116 116),Z4722,(R (R Z5773 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6874 u44 44),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1603,(R u57 Z3029 57),Z5361⟩,⟨⟨Z618,(R (R Z7744 u28 28) u44 44),Z618,Z618⟩,Z1879,(R Z4042 u76 76),(R (R Z5598 u102 102) u106 106)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2402,(R (R Z4562 u106 106) u112 112),Z5702⟩,⟨(R Z1256 u27 27),Z2735,(R (R Z4841 u76 76) u109 109),(R (R Z5800 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7079,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1695 65),(R (R Z3121 u116 116) u122 122),(R (R Z5383 u107 107) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z7827 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2012 71),Z4292,(R Z5631 u109 109)⟩,⟨Z1075,(R u57 Z2512 57),(R Z4613 u107 107),(R (R Z5723 u102 102) u107 107)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2853,(R (R Z4874 u76 76) u107 107),(R (R Z5821 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5861,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1438 84),(R (R (R Z2899 u54 54) u64 64) u184 184),Z5233⟩,⟨⟨(R u71 Z368 71),Z7420,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1764 u102 102) u106 106),Z3373,Z5414⟩,⟨(R u84 Z892 84),Z2083,Z4448,(R Z5668 u106 106)⟩,⟨(R u71 Z1165 71),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4667 u112 112),(R (R Z5756 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u91 Z1584 91),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5312⟩,⟨⟨(R u78 Z483 78),(R (R Z7648 u28 28) u44 44),(R u78 Z483 78),(R u78 Z483 78)⟩,Z1831,Z3823,(R (R Z5552 u107 107) u112 112)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),Z4508,(R Z5686 u109 109)⟩,⟨(R u84 Z1219 84),Z2667,(R Z4782 u76 76),(R Z5782 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6942 u44 44),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3046 121),(R (R Z5366 u102 102) u112 112)⟩,⟨⟨(R Z651 u109 109),(R (R Z7757 u28 28) u116 116),(R Z651 u109 109),(R Z651 u109 109)⟩,(R Z1923 u109 109),Z4200,(R (R Z5609 u106 106) u109 109)⟩,⟨Z1038,Z2413,(R Z4576 u106 106),Z5707⟩,⟨(R u121 Z1271 121),Z2758,(R (R Z4854 u76 76) u102 102),(R Z5805 u107 107)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7192 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1703 65),(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5388 u107 107)⟩,⟨(R u71 Z749 71),(R u71 Z2019 71),Z4306,Z5648⟩,⟨Z1088,(R u121 Z2538 121),(R Z4617 u107 107),(R (R Z5730 u102 102) u109 109)⟩,⟨(R u91 Z1372 91),Z2858,(R (R Z4879 u76 76) u109 109),(R Z5831 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5845 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u91 Z1391 91),Z2864,(R Z4889 u76 76)⟩,⟨⟨(R u71 Z332 71),(R Z7244 u44 44),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1723,(R (R Z3258 u125 125) u128 128),(R Z5396 u109 109)⟩,⟨(R u78 Z798 78),Z2041,(R Z4386 u107 107),(R Z5657 u102 102)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u121 Z2548 121),(R Z4628 u109 109),(R Z5738 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5867,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5266 u102 102)⟩,⟨⟨(R u1 Z398 1),(R Z7470 u44 44),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1813 u107 107),Z3427,(R Z5521 u102 102)⟩,⟨(R u84 Z902 84),Z2145,(R Z4474 u106 106),(R (R Z5673 u107 107) u112 112)⟩,⟨(R u71 Z1175 71),Z2620,Z4702,(R (R (R Z5761 u106 106) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6814 u44 44),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1590 91),(R u121 Z2962 121),(R Z5352 u102 102)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z7691 u28 28),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1848,(R (R Z4008 u76 76) u102 102),Z5584⟩,⟨(R u84 Z1002 84),Z2313,(R (R Z4526 u102 102) u112 112),(R Z5692 u112 112)⟩,⟨(R u84 Z1225 84),Z2674,(R (R Z4817 u76 76) u107 107),(R (R (R Z5789 u107 107) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z6997 u28 28) u44 44),(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R Z1655 u94 94) u128 128),Z3071,(R (R Z5374 u106 106) u109 109)⟩,⟨⟨(R u7 Z713 7),(R Z7767 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z4244,(R Z5619 u107 107)⟩,⟨Z1058,(R (R Z2452 u107 107) u112 112),(R Z4588 u106 106),(R (R Z5713 u102 102) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z2770 u118 118) u125 125),(R (R Z4866 u76 76) u106 106),(R Z5810 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5852 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 (R u84 Z1422 84) 91),Z2873,(R Z4896 u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z7287 u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1730,(R Z3263 u125 125),Z5403⟩,⟨(R u65 Z845 65),Z2062,Z4414,(R Z5661 u102 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2560,(R Z4642 u109 109),(R Z5744 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5872,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1496 u94 94) u125 125),(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5283 u107 107)⟩,⟨⟨(R u65 Z424 65),(R (R Z7484 u44 44) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1819,Z3517,Z5526⟩,⟨(R u84 Z906 84),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z4490,(R Z5678 u107 107)⟩,⟨Z1197,Z2656,Z4712,(R (R Z5769 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6852 u44 44),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1595,(R u57 Z3019 57),(R Z5356 u112 112)⟩,⟨⟨Z557,(R Z7727 u44 44),Z557,Z557⟩,(R Z1868 u116 116),(R Z4028 u76 76),(R Z5591 u112 112)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4548 u102 102),Z5696⟩,⟨Z1235,Z2683,(R (R Z4838 u76 76) u102 102),(R (R Z5795 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z7050,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1689 65),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5380 u106 106)⟩,⟨⟨(R u71 Z736 71),(R Z7810 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1992 7),(R Z4284 u109 109),(R Z5627 u109 109)⟩,⟨Z1072,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4600 u107 107),(R (R (R Z5717 u102 102) u107 107) u109 109)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2830,(R (R Z4870 u76 76) u107 107),(R Z5815 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5857,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1431 84),Z2878,(R Z5199 u107 107)⟩,⟨⟨(R u71 Z364 71),(R (R Z7360 u28 28) u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1759 u102 102) u106 106),Z3326,Z5410⟩,⟨Z864,(R (R Z2080 u102 102) u112 112),(R Z4434 u107 107),(R (R Z5665 u106 106) u112 112)⟩,⟨(R u7 Z1149 7),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4652 u112 112),(R Z5752 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6745,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1557,(R u57 Z2945 57),Z5301⟩,⟨⟨Z450,(R Z7633 u28 28),Z450,Z450⟩,Z1825,Z3642,Z5530⟩,⟨Z915,(R (R Z2213 u44 44) u171 171),Z4498,(R Z5683 u109 109)⟩,⟨(R u84 Z1213 84),(R Z2662 u116 116),Z4724,(R Z5777 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6878 u44 44),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1606,(R u57 Z3030 57),Z5362⟩,⟨⟨(R Z620 u14 14),(R (R Z7746 u28 28) u116 116),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1894,(R Z4044 u76 76),(R Z5603 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2403,(R (R Z4564 u106 106) u112 112),Z5703⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4843 u76 76),(R (R Z5801 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z7124 u44 44),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1698 65),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5385 u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z7828 u44 44) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2013 71),Z4301,(R Z5636 u112 112)⟩,⟨Z1077,(R u57 Z2518 57),(R Z4614 u107 107),(R (R Z5724 u102 102) u107 107)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2854,(R (R Z4875 u76 76) u107 107),(R (R Z5822 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5862,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5245⟩,⟨⟨(R u71 Z369 71),Z7428,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1773,Z3382,Z5415⟩,⟨(R u84 Z894 84),(R u57 Z2086 57),Z4452,(R Z5669 u106 106)⟩,⟨(R u71 Z1167 71),(R (R Z2610 u116 116) u122 122),Z4676,(R (R Z5757 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6783 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 Z1585 91),(R u121 Z2955 121),(R Z5331 u107 107)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z7650 u28 28) u116 116),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,Z1834,Z3854,(R Z5557 u107 107)⟩,⟨(R u84 Z997 84),(R (R (R Z2292 u76 76) u106 106) u107 107),Z4510,(R Z5687 u112 112)⟩,⟨(R u84 Z1220 84),Z2668,(R Z4783 u76 76),(R Z5784 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z6955 u44 44),Z247,Z247⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 (R u91 Z3048 91) 121),(R Z5370 u102 102)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z7761 u28 28) u116 116),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,Z1925,Z4204,(R Z5612 u106 106)⟩,⟨Z1041,(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z4580 u106 106),(R (R (R Z5708 u102 102) u106 106) u107 107)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2761,(R (R Z4857 u76 76) u102 102),(R Z5806 u107 107)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z7198 u44 44),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1704 65),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5389 u107 107)⟩,⟨(R u71 Z751 71),(R u71 Z2021 71),Z4308,Z5652⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u121 Z2541 121),(R Z4618 u107 107),(R (R Z5731 u102 102) u109 109)⟩,⟨(R u91 Z1377 91),Z2859,(R (R Z4881 u76 76) u109 109),(R Z5833 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14439 ok14439)
