import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 111060607123476) (lf 57349)) (node (lf 12819095703) (lf 116554944118795) (lf 999906875724578884) (lf 12819095703)) (node (lf 104466222563498) (lf 7527091336166825705524) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253801626) (lf 1103464382010146836) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 9740205143287027277830) (lf 3342673) (lf 7231871359099246788634) (lf 9740205143287027277830)) (node (lf 99517413499013) (lf 7895981166252251250712) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1035927976699265078) (lf 1613893) (lf 1613893)) (node (lf 7047258211) (lf 134703731900490) (lf 7047258211) (lf 7047258211))) (node (node (lf 10805715085) (lf 9059926027) (lf 909815090625691680) (lf 10805715085)) (node (lf 3020201997) (lf 918828887084204060) (lf 3020201997) (lf 3020201997)) (node (lf 129206375243971) (lf 8486457149184428113996) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833871) (lf 7674566185375712411656) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7895918115861830975622) (lf 954862086109429812) (lf 1044936280029069354) (lf 7895918115861830975622)) (node (lf 169328347856916) (lf 126450683117596) (lf 169328347856916) (lf 169328347856916)) (node (lf 941365585509941392) (lf 1008926170010091610) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284664) (lf 7010501415318493364236) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597573) (lf 3326247) (lf 720658408449245206) (lf 1597573)) (node (lf 53328528744465) (lf 119853479051275) (lf 1071984262045827142) (lf 53328528744465)) (node (lf 69823216672815) (lf 116560312827956) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909938767) (lf 1103503964563554326) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1663115) (lf 3318163) (lf 999900282681540634) (lf 1663115)) (node (lf 127005875298467) (lf 7896071238244798824472) (lf 127005875298467) (lf 127005875298467)) (node (lf 954875284611965122) (lf 116561118134336) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 108203214782563847118798886) (lf 134705073340486) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 918817891967762443) (lf 7453250307880231714852) (lf 10403094675)) (node (lf 7449485359) (lf 1053941275965161500) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 126457528238156) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 12349145096) (lf 974899) (lf 974899))) (node (node (lf 88520954929289) (lf 954863185621057590) (lf 8560199074089963962416) (lf 88520954929289)) (node (lf 34638307581975) (lf 810742497637990444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1117015860944076896) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 882806691430170636) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1044936278686892054) (lf 1409392645)) (node (lf 1008911880453079184) (lf 1138788) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047604256) (lf 1035926877187637300) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708973726) (lf 16443015204) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 253969) (lf 3228009) (lf 738678304516898848) (lf 253969)) (node (lf 15637880997) (lf 918817893578801176) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 8634112159970596012096) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1103512766159634536) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801187861) (lf 109960223064092) (lf 114360215797796) (lf 46732801187861)) (node (lf 1450033) (lf 1117002666804314140) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 111059801817096) (lf 2040053) (lf 2040053))) (node (node (lf 10404368998033136959498) (lf 1053947874981527616) (lf 122058139484230) (lf 10404368998033136959498)) (node (lf 135802505322647) (lf 109962706092076) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 1032292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 122055186694156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 130851950936086) (lf 7231862348606289805445)) (node (lf 15235113123) (lf 16644137080) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 9150503894947532996662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 134701583482922) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1433759) (lf 3408249) (lf 96767761055776) (lf 1433759)) (node (lf 129204361732267) (lf 981868290106933272) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035209) (lf 119860189937736) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411962027) (lf 828744803935240200) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 30238247673875) (lf 900814492534374444) (lf 882796791127900198) (lf 30238247673875)) (node (lf 3691421747) (lf 117654455762972) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1008923970986836054) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 13422911560) (lf 1071984267011932264) (lf 2214846487)) (node (lf 136901614297241) (lf 119858310889516) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 1103486371437723656) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7674566191972782178324) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 127553281785876) (lf 548869)) (node (lf 1318945) (lf 14227767307) (lf 122058944790596) (lf 1318945)) (node (lf 104465551409306) (lf 7527136372163099492404) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853205) (lf 1103478675661520916) (lf 14832853205) (lf 14832853205))) (node (node (lf 10268844169) (lf 3473749) (lf 8191102050933888303130) (lf 10268844169)) (node (lf 56628540137507) (lf 774702707247513624) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530505183301) (lf 100064014663734) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 134705745166440) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456905) (lf 117656804573195) (lf 1044923081460072480) (lf 11879456905)) (node (lf 103915460059301) (lf 94564711235612) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314768067) (lf 117661435084876) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438291503) (lf 7231862342004387381256) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 98962757812235) (lf 1044928579018211370) (lf 1253401)) (node (lf 101716973740181) (lf 8456536092) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1035947767908565082) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 8781388846397831544844) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1204363) (lf 3178801) (lf 90170020102166) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 1117012563415990362) (lf 127557308317776) (lf 87046200935750735069642768)) (node (lf 12953575607) (lf 963869283015376948) (lf 12953575607) (lf 12953575607)) (node (lf 69825364418639) (lf 134702523744288) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 936833390257684506) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 105563317338136) (lf 11208532105) (lf 11208532105)) (node (lf 954875284410613892) (lf 9150566950839874437184) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 16443326538) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013723795) (lf 1008889888475185176) (lf 8560081973902582349860) (lf 12013723795)) (node (lf 7449468967) (lf 100062269456412) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301381) (lf 13691240524) (lf 121510062301381) (lf 121510062301381)) (node (lf 1666396739890462770) (lf 7453340364479616499720) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715631349909) (lf 100062269456395) (lf 104465953243198) (lf 101715631349909)) (node (lf 11437512784544503578646) (lf 7896026213243641315372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 1035951068054077536) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 12349177868) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 882787995034877974) (lf 4630814725)) (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 126455917625396) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 1103475378334548006) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723245044590002182) (lf 3244399) (lf 8191093047033168429088) (lf 81605370723245044590002182)) (node (lf 15637815433) (lf 8634031073187070640152) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874311) (lf 12885934144) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598311496) (lf 7453115184498247565320) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 117110136283283) (lf 123151744991239) (lf 792724798580326438) (lf 117110136283283)) (node (lf 1369121227842879504) (lf 112156897542172) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731147) (lf 116556689080404) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 127552476479496) (lf 8523817079) (lf 8523817079))) (node (node (lf 981871590588432522) (lf 105562176995392) (lf 13557497930) (lf 981871590588432522)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 15436071014) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 82473304375316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3227975) (lf 6272613645666841002010) (lf 319495)) (node (lf 29140078338053) (lf 900803493189877784) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602263833815416992) (lf 9150539923744552026166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214430625952) (lf 1103509463463952426) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1187857) (lf 3506553) (lf 101165807747104) (lf 1187857)) (node (lf 11745452195) (lf 9150593950447406153752) (lf 11745452195) (lf 11745452195)) (node (lf 127556839309448) (lf 1008916276150272072) (lf 127556839309448) (lf 127556839309448)) (node (lf 130857656139946) (lf 8559964864919107715080) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 84022336846697872777953286) (lf 981879282806915083) (lf 11140644902) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 117656200593436) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292496) (lf 1035945568885309526) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1117028512710705334) (lf 7674539165976971395084) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228112411) (lf 963882479503720524) (lf 936853181466984510) (lf 4228112411)) (node (lf 12416622745) (lf 9150593961442522431532) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 1103496267042521096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 7010456384819777716246) (lf 286739)) (node (lf 53328528793625) (lf 981902375571374166) (lf 1044946171204288582) (lf 53328528793625)) (node (lf 12953559221) (lf 109963242962996) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1103496267847827476) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3424599) (lf 828759098794573850) (lf 1138699)) (node (lf 10847144912193109417990) (lf 810731502521712664) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926090784102505085681668) (lf 136351656640566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 1103503967247908926) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027202705) (lf 83571943637016) (lf 8560226086891635212320) (lf 14027202705)) (node (lf 846773498580123812) (lf 94566456066076) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634058124478159274122) (lf 1008918473428697164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 828753600028393480) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 12080021515) (lf 999900284157935664) (lf 18143619751945)) (node (lf 103915996881045) (lf 1117021358502264860) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 126458467762266) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 765688907164893196) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597587) (lf 3326257) (lf 7453250300183650320406) (lf 1597587)) (node (lf 123708011454623) (lf 15033491552) (lf 130857453863016) (lf 123708011454623)) (node (lf 106115691372703) (lf 8265123228703135580212) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 1103503965234642976) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112711552868493) (lf 3375461) (lf 1071941381092065306) (lf 112711552868493)) (node (lf 15637815463) (lf 7822320290746845429784) (lf 15637815463) (lf 15637815463)) (node (lf 47834058006599) (lf 123158187999296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787996386) (lf 1103503968455868496) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1220629) (lf 10200743943) (lf 1044936279626416164) (lf 1220629)) (node (lf 12819243183) (lf 963875879145439260) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989769924) (lf 117661971955796) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 720660063086346376) (lf 1116992772206690358) (lf 1044939579503476798) (lf 720660063086346376)) (node (lf 105015777091751) (lf 9150404810258172526636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531270608053633044) (lf 15033417824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 855760899712466956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 10066903062) (lf 11074084997)) (node (lf 11208532131) (lf 126452897923174) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 1116991672091082804) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 134701315047462) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433745) (lf 3482023) (lf 7674593220167616217120) (lf 1433745)) (node (lf 1044931881714614408) (lf 8265105198911463276568) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120437257) (lf 116561655005256) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 828743704423596040) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283269) (lf 1105948) (lf 936849888703545382) (lf 117110136283269)) (node (lf 11879702701) (lf 981901273039798300) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 136353669906516) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 81373255860236) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 963880280480464968) (lf 999913478834339920) (lf 18143888187405)) (node (lf 12416639157) (lf 954857685714108460) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419007622332438) (lf 16644030584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 693635711173345300) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3408201) (lf 7453205266386399789082) (lf 1368199)) (node (lf 10773348923200854310916) (lf 1053925882802176024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 117659958689846) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1103496269726875696) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 3416479) (lf 999900283084193824) (lf 5435957261)) (node (lf 1417261) (lf 10201366552) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 109959619313736) (lf 58829979623499) (lf 58829979623499)) (node (lf 876621) (lf 693629114103578632) (lf 876621) (lf 876621))) (node (node (lf 100615582834835) (lf 11543830572) (lf 114360350015526) (lf 100615582834835)) (node (lf 1499315) (lf 14630469660) (lf 1499315) (lf 1499315)) (node (lf 123709085573325) (lf 8634112172065223917654) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924214) (lf 828750301761896460) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375858207) (lf 112159514984524) (lf 111063425695806) (lf 6375858207)) (node (lf 16711688377) (lf 94566456524844) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1103472078054785036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408153) (lf 101165002440724) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8191048005539336503318) (lf 1106053)) (node (lf 35736342732817) (lf 14362402902) (lf 14898937926) (lf 35736342732817)) (node (lf 35738356211759) (lf 112162266251316) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001999) (lf 134702523662358) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 614411) (lf 3440987) (lf 855785094605422618) (lf 614411)) (node (lf 15503515811) (lf 8264961083723387158552) (lf 15503515811) (lf 15503515811)) (node (lf 117111747322053) (lf 9150485886046581620800) (lf 117111747322053) (lf 117111747322053)) (node (lf 56631493189671) (lf 16443277380) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812127763) (lf 864774700399067160) (lf 8781695102167609573408) (lf 1812127763)) (node (lf 846773498580074636) (lf 981883680853491740) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921869) (lf 1035940071327170636) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344681134) (lf 96766150443016) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1261025489527668744) (lf 98964502642699) (lf 107763951239216) (lf 1261025489527668744)) (node (lf 9002857884217955877012) (lf 136347898544156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 14630764634) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 7674638245168773726220) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 872488965) (lf 3473717) (lf 101165136658454) (lf 872488965)) (node (lf 123708011454609) (lf 126452897726564) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 981883683269722164) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 134702523777060) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 122056126218266) (lf 7527046280383705464964)) (node (lf 12416589989) (lf 900803495069286424) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 1053947873035321408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787996326) (lf 16443572328) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 46732801122323) (lf 83571339624459) (lf 936838887815823396) (lf 46732801122323)) (node (lf 16040452267) (lf 1116998268757737500) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989720716) (lf 119860995244116) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 936823494653034504) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635262088) (lf 963875882433953856) (lf 1044942878038360132) (lf 828750302635262088)) (node (lf 135802102669479) (lf 864785693166534700) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 15704342628) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 9395814412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 114359276273686) (lf 13221601413)) (node (lf 11476983971) (lf 1117021359509012586) (lf 11476983971) (lf 11476983971)) (node (lf 141300197695665) (lf 9150485880549023481910) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 1103503965637296166) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695883) (lf 3473779) (lf 765699902281170976) (lf 1695883)) (node (lf 10994466657705893576714) (lf 963853891597418520) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532530700077023240) (lf 117661166649416) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449960523) (lf 8559955857719852957704) (lf 7449960523) (lf 7449960523))) (node (node (lf 7822230218758660702340) (lf 810742499986800684) (lf 1071957877524906022) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 1117009263874179100) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 8486484176279750525014) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 82472767504396) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 1053952273028038728) (lf 15570763880) (lf 1279038238836817932)) (node (lf 106115288719513) (lf 117659287601196) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 1103472077786349576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 8559982885914686996500) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 738675005982015514) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 6641602569237720039448) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235326147) (lf 1008906378800791606) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103512762401538096) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3441023) (lf 882793492593016864) (lf 3288604689)) (node (lf 24741897609229) (lf 128653061865496) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 136352864600136) (lf 113813212455107) (lf 113813212455107)) (node (lf 630829) (lf 828750301493461000) (lf 630829) (lf 630829))) (node (node (lf 118209782161559) (lf 864790093561856052) (lf 96768432144426) (lf 118209782161559)) (node (lf 1466515) (lf 1053965465221333020) (lf 1466515) (lf 1466515)) (node (lf 123709085556881) (lf 128657222615126) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 87970325725196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966595743) (lf 1117004866834595916) (lf 127556100358206) (lf 14966595743)) (node (lf 12819341483) (lf 128654404042796) (lf 12819341483) (lf 12819341483)) (node (lf 122610245001371) (lf 134699570216972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 107762072190996) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 114359142055956) (lf 90117)) (node (lf 14966579351) (lf 1035944471588290644) (lf 1044942872669372484) (lf 14966579351)) (node (lf 104466222563482) (lf 8043600170231632674868) (lf 104466222563482) (lf 104466222563482)) (node (lf 990912328639266970) (lf 1103469879568367636) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 9731907717) (lf 3375445) (lf 747682205236772890) (lf 9731907717)) (node (lf 810742502000967812) (lf 8264916047727113371672) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734143692867) (lf 1053942375477182518) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778806309) (lf 134704134553680) (lf 6778806309) (lf 6778806309))) (node (node (lf 11879456909) (lf 94567060045835) (lf 936836688792567840) (lf 11879456909)) (node (lf 97318390292645) (lf 954857684640038940) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 116561923440716) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833839) (lf 87970057289736) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026202252887867526) (lf 963869285364187188) (lf 909820588183830570) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 128649974808604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322190992) (lf 8486511200076538052698) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 7453223273088327909388) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1204359) (lf 3162411) (lf 87970996813846) (lf 1204359)) (node (lf 53330676293657) (lf 119856096378970) (lf 122059347443786) (lf 53330676293657)) (node (lf 69823216672799) (lf 954862085505450036) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451415) (lf 1103509462121775126) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1155085) (lf 3342687) (lf 8191210137324945391642) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214755541699262988326) (lf 134705744511046) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013707411) (lf 954846692946640920) (lf 93469494558756) (lf 12013707411)) (node (lf 3154468903) (lf 12080021532) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 128656551526476) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 999900281473581064) (lf 811091) (lf 811091))) (node (node (lf 101715631349911) (lf 963870384875814966) (lf 114361021104176) (lf 101715631349911)) (node (lf 65424633159703) (lf 8633886968994110799916) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 123153758847072) (lf 14430134419) (lf 14430134419)) (node (lf 141303889002688) (lf 101164465569804) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 855766397270605846) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 136348502524004) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1441187619047604256) (lf 1053941275965554740) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708908190) (lf 1103503965503078436) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 253963) (lf 3309929) (lf 7453223284083444187168) (lf 253963)) (node (lf 15637717129) (lf 112160387203096) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 126456722931776) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 5460866824533992112136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980732527781374738436) (lf 112159246352412) (lf 122056797306916) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 963882476215304220) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1008922873220038740) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 114358336749576) (lf 2007253) (lf 2007253))) (node (node (lf 10671579283) (lf 12886007872) (lf 127555697705030) (lf 10671579283)) (node (lf 7010591510958326464662) (lf 9150485875051465343020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 136347898544228) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 127552744914956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8560289131788860375062) (lf 1105927)) (node (lf 8338730055520019054755) (lf 1106046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545760) (lf 954863183272247350) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1013431976714698912) (lf 1103496269324222506) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695903) (lf 3424633) (lf 8560081971703559094304) (lf 1695903)) (node (lf 11611234467) (lf 1008889886126374936) (lf 11611234467) (lf 11611234467)) (node (lf 127557309112516) (lf 981894678385999944) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407411765419) (lf 675614715594063880) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238650343447) (lf 918828887084204043) (lf 107763280150566) (lf 30238650343447)) (node (lf 3557187619) (lf 1035945568885194780) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395921) (lf 8486511197877514797142) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 7231817308207136849932) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128799) (lf 1117002667811340360) (lf 882809985267433534) (lf 4228128799)) (node (lf 12953526453) (lf 981879285223211052) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 1103489669972656136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 87970862596116) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 6125012669280108625942) (lf 286727)) (node (lf 35736342749213) (lf 1117009264881107028) (lf 127556503011396) (lf 35736342749213)) (node (lf 1581245) (lf 8043645206227906461748) (lf 1581245) (lf 1581245)) (node (lf 14832853197) (lf 134702523645972) (lf 14832853197) (lf 14832853197))) (node (node (lf 13490069641) (lf 3490133) (lf 6494019610548032061466) (lf 13490069641)) (node (lf 56628540203047) (lf 6715425574329711493144) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 126456051843126) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 134706147819630) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940553) (lf 123154362793995) (lf 1071944679626948640) (lf 14026940553)) (node (lf 95119232770189) (lf 1035922479140667420) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 963882478899740748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 7453223270889304653832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768341) (lf 1035926879402246196) (lf 101166881488944) (lf 18143619768341)) (node (lf 99517816152213) (lf 1053968763756265500) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 14630551642) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 747674508655378444) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1335435) (lf 3211569) (lf 828753600967917590) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 119855828156506) (lf 130855843250256) (lf 87046201075363972919787536)) (node (lf 12953575599) (lf 8486466143189543338036) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 1103489671583268896) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 10335338522) (lf 81000833945388945089052676)) (node (lf 15637733541) (lf 9150449835259330035736) (lf 15637733541) (lf 15637733541)) (node (lf 954875284611965060) (lf 1008911876358930496) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407277777063) (lf 1103503968053215306) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161207443) (lf 83571944226840) (lf 101166076182564) (lf 14161207443)) (node (lf 7449600047) (lf 1053942375476805660) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 1117004866230616140) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 104462731952136) (lf 2023669) (lf 2023669))) (node (node (lf 101715094446217) (lf 1035927978913873974) (lf 909831590682116158) (lf 101715094446217)) (node (lf 11437512780695877238806) (lf 8043600165833586163756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186922681647172) (lf 128657893703776) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227907) (lf 999900281742016524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 78582687194285503361908741) (lf 3277119) (lf 107762206408726) (lf 78582687194285503361908741)) (node (lf 2886000675) (lf 15435874315) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 128654940913716) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 1103478676869480486) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187979) (lf 3285391) (lf 8560027928508030550048) (lf 1187979)) (node (lf 15637880969) (lf 116558433779736) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 8486421118188385828936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598295112) (lf 76974940848136) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 99516071190661) (lf 123154362794012) (lf 96768163708966) (lf 99516071190661)) (node (lf 11215908654132681342992) (lf 1035940071326973980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 126458065109076) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 130851011411976) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 105561572507659) (lf 999910180299456586) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 112161729380396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1117019159881777254) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 8559964871516177481748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3260743) (lf 828750302701420570) (lf 581639)) (node (lf 55528894341157) (lf 954846689523630104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 963870382527004726) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 134702523875376) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 3539321) (lf 909828290536620064) (lf 1140957193)) (node (lf 15772016811) (lf 1008889887871205400) (lf 15772016811) (lf 15772016811)) (node (lf 127557309112456) (lf 1035937872303915080) (lf 127557309112456) (lf 127557309112456)) (node (lf 130857655943338) (lf 5903651732698609958920) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 84023517438318590189256710) (lf 94564711235595) (lf 999890383050162214) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 1008926169741606940) (lf 1482931) (lf 1482931)) (node (lf 12396644407632502259728) (lf 1053959967663226966) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 84671790792716) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 981896874993221643) (lf 12751257662) (lf 6375596059)) (node (lf 16711622837) (lf 1008900882987483180) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 16442785800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 91269397528596) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 693636810684973078) (lf 548883)) (node (lf 53330676293663) (lf 1008923973335646294) (lf 1071967769371164742) (lf 53330676293663)) (node (lf 12953559213) (lf 7896125296833490157620) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 16442884116) (lf 1826911) (lf 1826911))) (node (node (lf 106507) (lf 3490135) (lf 792718201510559770) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8633886957998994522136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342723) (lf 12214845494) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 1103509464806129726) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1204243) (lf 774702707851493400) (lf 122056528871456) (lf 1204243)) (node (lf 792728653582860428) (lf 864790088797028380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 123158993305676) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 7453232278088559411208) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1261025489527685140) (lf 12080734260) (lf 1044936280431722544) (lf 1261025489527685140)) (node (lf 9002857885867424759972) (lf 128651317035036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151171) (lf 1035947769519194202) (lf 5839151171) (lf 5839151171)) (node (lf 140753864720572) (lf 93467883945996) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1597603) (lf 3375413) (lf 792716002487304214) (lf 1597603)) (node (lf 106113677861009) (lf 15033171979) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819292335) (lf 981883681524891700) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195679) (lf 1103509462792863776) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112711552835717) (lf 3391845) (lf 114359544709146) (lf 112711552835717)) (node (lf 12416508041) (lf 7896107267041817853976) (lf 12416508041) (lf 12416508041)) (node (lf 56630151028807) (lf 9150593972437638709312) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 1103509466014089296) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29138736029715) (lf 10201653272) (lf 855774093852000292) (lf 29138736029715)) (node (lf 16040468655) (lf 105559827677212) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 9150548947436481200212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 107761266884616) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278484) (lf 100064618856502) (lf 909834889216999492) (lf 828750302635278484)) (node (lf 105015777091735) (lf 819749698637578284) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922681532436) (lf 1117015861346893920) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 104463000387596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 999881586957139990) (lf 13221568645)) (node (lf 11476967587) (lf 15704580202) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171361) (lf 864791190724673590) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556703776) (lf 1103492970520854566) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695889) (lf 3359091) (lf 91270202834976) (lf 1695889)) (node (lf 1044936279761125512) (lf 963853889852588056) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 9150539933640156676168) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 666607516339306504) (lf 16712016073) (lf 16712016073))) (node (node (lf 810731505810817156) (lf 229387) (lf 12349390886) (lf 810731505810817156)) (node (lf 12953460911) (lf 116554944118812) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 14228111444) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 8559955859918876213260) (lf 8523800663) (lf 8523800663))) (node (node (lf 10477894764999764770828) (lf 981894678989979720) (lf 1044949475108126800) (lf 10477894764999764770828)) (node (lf 101717107974297) (lf 8634031084182186917932) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068439) (lf 1103458883646619656) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293453) (lf 7453178241490100633620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3457353) (lf 7674566195271317061658) (lf 1122313)) (node (lf 10773348927598900822020) (lf 10200776728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97322144410151951708749891) (lf 963870384271835190) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459523) (lf 16443113520) (lf 7181459523) (lf 7181459523))) (node (node (lf 2214731785) (lf 3359103) (lf 1044936279357980704) (lf 2214731785)) (node (lf 26941055131685) (lf 83571340247064) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829174300739) (lf 126457259802696) (lf 58829174300739) (lf 58829174300739)) (node (lf 876589) (lf 7453178234893030866952) (lf 876589) (lf 876589))) (node (node (lf 118207768879251) (lf 11543085067) (lf 122056931524646) (lf 118207768879251)) (node (lf 12282388643) (lf 1117012562409111580) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 126458199326806) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924200) (lf 7231844329804901122060) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805829787) (lf 1035940073541779532) (lf 8560199081786545356862) (lf 10805829787)) (node (lf 136902151184537) (lf 8634112148975479734316) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 1103473177566429196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490073) (lf 12349243412) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 8781343815899115896854) (lf 1138821)) (node (lf 53328528777233) (lf 1117010364392734806) (lf 15570108486) (lf 53328528777233)) (node (lf 35738356211743) (lf 8043735278220454035508) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701911) (lf 134700241305622) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1155211) (lf 3490139) (lf 101165405093914) (lf 1155211)) (node (lf 12282355879) (lf 8486322012608304431128) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 918839883811356736) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1103509465208782916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3422740499) (lf 900803497418096664) (lf 747687702794911780) (lf 3422740499)) (node (lf 3288719403) (lf 1008905279020367900) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 13691027532) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 855785093397463048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 88520954929301) (lf 864791193073483830) (lf 936845484885590064) (lf 88520954929301)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916739) (lf 1117012562812010586) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 96766418878476) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 936849887629803542) (lf 1409359877)) (node (lf 864779649745617040) (lf 819207) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356162593) (lf 1008905279289163828) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 1103489671851704356) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 918828891648401546) (lf 3457383) (lf 127553684439066) (lf 918828891648401546)) (node (lf 11879620745) (lf 109961363914776) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 12885721152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 16443621486) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004497941) (lf 98965106622492) (lf 11006427172) (lf 29139004497941)) (node (lf 12819226791) (lf 105561572507676) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 9127378952) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 981890280943468608) (lf 111063023042630) (lf 1269787)) (node (lf 105015642841239) (lf 8633941012189639344172) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 1117021358502264932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 1044912086343794700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 8560226081394077073430) (lf 11074183301)) (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695649) (lf 900819989488533558) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 1103509463195516966) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1302663) (lf 3506547) (lf 8191120068630932701216) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 8265123213309972791320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 9150548940839411433544) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 6051207670890045292552) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087049461892) (lf 810742494416699403) (lf 855775193363628070) (lf 954862087049461892)) (node (lf 12953460881) (lf 116556688949276) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 119861129461846) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 6051225687487578062860) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305586188) (lf 13422362631) (lf 15973417070) (lf 1279039888305586188)) (node (lf 136902151184567) (lf 9150548925446248644652) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254360342678) (lf 1103475376321282056) (lf 135254360342678) (lf 135254360342678)) (node (lf 3260687) (lf 828750302298767380) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 7453223280784909303834) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 7379472332187444281368) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 134702926594110) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436088337) (lf 3506559) (lf 107762877497376) (lf 5436088337)) (node (lf 26941055082509) (lf 136349643374616) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 13422805064) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639368545190641708) (lf 7231844327605877866504) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 118209782145171) (lf 900818890580885556) (lf 8560081977201117233194) (lf 118209782145171)) (node (lf 1482805) (lf 15033171996) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 136353804124246) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 8191075021639542636556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671579287) (lf 112158642372619) (lf 130854635290686) (lf 10671579287)) (node (lf 12819341467) (lf 136350985551916) (lf 12819341467) (lf 12819341467)) (node (lf 120410684874907) (lf 16442818572) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 936830091722801172) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 8560226080294565445652) (lf 155653)) (node (lf 14966841503) (lf 14227767303) (lf 114362363281476) (lf 14966841503)) (node (lf 104466222497946) (lf 819754094939258932) (lf 104466222497946) (lf 104466222497946)) (node (lf 999919527894007962) (lf 1103472078591655956) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 10268778629) (lf 3391829) (lf 7674593216869081333786) (lf 10268778629)) (node (lf 1368103) (lf 774702705502683160) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 12214632502) (lf 55530236715075) (lf 55530236715075)) (node (lf 7047258181) (lf 2007224) (lf 7047258181) (lf 7047258181))) (node (node (lf 14026940557) (lf 100064618266635) (lf 10737991712) (lf 14026940557)) (node (lf 103915728511147) (lf 963864884028997660) (lf 103915728511147) (lf 103915728511147)) (node (lf 129206509461699) (lf 954875279644983372) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324271) (lf 8191075019440519381000) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026205551489900678) (lf 981883683873701940) (lf 936842186350706730) (lf 7896026205551489900678)) (node (lf 169328347742228) (lf 819228) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322158224) (lf 123159932829786) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 90169349013516) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335431) (lf 3195179) (lf 8560009908611962896406) (lf 1335431)) (node (lf 53330676293649) (lf 14630469643) (lf 127556905664586) (lf 53330676293649)) (node (lf 11732417495893667069982) (lf 8043744285419708792884) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364451407) (lf 1103503964831989786) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 24740957921293) (lf 3375457) (lf 882790194058133530) (lf 24740957921293)) (node (lf 11879637157) (lf 864774698050256920) (lf 11879637157) (lf 11879637157)) (node (lf 918844288368394372) (lf 117660629778496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 134706147213382) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161191059) (lf 963853892201398296) (lf 8560054952304818077732) (lf 14161191059)) (node (lf 4228243499) (lf 98964502642716) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849541) (lf 9150639015030982262860) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 1044936277747367944) (lf 811059) (lf 811059))) (node (node (lf 101715094462601) (lf 981884783385329718) (lf 122057602613296) (lf 101715094462601)) (node (lf 11437260579116744491030) (lf 98967589650476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569923) (lf 126458870415456) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 104463671476246) (lf 4630618117)) (node (lf 1008911880453030032) (lf 8456536075) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 175926222913568) (lf 12080414772) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926440472734) (lf 1103509463061299236) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385055) (lf 3342697) (lf 7674584212968361459744) (lf 385055)) (node (lf 12416589961) (lf 8043735262827291246616) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 128655746220096) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 5682227753418909384712) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190675) (lf 116557292929052) (lf 127554355527716) (lf 99516071190675)) (node (lf 35737416605713) (lf 981896874993221660) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 1053958868151599188) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 8560226073697495678984) (lf 2007221) (lf 2007221))) (node (node (lf 14698143899) (lf 12885426187) (lf 130854232637510) (lf 14698143899)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 128658296356966) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 130851279847436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73735) (lf 3342661) (lf 6051252716781923729434) (lf 73735)) (node (lf 1351717) (lf 136348502573176) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595480224) (lf 8634031089679745056822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564941984) (lf 16443064362) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1695919) (lf 3449251) (lf 855785095008075808) (lf 1695919)) (node (lf 129204227498147) (lf 8634085116382599184408) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362699776136) (lf 123158724870216) (lf 114362699776136) (lf 114362699776136)) (node (lf 129207851638955) (lf 7453160220494521352200) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47832447000599) (lf 918828891312324652) (lf 909818389160575014) (lf 47832447000599)) (node (lf 3557187603) (lf 1053959967663112220) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 123159664394326) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 693631313126834188) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 109960223506504) (lf 107764890763326) (lf 6375612447)) (node (lf 106115288703129) (lf 1008900881242652716) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275530) (lf 134699301781512) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 8560009907512451268628) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 6272586621870053474326) (lf 155659)) (node (lf 53328528793629) (lf 116557293273172) (lf 13556596806) (lf 53328528793629)) (node (lf 1548469) (lf 864790091213045812) (lf 1548469) (lf 1548469)) (node (lf 15101305045) (lf 1103486372243030036) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490135177) (lf 3539285) (lf 828755800259641370) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 7379508360984463310872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 1035927978309894198) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 1103496270666399806) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11879587985) (lf 1105931) (lf 8560199065293870940192) (lf 11879587985)) (node (lf 97318390243469) (lf 1053936877918584860) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 981896875664425036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584176538449985582) (lf 90169080578056) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13745439023113) (lf 12080021511) (lf 909828291610361904) (lf 13745439023113)) (node (lf 103916265447573) (lf 15435874332) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 1117012562409193562) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 91268860657676) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597579) (lf 3244337) (lf 747680006213517334) (lf 1597579)) (node (lf 106113677910169) (lf 119855223881739) (lf 127558247841886) (lf 106113677910169)) (node (lf 12953575583) (lf 117659824472116) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424395685918) (lf 1103496268653133856) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 999883785980395546) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 864774699795087384) (lf 12416589991) (lf 12416589991)) (node (lf 47833655337027) (lf 8486511185782886891584) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526567) (lf 1103509465611436106) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161240211) (lf 83569594793995) (lf 12349374500) (lf 14161240211)) (node (lf 11879702699) (lf 12214255644) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 8043744303011894837332) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267))) (node (node (lf 101715631349897) (lf 12214919222) (lf 12752191550) (lf 101715631349897)) (node (lf 11437512784544503480342) (lf 819749696892747820) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 186922681647124) (lf 9150639026026098540640) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260675) (lf 1044936278015803404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3309887) (lf 909809593067552790) (lf 9463472261)) (node (lf 3422871587) (lf 15436177510) (lf 3422871587) (lf 3422871587)) (node (lf 106115691323553) (lf 136351522422836) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 1103486373450989606) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1187975) (lf 3309935) (lf 828753601639006240) (lf 1187975)) (node (lf 828759099600830600) (lf 954846692342661144) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 112163608428616) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 5682263782215928414216) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108257235077) (lf 9060515868) (lf 855785095410728998) (lf 117108257235077)) (node (lf 1369129474381430800) (lf 13690830876) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449731143) (lf 1035944470984310868) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 918844284206678088) (lf 1044946176573243466) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 9150503889449974857772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 136355146301546) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 828747003763834900) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 3293511) (lf 7231844337501482516506) (lf 1122439)) (node (lf 55528894275589) (lf 963853888912588824) (lf 55528894275589) (lf 55528894275589)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1103489672657010736) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731789) (lf 3187075) (lf 936849888300892192) (lf 2214731789)) (node (lf 15771984035) (lf 1035911484024848408) (lf 15771984035) (lf 15771984035)) (node (lf 1044949476249731208) (lf 13422592072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 129207784521898) (lf 6125012661583527231496) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84023517546408279848181766) (lf 94567328940076) (lf 1044926379994955814) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 119853479051292) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632368042000) (lf 14362116182) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161192) (lf 8559982881516640485388) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112407) (lf 112159246549068) (lf 999903577189695550) (lf 4228112407)) (node (lf 136901614280857) (lf 11543543852) (lf 136901614280857) (lf 136901614280857)) (node (lf 12765570287405265141786) (lf 1103503963624030216) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 7453250299084138692628) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 7453178242589612261398) (lf 548899)) (node (lf 35736342732825) (lf 117656804687958) (lf 13959299142) (lf 35736342732825)) (node (lf 12685058221) (lf 8043699249423435006004) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 1103509461987557396) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 221195) (lf 3359067) (lf 7453277323980437848090) (lf 221195)) (node (lf 11745419427) (lf 98966247473176) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853827) (lf 900825485301841984) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 134703328313412) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 810731504870522904) (lf 127554087092256) (lf 1543675923)) (node (lf 846773498580123788) (lf 954862082686615580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877742) (lf 91268592222216) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1261021641035644936) (lf 1116991672695062580) (lf 855780690921766960) (lf 1261021641035644936)) (node (lf 9002857885867424759956) (lf 16643981340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586627) (lf 128657491050586) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 8560054939110678544396) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 96767089967126) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 1117015861950873696) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292319) (lf 119858847760436) (lf 12819292319) (lf 12819292319)) (node (lf 123710025162959) (lf 1103473179177041956) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 774698310208405636) (lf 3457381) (lf 8560226083593100328986) (lf 774698310208405636)) (node (lf 15637880999) (lf 8043681219631762702360) (lf 15637880999) (lf 15637880999)) (node (lf 56630687899719) (lf 1008911878103760960) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999206) (lf 1103512764549021776) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 29139004465171) (lf 1116976279532273688) (lf 107763145932836) (lf 29139004465171)) (node (lf 11745452199) (lf 1053947873035026460) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769868) (lf 963886876946251860) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 8560172030501967134728) (lf 2023635) (lf 2023635))) (node (node (lf 828746454143238280) (lf 918839886160166976) (lf 936856486981271620) (lf 828746454143238280)) (node (lf 135802505339063) (lf 7527136367765052981292) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330785989) (lf 1053968763756265572) (lf 121510330785989) (lf 121510330785989)) (node (lf 3449251) (lf 107761535320076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 1044917583901933590) (lf 10000375941)) (node (lf 12013838499) (lf 15704342539) (lf 12013838499) (lf 12013838499)) (node (lf 106115557105825) (lf 105565330604086) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212113) (lf 1103496269055787046) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1302667) (lf 3391859) (lf 8191102054232423186464) (lf 1302667)) (node (lf 1044936280432230536) (lf 8486466127796380549144) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 8043744296414825070664) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 7674512142180183867400) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 954846693886673028) (lf 136348502523932) (lf 999900283486847014) (lf 954846693886673028)) (node (lf 12953460909) (lf 1053958868151468060) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 1117009264277127252) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 5903633720499123699724) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305635348) (lf 109960223293512) (lf 1071971072872398928) (lf 1279039888305635348)) (node (lf 136901614297269) (lf 116559775957036) (lf 136901614297269) (lf 136901614297269)) (node (lf 135254830145746) (lf 1103463281693196296) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162383) (lf 7674539170375017906196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852209157) (lf 3162443) (lf 87971265249306) (lf 40133852209157)) (node (lf 11611185315) (lf 1116976278524887064) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 119858981978166) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1103503966308384816) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473609) (lf 3383707) (lf 1071957877122252832) (lf 3288473609)) (node (lf 26941055131661) (lf 8634112137980363456536) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 128656283091016) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827469) (lf 84671522357256) (lf 827469) (lf 827469))) (node (node (lf 100615985504407) (lf 1116987274648551468) (lf 127554489745446) (lf 100615985504407)) (node (lf 12282388627) (lf 119855223881756) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9150621006130030886998) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956300009) (lf 720652910891106316) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805829783) (lf 13691314252) (lf 114361960628286) (lf 10805829783)) (node (lf 16711622809) (lf 126455380754476) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 1103478675124649996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 1044936278552674324) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 6272613643467817746454) (lf 1204357)) (node (lf 53330676293661) (lf 117656804900950) (lf 15972810822) (lf 53330676293661)) (node (lf 69823350956087) (lf 954862083760619572) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 1103496267982045206) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1269899) (lf 3539291) (lf 909828290133966874) (lf 1269899)) (node (lf 15503581351) (lf 8633895965198249279512) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 65427854647335) (lf 134704133701702) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5570224147) (lf 900803493189845003) (lf 91270471270436) (lf 5570224147)) (node (lf 3288719399) (lf 98962757812252) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1117004865827799116) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 101164197134344) (lf 974947) (lf 974947))) (node (node (lf 84122774184073) (lf 900819990092513334) (lf 11811733552) (lf 84122774184073)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1035951066443448416) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 8560081960708442816524) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 12349259798) (lf 2483101701)) (node (lf 1008894837821472912) (lf 1106020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926223028272) (lf 123157382692916) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973774) (lf 134701180829732) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 918828891447050372) (lf 3539303) (lf 130852219371546) (lf 918828891447050372)) (node (lf 15637815461) (lf 9150485864056349065240) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821735768226848774) (lf 1116998268758032448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1103509466953613406) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 100064618266652) (lf 999889283538534436) (lf 46731190542357)) (node (lf 16040452263) (lf 109957874253852) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 981901275455766612) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 999873890375745544) (lf 1728691) (lf 1728691))) (node (node (lf 10404098780955983101962) (lf 105559827677195) (lf 114361557975110) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 105564659515436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 128651317035108) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 111060070252556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 122055857782806) (lf 13221666949)) (node (lf 15235080355) (lf 16644104312) (lf 15235080355) (lf 15235080355)) (node (lf 141300197630113) (lf 918834386253217846) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890896033) (lf 1103512761730449446) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433735) (lf 3252619) (lf 792721500045443104) (lf 1433735)) (node (lf 10994736874783047434250) (lf 981868288362102808) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912455598217) (lf 963880279876485192) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 954862087250813060) (lf 819749699241558060) (lf 104464745218086) (lf 954862087250813060)) (node (lf 864788446912544912) (lf 981902372551442460) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 13422878792) (lf 1044957171689521246) (lf 1302559)) (node (lf 12416639129) (lf 963864886713696300) (lf 12416639129) (lf 12416639129)) (node (lf 135254830145686) (lf 1103478674856214536) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293455) (lf 7231844334202947633172) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205138888510980100) (lf 3178833) (lf 90170288537626) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 7527046284777389129752) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 123157516910646) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 134703329247300) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219409) (lf 3539327) (lf 8191237162221244547104) (lf 5436219409)) (node (lf 3288703013) (lf 10201579544) (lf 3288703013) (lf 3288703013)) (node (lf 129206509478091) (lf 1117002667207360584) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 720650711867850760) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 918833289090400308) (lf 909828291207708714) (lf 118209782210711)) (node (lf 29140480991253) (lf 1117015860944044060) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 14362329174) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 8560009903114404757516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12819095707) (lf 963886877550231636) (lf 936856480001867844) (lf 12819095707)) (node (lf 12684976283) (lf 11543756844) (lf 12684976283) (lf 12684976283)) (node (lf 999920078253867210) (lf 1103503963892465676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 9932685332) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 122055723565076) (lf 286725)) (node (lf 8191210140627843104918) (lf 14228185172) (lf 8560226106682844512324) (lf 8191210140627843104918)) (node (lf 103366039781530) (lf 100067638165556) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101305051) (lf 1103473178103300116) (lf 15101305051) (lf 15101305051))) (node (node (lf 13490004101) (lf 3424597) (lf 91269800181786) (lf 13490004101)) (node (lf 30239724199971) (lf 94568200896536) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734412161093) (lf 1116992771199893558) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 134705074077790) (lf 7047258149) (lf 7047258149))) (node (node (lf 10805715081) (lf 105562176487435) (lf 999887084515278880) (lf 10805715081)) (node (lf 97318390292621) (lf 1008900880973791260) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 8265105227498765598796) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438291535) (lf 8560009900915381501960) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7896026205551422750854) (lf 98965107015732) (lf 11409080362) (lf 7896026205551422750854)) (node (lf 101716973740197) (lf 136347495727132) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 9150593986731289870426) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 8560027917512914272268) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597575) (lf 3244331) (lf 738672806958759958) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 14630871130) (lf 122059750096976) (lf 87045020344130017658339344)) (node (lf 11732696719070564040734) (lf 8265105214304626065460) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451359) (lf 1103472079396962336) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 42334217805837) (lf 3408225) (lf 909811792090808346) (lf 42334217805837)) (node (lf 12416508069) (lf 8633941001194523066392) (lf 12416508069) (lf 12416508069)) (node (lf 954873085387358340) (lf 119859653066816) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608643239) (lf 1103496271471706186) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403111059) (lf 981868290710913048) (lf 96768029491236) (lf 10403111059)) (node (lf 4228243495) (lf 954863182198259740) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 136353133035596) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 1071957875511640072) (lf 679987) (lf 679987))) (node (node (lf 88520954912905) (lf 100064618643510) (lf 127555160834096) (lf 88520954912905)) (node (lf 11437512784544503578662) (lf 7822239236948668891180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 936849886958714892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 8191210135125922136086) (lf 2483200005)) (node (lf 2617548835) (lf 15435874311) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421881) (lf 98964503035956) (lf 106115691421881) (lf 106115691421881)) (node (lf 1004422578034032798) (lf 1103512761596231716) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 647215) (lf 3178861) (lf 90170691190816) (lf 647215)) (node (lf 15637881009) (lf 954846690597830680) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 5903588682303826657288) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108257235091) (lf 117656804573212) (lf 130852890460196) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 1008918473160097820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 14227898452) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 122054918258696) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1116998269764829248) (lf 936859785516154954) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 8043699245025388494892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470487) (lf 136354877866086) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3162439) (lf 6125039693076896153626) (lf 188423)) (node (lf 55528894275619) (lf 774702701744455704) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933327044768) (lf 116560447045686) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564843680) (lf 1103503965905731626) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 882806692772347936) (lf 7600842271574581133446)) (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857656139978) (lf 82472499068936) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 47832447049751) (lf 954857688062918700) (lf 936839987327451174) (lf 47832447049751)) (node (lf 3691405347) (lf 14362001436) (lf 3691405347) (lf 3691405347)) (node (lf 12396576851988690042896) (lf 9150593984532266614870) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 7453178237092054122508) (lf 16577650871) (lf 16577650871))) (node (node (lf 2080595991) (lf 954875276826345483) (lf 909831583300108350) (lf 2080595991)) (node (lf 136902151184565) (lf 123156845821996) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275482) (lf 1103492968507588616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 90169885884436) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 828747003898052630) (lf 548875)) (node (lf 35736342749209) (lf 116556688949259) (lf 999910174259494982) (lf 35736342749209)) (node (lf 1548461) (lf 105565196386356) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 134700107087892) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7453250302382673575962) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 8043591147639215128600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904130) (lf 128655075131446) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 16443228222) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 136348502523915) (lf 114359947362336) (lf 14027071633)) (node (lf 103915460010125) (lf 11543085084) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226456714) (lf 119860458373196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 8191093033839028895752) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768329) (lf 12080701492) (lf 12349472816) (lf 18143619768329)) (node (lf 101716973625493) (lf 15704342556) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 119855223963738) (lf 5704933443) (lf 5704933443)) (node (lf 2007229) (lf 828755799320117260) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1335443) (lf 3309873) (lf 91269531746326) (lf 1335443)) (node (lf 123705863954585) (lf 123152013983755) (lf 130856782774366) (lf 123705863954585)) (node (lf 106115691372719) (lf 963869284760207412) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195735) (lf 16442982432) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 95117487743109) (lf 3539297) (lf 1044919782925189146) (lf 95117487743109)) (node (lf 11879637129) (lf 7527172385566955733016) (lf 11879637129) (lf 11879637129)) (node (lf 56629748359235) (lf 8634085138372831739968) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941351) (lf 16443375696) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7748434236364146507923) (lf 1035911486239457304) (lf 999900283352629284) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 918839882200645660) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 8265105231896812109908) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 882780298453483528) (lf 2007251) (lf 2007251))) (node (node (lf 6789122479188201341064) (lf 12214951990) (lf 999903583229689918) (lf 6789122479188201341064)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 136354475212896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293443) (lf 1071957875780075532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3326271) (lf 936831191234428950) (lf 10000343173)) (node (lf 6644097059) (lf 1117019160485757030) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744817) (lf 12080627764) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818464) (lf 1103489671985922086) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1302673) (lf 3342703) (lf 747685503771656224) (lf 1302673)) (node (lf 1044936280432230564) (lf 8043744270026546003992) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874309) (lf 9150503904843137646664) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 5903624711100845686792) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136316053) (lf 6711115787) (lf 101166210400294) (lf 117110136316053)) (node (lf 1369129474381414416) (lf 1117004865827602460) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7449862223) (lf 128657088397396) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 666609715362562060) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 954873081225707592) (lf 13960151120) (lf 15944730714125)) (node (lf 106115288719541) (lf 918828890439909420) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 15704506474) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 7231817312605183361044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3342663) (lf 720660607472500762) (lf 1237127)) (node (lf 10773132750418740527108) (lf 83569594826776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 8634040096878999814198) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 134701986136112) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473613) (lf 3219847) (lf 12349341728) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 1053925882802765848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1117002666804543560) (lf 1663051) (lf 1663051)) (node (lf 876645) (lf 6272586614173472079880) (lf 876645) (lf 876645))) (node (node (lf 84023517546408279781031942) (lf 11543085063) (lf 111061815083046) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 1053962166686400540) (lf 12148170899) (lf 12148170899)) (node (lf 114912858317001) (lf 117656200708182) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161192) (lf 8781343810401557757964) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596055) (lf 112156897542155) (lf 1071961172301365310) (lf 6375596055)) (node (lf 12953526425) (lf 1116987273641754668) (lf 12953526425) (lf 12953526425)) (node (lf 122610379350219) (lf 1103509461182251016) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 96766955749396) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 84672461881366) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 1035945571099918422) (lf 1044949469739221062) (lf 53328528777241)) (node (lf 1564735) (lf 918833286741590068) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1103478675795738646) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 352267) (lf 3391835) (lf 96767358402586) (lf 352267)) (node (lf 12282290339) (lf 810731504266543128) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 109964048269376) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365607) (lf 1103496271069052996) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1812111379) (lf 819738704125280280) (lf 130852622024736) (lf 1812111379)) (node (lf 846771849111306380) (lf 963869282075574300) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448843) (lf 1008918475173527628) (lf 5436448843) (lf 5436448843)) (node (lf 1076488969238724782) (lf 7453277314084833198088) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1261025489527685128) (lf 98965107228724) (lf 882802288686039088) (lf 1261025489527685128)) (node (lf 9002839869819446395028) (lf 1032220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 136354072559706) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 792710504929165324) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1089541) (lf 3424565) (lf 855785094336987158) (lf 1089541)) (node (lf 123708011454617) (lf 123154363039840) (lf 123708011454617) (lf 123708011454617)) (node (lf 864796144030826654) (lf 9150566944242804670516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 1103478676735262756) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 918813498284261508) (lf 3359079) (lf 8781587012478017601562) (lf 918813498284261508)) (node (lf 15637733513) (lf 8265042148516679974936) (lf 15637733513) (lf 15637733513)) (node (lf 56630687948871) (lf 1035933474257403968) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108013067185963174) (lf 16443490398) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 46731190509587) (lf 83571944439832) (lf 8191237164420267802660) (lf 46731190509587)) (node (lf 12819226795) (lf 12885426204) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 8265123246295321624660) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 909801896486158344) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278472) (lf 918839882200645643) (lf 13154844740) (lf 828750302635278472)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 15435874404) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457285) (lf 936825693676290060) (lf 3457285) (lf 3457285)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 111060741341206) (lf 11074117765)) (node (lf 15235063971) (lf 15704612970) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 109963377180726) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 16443031590) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1433739) (lf 3424627) (lf 8560036935707285307424) (lf 1433739)) (node (lf 1044936280432214152) (lf 117657945423896) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101532530700077023300) (lf 8265105225299742343240) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813074) (lf 9060728860) (lf 1044936279760633894) (lf 954862087250813074)) (node (lf 11879686289) (lf 14227767324) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 981902373222563926) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 675616914617319436) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635340) (lf 1035937874518523976) (lf 14899675230) (lf 1279039888305635340)) (node (lf 12953526455) (lf 954857687458938924) (lf 12953526455) (lf 12953526455)) (node (lf 122060220809366) (lf 1103464381204840456) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211535) (lf 84672327663636) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3195211) (lf 8560009910810986151962) (lf 40133852274697)) (node (lf 12148056227) (lf 83571339657240) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1103509463866605616) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3408255) (lf 104464342564896) (lf 5435957257)) (node (lf 3288703019) (lf 126454038577176) (lf 3288703019) (lf 3288703019)) (node (lf 99740291179273090748661770) (lf 1053952272424058952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827437) (lf 8781343808202534502408) (lf 827437) (lf 827437))) (node (node (lf 118208171548823) (lf 819754097288069172) (lf 792726997603581994) (lf 118208171548823)) (node (lf 1466531) (lf 123152013983772) (lf 1466531) (lf 1466531)) (node (lf 114912724066449) (lf 1035945570495938646) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956299961) (lf 7674566187574735667212) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12819112095) (lf 13690830859) (lf 122058542137406) (lf 12819112095)) (node (lf 9150449853405433594008) (lf 1035922480751755308) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066907) (lf 134702523580428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 104463537258516) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 828750302432985110) (lf 1335429)) (node (lf 35736342700049) (lf 117656200593419) (lf 1071978764487606342) (lf 35736342700049)) (node (lf 69823350956079) (lf 8634031088580233429044) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 16442900502) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1400971) (lf 3277151) (lf 12349292570) (lf 1400971)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 2007110) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 918817895927611416) (lf 765702101304426532) (lf 10134659219)) (node (lf 4228259887) (lf 1035926877187244060) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 112158642569292) (lf 5436448781) (lf 5436448781)) (node (lf 974931) (lf 936849886690279432) (lf 974931) (lf 974931))) (node (node (lf 101715094462613) (lf 918834388602028086) (lf 111062486171696) (lf 101715094462613)) (node (lf 30239992635415) (lf 8043591158634331406380) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698602707) (lf 15033204832) (lf 14698602707) (lf 14698602707)) (node (lf 17249018049) (lf 855785093665898508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 999900282413105174) (lf 4630585349)) (node (lf 1008911880453079192) (lf 819211) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223028256) (lf 1008905281033994292) (lf 175926223028256) (lf 175926223028256)) (node (lf 8265145767599913156766) (lf 1103496268921569316) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 139271) (lf 3178857) (lf 8781650062872800903194) (lf 139271)) (node (lf 12416491657) (lf 900803496814116888) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 105561572802624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1103512765488545886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 105562176487452) (lf 1044925280483328036) (lf 46732801155093)) (node (lf 16040583343) (lf 13422362652) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 123159530176596) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 1044909887320539144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590831888008332066826) (lf 1035933476472012864) (lf 1507398) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 864785694911365164) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 16643981412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3457347) (lf 127553416003606) (lf 13221798021)) (node (lf 12013887651) (lf 16643981323) (lf 12013887651) (lf 12013887651)) (node (lf 7121298999747529801888) (lf 112162400469046) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345375905) (lf 134702523826218) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695879) (lf 3375481) (lf 7674638256163890004000) (lf 1695879)) (node (lf 11745468587) (lf 119856968712216) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 8265123239698251857992) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076604459) (lf 6493929528659879837704) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 819749693805658123) (lf 8191210143922015158310) (lf 1237015)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 981902374967394390) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 6272586616372495335436) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 13422362635) (lf 1071978769453793374) (lf 2214846491)) (node (lf 16711622839) (lf 981879283478380588) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 134702523547656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 720657308937617428) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205143286557491204) (lf 3244369) (lf 6272640667264605274138) (lf 9740205143286557491204)) (node (lf 12148056197) (lf 7822194189957278826520) (lf 12148056197) (lf 12148056197)) (node (lf 1017928978064244931) (lf 9150593966940080570422) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1053968771877191842) (lf 16443179078) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 9731940489) (lf 83571943604235) (lf 8560172043696106668064) (lf 9731940489)) (node (lf 3288702989) (lf 810742494416699420) (lf 3288702989) (lf 3288702989)) (node (lf 120410282221763) (lf 954875277900152908) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 7453205256490795139080) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6715326495144419672198) (lf 918833285130780683) (lf 12349423658) (lf 6715326495144419672198)) (node (lf 169328347856932) (lf 123153758814236) (lf 169328347856932) (lf 169328347856932)) (node (lf 8265082710607389065360) (lf 1117010363788755030) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445854497302812360888) (lf 6272631652368769122316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966579355) (lf 116557293060180) (lf 13153910852) (lf 14966579355)) (node (lf 12819194011) (lf 1116987274044571692) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867162) (lf 1103509461450686476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 1044916484390305812) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p38766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a403d8009097114460508510a77701c419780e6a76f07a404a93b6a7730e8400853b782320e849af53b5807202b2413d361104d4ec629e806508e24ec29d9c0652763132c25d487d90fa159a9d7c5590e314eb619c87188fbf1f7c06453ab8f2a109a9d4c0c90faa23b43df807ca74f01940c7816aa4b7192c92d53a58faa03229d1c2f106914e86991828ea73f06a40aa484b9096032246ac8f111aa1ca29cac06527294e769b0882c81034c7c040539b831e4e66079939780ca02029cac03d00f14e4e0c780f3063a00429c8c065007e134c03d532b88760d32008c065269a228440f828d0022001c995534d80ca1f1c3f6934c90971f6c465884aa65f005c064932f0f514e3e072858490c72374431538d84a60c52437c85110dd2c2e58580c88faf1f5c064525b819215ac92d87d4a7172c842225389a6c6089a9c3d3610f9d4e1608c8168a65b164430a85e6983f18546d142d9812e0b62186c09b02060c349964b55846e19a2590c8e310ad1ec63d8888095272b245498c1f027a2c82564cac9027604fc5aa4ac99592050453847af91421eba9c1c461035211929c0c58d26291ee63dc888aa6ff161c327537d8e921dba9bdc8f7112f23c444b48e391ca238a3eec7dd01914de644988ad11f522164788884a6ef062c1c05375a60e0dfa9b9c7530c361e6a9b8c46926df040499c48f391ea23cc985536d8ab61c629b5c55501cd4da62ad8642902f03fc40b531d819e035498e536780de08041d9817ea6cb06b422581070475208e47688229037237440d5363901e4d8646e87c2a6bb01a49ae535f80ce032499f816ea68f4c1c3b74825904a4d1c1a45287809e4a1a9aec03b00f14d6e984876ea6b303e49a747cd91de1f329a8c8ef10494cee0349350963f026c08280b496171f5447687ca90db03bc17d8348902f026c02680b48f672c2c58f826b17011ec606487b30fbd1e9e40b881f0f4e1ec43df886d26754d5e3ec80c8a6774cec03e5355903e22844365353905e0d229a8c24b051d4d3e06487d50f4e20a41a4534d80f200140b4534b81520d1c9a4c7cd268f23bc415534581424d0e2a880e6a6834cfc064533da67a03223f4c8dd0fd14cfe3f488dd0fb14cf63ed928502d120be3d8882ea677002425d533981364c723f2c8ed0fc94cde033803d01e6063c99ac079263f032498f87be8ffb232c3fe480d90ce2032993d327102d4cce0f38168a66323b440b47f991de1fe2433c8ed10cd4cbe47787d6a65b015c05a481d823e05fa3f5c7eb11962072995c16900f24ca63f2932791da1efa3f0c8ef0fc149ee050927aa64b1ec440f5323903e03243d887dca6430d1c0648829263f23b43ea531d80aa02d298dd2450ed949263a49248908f1d0c24c86110b751eee3dd8846a6331d0c3c0425d84b6097439f53178e821b343be53158b5a4c4e44587710f731ee447447bd8f7a23ca988c2170c9d4c3e0bc83c8a61b04c40d8530b8e921e6a984c381260f238441ac8f110694c164708770a5fb1d1497e47b591c61ed442b843c8f7b1ef446f8770a6070d0421e5301821e090297fc757096a173297ec36907294bee0728644a5f304c41c052f78ec21d043cf83db0f014bd63938380a5e71d243b852f1a4fa00d2977c64f0b1622a4976c8870b59216645587b910b210fa975c7550f354ba6111843ea5cf214c41fc8f5107d4b963a0836b07da0e52971c88511e2229a970c21d087d4b7e0af81b0906f20dc21f87b510ad4b7647988f510654b6e1b08380a5b3023427552d78e860dac0a78394a5ab182c3c952d382ca0ea2968c79f0e820fc43c048d791ae1ca2967c807110f23944434895912a23d440147f38f721fca966c883259723d444a52c9912a23d446f52c78f6a210c1d452c58b9a220c447c8f5111d4b0e95e873ea583201c95fc8e5106d4af601780310cfd4aee130833905dd4ae63ad92b782ca173a95ac33505dd4ace399872d0f3a1df2958c60b0a0614c2957c64d0b0f238c47288a88afb15f40698586a55b1d5420e83a6a557162c2d552a9803a00c425152a784aa094c20352a58806101c04f8253066e0bba951c7890f22183411f823d03ee1182950c38b253f048c0a9529d8e8a0f8c2088392a537047c0a952999a364a5e69386bf1a414a567a184c91e751e163ce8784a527001c000831d051e4a461a4881711da20a2947c40f080d4a3606780d30c854a2e2098792a513034c071823ca50f01b408381a7011d4a1646587eaa50710341b58392a50307e4321527f81b2037c01a527d84aa095c39f527b8aae144293cc75f0c7949de08381f5034208ea93ac55b01cd49ce3078534a4e31e7c3c2526f8eba1e0a936c03108ee11e40ad838b0e7d49ae08f8154a4d3183c29c4245819a036c120423f848a033c11f52678e821e12932c65924c7154c2c2526181c2090292fc45524bb04341ae525b91da21f292cc14504f200d292bc3330e3517762ee87350bad495632f865d0f25494632b86550f251906050847524a118f632080e30c79494e036810b09ba023a928c5210aa2142a459c8f11165493e397860f0f25493639e873503f607f41e3524b8ae615ec07352498ede491e3cc924591be490e47a88f2a4831d343b8523f825a072291ec74f0ee148ee2cd859d006948e6390837ea46f096419a82a2a46b1854919c5910bc9) (ReplayFast.packedGroup 6 0x7a40f89018a7e7043c9f9547583d607a48234f9981ee03ac07a8f98a8e711c42669471897651be9e2807ca79b07e408793cca8db00fc07a84d300f951ae33a86e6a8d31f744268424a8cf4f1403d5465a33a518e2639198a8c3181c30781c9003a02daa2fc04d016d18e631c859f0bf917de2fb923ea8bb19d438c545b8d221c2a333c6670f12198aa2cd2710f0a0902a2bc19f02fd4e2621d81e3271151561ee8186a8a707b41d0816885bb0c8c125935d05ba1efa9d3c0f50646092c9d354518b3e181c31785fca89f03942c0544da4aa08faa25c03d00f94f9e33e93e6a89319fc39f544781c208eaa22c33106b9115622e84550f25510e2cb85baa883091c9ca9327051950fe1b48392a87b040c99c543b80de080407354398cb2090aa1bc19f02a54f060fa93c0a86b080c0bf53c188ae4f02a19c33306b950c6075803900f150be3088792a85b10dc1b88406a85710b40735429866208149e75275840a49d2a13c15502ba048c1c954258e361c64a11c6750dd950862cb8846a83f11b425c541d823e061a9f6c20100de4fb2a0dd385094d506601c81cd27111ede2ad93f688e711cc3db5275867e49d2a0bc7e30f9d505633a86b6a6c74d8c1145353a6a61f4aa09c6110b7950461bf883510aa10f2149c7eb0525503e0b58017a50a005aa06c1050a5a02daa05c2090361502601984a4a80f0c743499291051d21f643a887ca80b00bc141529f86d64a7aa01c205266d5006376867d05054ffe0d4823a85bb208c16e53a785ea00e49d353fda4fa0a0a800d001031a415a9fdc7450e820fda9fcc7ad10654fde19f871aa7eb11b425d53f38cb209029f8c20127df047c0bf53d9824a211a187c05702020c3c05a53b7805e04a41ca8282a76b4d8403c53b3820a14ac05c53a785b6209c03c53a5821e08f29d0c82700f94e4e42d843ea70b11e423b873ea6ab01e49949332a697150c2b35337867e10da995c1f7047549b641f8832a4b322ac32648ef81de010c17d88ee905303bc18e824705f60a349988829068e10e493b4b0b87ae090a1e5d2550b090f0e1e18737079523d61788513017123c69aa84ba909707c442548ef81264d2a476c0931615239603493a091bb017493647a780d61e9a46dc1e1266d23660a5925891af0c7c99548d3864e4eda468c1e127b1233e0f093a6919b07849c948cb8a7e4eca463c093276901f6032807c80f3019403c407f80ca01fa03dc06500f506f604a81bc851b01a414640ad812602b216dc09705b506fe04a81be838302540e044bb80d612ea054c093015113de04c84f6897301ac25c44bf80d612fa25ec06b09790a4e0348292852301a4148416f80ce05ba0b5c06702d505b6033816c82d3019c0b444f5813213d2055c09301550b7604b82dc918b1d049c248c191ca235a45cc8e511712246472889090872394421480591e220123d5c8dd0f5522b646e88c0902b237440a47e391ba1f8a43ac8ed27491e9647687a490bb23b443a485b90ba216a41ec85d1079202e42e880a8feb21743fa48ab915a22aa44dc8ad1135224e4568892911722b44454809915a2022239c8d108e5012e468804a9177234445d487391a221ca45ac8d111691eb647a87ac916f23d445b485190a2233a461c8511189228e42888a291032144440486590a22192450c8a11199227e45088c290c3232c44f4811919620423d4c8ef0f51217e4778860902723bc409472991b61ca23dbc8d90e511eb646987288df7231c37d447390be11ca025c7b70095005e3d680168f571eac00b47a98f52005a3d2c7a5002d4e26079806527114cce08c806726654fa60ef93e8a6cb07dc9b253178eba4c5a98cc75f26314b9620692e4a5af103496b52bb813e4aea95ac09f25691e163a08784a4df1d0493752a180b64a82938c74124e1499608792648a17028428540bd813602f205cc09b01710e5e3a2839687331d141cc450d81421432151c07105450bbe04f82ee8efb1d043be45bd8e8616f20bfc06f02fd06160378184830f01bc0c3408f80da023a05bc09b016d02d604d80b48177026c05d418380de060a0c0c06f0301170e3a185c28b7f1d0c2df45bb8e8616ea2e0c7430b810e563a2839487371d141cd43938e8a0e4a3bfc7410efd1e0e3a087828f031d043c0523f813a48fa0e4c09d03914a0e3a29282a46f01c491b53ed867e4daa9f5c06f03ea068c0bf5389a71201e240ec1f500de066c40e53e9812a045c0e581bca7cf19ec01a53e58a5616029f1c7a30f251f0e3e188dd105a0d329aec0f526b94f8603781f5034205fa9c2c75f0ef90d2e18f80f906954d7e0f4806907424e121a5c43b0695212e425935f02de18943f6884d084d212e31186211096109a9efc7e910914f7632186450b3e180a9edc10f0b012136450884c88cf1e243c8846088bf119c3c5845e90f707b4008481f90a221ea3fbc8ed0fed1ebe00b87af103d4f6608a818b02d14f5e01884a8a7ab048401a53d3806612a2929c171025d1f6e0299252851f01a414740c98fb603229e8c6ff19254f3e08893cd8aa6039a585cb0b01594f2e1a980e6a79310ec11353c7855a0f1a9e2c8670f7d4f0e0d183cca783068c11d53bf847619929dec3dd078921de4778876a67f027c19680e68a1f02842874869821a08f23ecc0c9267e05aa3eac0c90faa1f6447688dd0f7e)) (q (ReplayFast.packedGroup 6 0x431ab09c07100de01b478a902f031e434ab08c06f2a9d5836b0683f100e245cc037905d2c1e583406e80db019a58441219113031e0f7c48b83a1086e47dab08c3f52c19583e0368f46ac1b58248eb560b8da61e0ab04c0df01b601bc32286430ebe581e2cf85daac0b01b479056039f8e580c768806f00da3b860c58ee0ac0701bc7e3806d1df15806011801902a93f1eb00818f03223f1ab00cfdb031a407aaffc0df019a4b542bf55fd81b6033411e54f1a9e22292a2ec0df01ba01c43ae86b728ba1ae292cc79b24b223eaafdc07100de1d841b883c8abf3107497595f7887a57d642d88fcabe720d41c055f186820b42810c695204156de2068792ab6b56d4adb55ef80de01b481c8f1d031e43a2af6c07100de0da41e455eb81be03342c255e9827e53baaf3c31d11c91e9e3d3828eabcb1ce439e8262abc70dc4af0c40f0805577e12395dd86520a3aaedc4bb018e0a3aaecc04d01fe023aaebc021004e00b4019923b0b7d575623a850a90f313dc38588a110f14eae0f8832b2755574e03381ef0fb9574608080b4ab9f11f439f55cd819a032c23a805d0069572e0cd8180ab93017427584a4ab8f182c27d8638ab8b088cae1d4910ee557064438856ab7f1984a8e924aab7b348437c8bf4ab77043c33254f5881653d2548ca91158f2b1c537813f16a52b1e09d8141158d2a465488b1d027a3072adcc06f00da08dc0d855b79222248c0a08914ab6b56d449d813f128956d609e813b1301225644a81d6ab67102c3c955b18e961db2ad7c5972b5b1d9c39f528b8f424a2aabcc76107be1e0238fc71f0e4255e2a85c1f72a1556ae1f8959aab53140c29b55a78ece1752ad2c36f02920e62ad1c6170bc9568604681b4a7af00749eb559f883a10faa11c0a1013e508aacec75d2b371e7c3bf559984f60e6aacbc88f0b9d5656050809f0e661bb2ac9c13d29dd50660ef9418aacf036406580a10136559aac8c8df2481563e11b8468ab1b15d433447298e52222c2d5558b91161ca24f8c6f913e13f3637e87989e9b1b44274496d9fb63f340e68f4c92cb25b44b25589870220f44758770ab0f5274327496d8dea25b2ac2c8b51071560e1b0813b070156061f783e302a555fe3b185daaafb1834a5949f18dee27c2abdc58d0b5955c6050809d0c1255c2969c75b25a555e62d69577870255d641e888caae7026c04f8314aae31664301556f8136027c18b46a58d4a1cfaab6c3f52ab951ce2a29472aad71e443c4819f103a118a52bca410dde295a963d2c711f155a615d8468a9631d14a5855678b0a14d2ab2c6170bcd558e01c807b270e231aab0c6fd0dd5557e3dc85acaabb1d7c3c04f6983a2072c7b454e78826539aaadc79108d155663af879f0f01555e0e78f78aaab3fcc84f81cf1f514e469c89553a65205a2aa8c1792a9f165c2ed554d906a0c041c242618f0e097e12f82610e7d552e39f8261080d552691a8615112e229c32755478c8a033c2c155458222160aaa1c069048e1e9208cc1190fb1550604c854710e954fe19381f126ad54f607780f91d8d54ee123826eaa73052c1cd553782060c1c05c55358ea21e62a99c10d03ee039aa98c10d03f2039aa97d1b709a2473aa96c03129fa48ec0aa552b80a2023aa94c6c519e5549e5fe95258dee3702a91c6c30d7e33b2a90cdbf0dee2fea479c8f311bd547e91891750d36486aa8ec06f0bb9546e91b82d0aa33542c073809d080d519ea48923ca6f7519c25c43ada6f6179a1d2c3a50e420eb2a8bc2f305b154562f184f4aa27016c0ac55118f3a1e4aa87c1f72a0d06f60f3811903794d4e0219352aa1b4ed43e740a9a70e02a2a85c09f066e039aa84c0f500f1541e1988436aa0b215421f47d980ce1f62413c82705b1540e12582d8aa03017c01a54ff84920be416c54fd8cee1d9439f435986b2104c058831485b70c6c12482f305b553ee2a6869109754d4e28c82fb26a602b2a7cc1fb024e061a9a0c1e1268205b2a7bd2bf10ad53d62148371080153ce2ad9256a9e3490c3cb54cf846e1834a6754ef8b1616b2a74c58b29d153b630d937329d7193c45588faa9d34dcc2d6888711f1539e1aa8468a9cb0fc493854e384f60e4aa70c79f0f25537e30685baa9bb1d249c0415d8b3e17fa0abc15d003a055aa6dc599108d536619b8436a9af16642dd54d58ab61c6aa69c1050b0553463cf83f30f01533e334866508d250a423144ab821e090a250c4a1004212aaa66c1050171532e30b864ea99318242cc85bca98f140ca2854c586d6101aa61c5990b8153061f2839aa97f1d9c2ef54bd8ece0f1aa5dc5970b7d52e630d864ea96f1e8433054b586c210741d454b38b2e16f2a58c4110f2552be2088394a95b1d9c0bc83c6a9570b9c94754a9882e100aa53c60b0a0617f2a52c8a70c99528e3b381790bb1528630b85e889db0234276549f8b1a4bb69768898a93b229c454888511c616b438f8770a937088c329549987021c843b854978b3217f2a4ac40f0f25524e3a6877129232c8421f548f82820762a46c2e70dd1522e1738400a913094c177548786aa1182a42d47d100d520e04a8093290308740eb547fa65a2264a3ec8e30ee151ee2c685eaa8f3026c08080e6a8ef1e4429854758c16180a851c059016d4066287851108ea49a2808d01103ce51d2808d019202207bc851501983da) (q (ReplayFast.packedGroup 6 0x204c1ae824705e20c1413891870d820c8c99d487192ba01bc828965524321964882818f01e646fc3eb887123fe00fc03c806f20a2196488281e1031e03cc038916901ba036c3e28811045610e4163919d119a10ec1ce962890e31af403790512caa257490c8659220a063c079807122d246fc2ae84810582135c89d8871007a091c9ca88350f82204c163919d119a4b6c17e826eaaa31d9caa8490d921a59d48df96770cae4862b3bd64b058e4672b3ac4cb099a587c32b92292c92473ab0fd1d7245a0b1c8d2490d8982037c066807100de018c07a890d0996131c266961f2ce6475c904922720ba48b4160865f0b02450c88985130a5600f40f096631f8159ce3d080dd01b601bc32d8657221e4164466839d074210dc8fa561fa2e6195c8b8490da37e593448692192276195c160964aa3db07b49dc490da64647b4b0f831d121a236a991c06f20a147b63d093232c3e47b44e1561fa432196c88251ed8f42037406d806f087647b421b839d119a41428f6d1e90cae47b2991c79d0f421354b0f85430cb6298c4e18a5d220a10ec924495dacaa3f5c036895d1e76581403692952c1e13046f58f431e92130c29f8f332cd60b04786966f00e201b478a82471e9201bc77380dd01b6018c3d0865b058e3c0c78c81e101f60c749918f2b086e0e74146881b121a4d5a991c31d03c2018c1d0843b051a241c991567191e64df2b37c6690f2659b60d4802300320e340a9566b804e00642dc96398c1e128a4aec06d1e42130406f80cd12ba1602af8c4c12c712576b2a8fd72c1e1964038806f00da018c289895d2be2598479d8ee71e2a3c0c7868f3303c201242628f49058e3c6407c92512cc63b2cb34c40f2ccd598e18e824705f6598ab33c0cd003202d2b31c8ed015a12cc3e7881b051d59860368deaabe301b46f59251071e006401295f092bb59547eb960f09820064012965d24a20e344ae95f1881e0a0a4aed6552c1e1304b2e966124a2257406e80cd081e0d74b31495d92ba01c403695f0acc3195c32a95b292bb3f5c16086bd0982597429596552c1e01b40118019058e49441c6840f02a6598c4ac966105f63c324acc95907ea0f744ba895d2ccb1d3c9a392daacc701b478c566180da3b2ab2fc0230032056ab2ec02700321d0c253565b804e006429485b90945596601180190e8a1d0c0ac5657a1da132c87456558fae28c2b29c0db019a06a411e565191c2593e41a92daac9b01c48b4564ba42a135490d4fd79ffa58dc2608fd72bd6590e26590029faf1304b1b84c709963f5c80380df01b63fe476394c90c8d58e606f80cd0b0154360e6950c9faf401cabe862f200601b40378027003219647fc8fc91fc606c4251818f0a563b3c7a88fd7039a2442127c24f049a1eb2b1bc06d1dad502e036806f28153cc63dc876c8faf192410896370fad1f762628f308faf130406f80cd00da16147a1469d8e721ccc2ed416192aa08744e3411b863a018c3eb87dd2bce1ea4992869d0d32046c08e828d0f5a058446f876d126958deb2186bd042258dcb1c5649858e468a915c28f073a48aab1cd6432c720844260960901be0334038858522e20b048a0803d048e0b1c8d180f5063a591c49a807928820fbc1ee87bf24564cc4147564780de416406d80cd0312063c11e910eac87084426080df019a590c2c29214ac8b0fa40ad5643899a084426080df019a161491446b9906a0e1235ac6b90e661ad2b20c611296558fe01c9334ac73084426080df019a58e2b1ed1bf099a4762b1dd03d031e43bab1cc585239d58de9578772ac6b1304af54ec7804e0064253421184223b1c8df550d80725434055541783a2505ab19d63320de073c7ba563383a2072c7b24ec79d8e037c06d86452c3d3b7e39387210b993b1e76f8ec7031257f4b0e5631831e3f22763cedf09a20844260802700323b1c4999631094e47fab18c0df00de01b4b0f81b129924a02b17c7490f2d58b628186e69d8f3b7c26882110abe15942608933004e00640d491ff220a129c038916900de41442e280dd01b658443b38ec707de58a621b91ea9dbf084476ec06d1e750846265806d1e4258a4b048a5d09921dcc475885b0996157c2b28211121a01c4037806d00c63b9c78a8a3d07de0fa416382c107ba270c4c78f191e1a26b4135831d07424d3c0f0843e842358a4b048a5d09921dcc47487f3121a132c2af85650982036c066807100da24cc1088f150daa0b1c160868f1e323c3418e824711ca07b40f08f2b1e063b6e2258242842301c4037806d1dba065c10886d5058e0b043478edf1db658ae12395e6ac531324265806d1e914d0623884f48233079c08c4ecf81b6008c0e44ecd81ba036c22384369d8f018c1d08327120a4d02762c83506fd3b0e7628ecf1d8607347664ec59d8a3b1c0e78eea9d8b07440e58ec4ac4f062c327560381b603340c482432c05505e0559417028551c636989dc802b00540039470ac4b182ca58560380de01b4b01416182c6058499756238f7e219c25c559b8ec20f6cacd562182ca4172b0fc06d1e8e132c90c561d80de132c828818f2209586e36984eaa8230d84a085619a7f20dfab06c06d1e961a6c79d539da73a0d22915c0db00de416490a83a10d3647d499b922aac135824b06560781be036c03786452c0e190ab0bc417079958568148f0d031e) (ReplayFast.packedGroup 6 0x440c880f30076461c9da880ea30f192476e8011032203cc11480111dba461c0e88fb8a30f06440668019016e14ac8ff80cd003202dc295860f026201bc03681b10b86248c245892a8423192c108514b819a006418580b48497025c12587a89ffb547450d47e382861f8c3fd4ff9804e006430696388083010407694169db701c43b186b68fbb13243ee47d7874223323d8c18f0cc74d8c03c452d85f602b222cc62b11461fba1f6c7b10ad1058e123828c8237223441e83848023058c08d8011098201b47f98f21237e596c187c4c7236d058e00884c1004e008c00c81630c1e1834251830f02b60fa40aa41638236004426080df019a15fc2948163061f01b476b8ffd098e3fe20b1c0110982046c06f80cd0afe1e243c687912bfe3b3c29686110a52144c2ae81630c265474037806d00460064b29960102b606241f683e5061e11642e58ee7098e412a22cca1313fa251c50d89b9293a114610e8652861f01b479d91051f7242ac079950c823700440b18613004600644ae84590236594c1878edd242a4414268961d0c9647fc49485b92c890c3e309811b2ca60c14309951d00e201bc3eb84cb22e24164887818f2676592208dc0230032199c306939e8023058c309951d00e201bc03684510022257422c811b1dba152c1828f191e863b9c78a80fd063a172c48482c12ba63c349928247051a0e741d08f2b061e53fc330430f81b603343eb81a91db5046e4ae811b2c965934309806f242a46748288541063a0b0489d830f2ca64414325890b11b50c3e06d80cd0cc2198c3d093fe82372574309951d00e201bc2a5822b099a132c8b8905923460b040f785cb01ea4cec8a08909031201d412396472bce1984257877b0235004622881630c26130406f80cd00de018c92f830f2c6a004426384cd088e57c48c38fc9206a412c82f914b01ea0b0492a90290b02408c01e85130a560794b318f58a30f058c00885cb0c26461aaf8c6132a3a01c40378fd7205d0046038916900de4144228919d02c6497c18796350c2600440c78ffd1d3e44148a5925480230c7492f80f502c607bc18796350c2600449dc839d1ffa3a7c8f5914b0f2653fe06e80db0f4210da99dc54b00c607bc2e589091d9b03d418e88750fb21efc0028078861f130406f80cd0b0a497c22881630c265474260807100de01b4031802700323fcc8df903d22a6463c2a584c71d9a07bc2e5831d01ea46dc3c589090cca21d416687cb061e4cec2528fa905e2144c463525f82c6184c037806d1e763b9c2e59187aa3a28628a5c78b2cda19928a2c7a10f26114c332445180da114476b84511ffa133480482c71fe51166b1b96431ff911460b18459228a11444ae51458f16184c26080df01ba03342c28665223b103c92f445982c601b422c8f2112ba130406f80cd0b0a46fc766c95d0c265474260806f00da131c223903d0b9649540db963b12492576b0291bf1207132c8e7445988b21142182c22b060911660b1890308b2130406f80dd019a01bc16385850b020ae41ae865f0a260bc4766911d121a1334295911520be45144ae8fc2a23b058c309951d00de01b47738fd78b962862766c0cd0982037c2c0806d1e76144c03789590a5644ec88290511f722576079818f007a4e549c380ac92b347fc269921a9207184c26080df019a1e4cb2c965d0352598433285851205243626384cd2415240e43884cb098e4812438ce9d09a23a523ebc6132a3a01bc0368f031e863b9c32585cb142511461a082c7060a08acb3b430580da4a547a4422b89961334914416389823f5cb2a895d060a132c26384cd0456058c2289229058e473a228c4c10996131c1158447121a0374066806f00da008c00c8793120611440db87d706ba10440a947d78046006420a815288a303740668451081e0d7232ad1b7058e482a115d66b24121954902416392ba0c142658fd72caa24344388163239e59b433441639fae59544ae830510e2131c038806f1206058c87d91b72096458ca3180f3031e0784466831d27720e7476691e482c73f5cb2a895d060a21c448184cd00e201bc0b1963d222a45d482f91a701e6063c0f088cd063a4ee41ce8ecd23f1058e7eb965512ba0c1443884cd00de008c00c8163207a40d41c682c12052103cb338f5905f625640a941639fae59544ae89030fae058c8c790e1058203cc0c781e1224e4e543df87c510462044114840f00e2452cb338f9b039a425c1fe9179064653fa0b1cfd72caa257448187d700e203d40b1915321a6584c16081e1223a00f403c87c5102208a4115843b22ba103c1fd9667210e07347c649038cb259b48eb416392ba0c14af885130a42240c29582f1230e058c04c8fbc920725741829667243a240a99dc019004a0e44141521d8dee28f2481c4c101be03344818581230f0c74289852102c63ea47bc8fbd0582151446d8f8482c70c7407a806f00c600e405687cf26c2206c03c963b031e0b0486382472cc6058c14648718982131c223890d0f25111eb2e8e98860b3f5cb2a895d121a0c1426091bf242a3a7c26891ff2cd659ba182d65512ba486448680db00e201bc32a8659237e41448b491051d3e03cc0c781e110e2486c3c98305233a0c7446693b9073a47ac22393370d6a48743498a48860b114415c913b007a01c48b480dd019a01e43df87c12662)))) (q (q (ReplayFast.packedGroup 6 0x9c00c86210b96489c31f94c9094d18860088211031a06f426684cb026201bc0368a13124a1dcc0d888e9041222ac32943cba992190a191c3f5143508461e5806d002204c40378211036224ca108c3cb049606f4008806d0c420c147a184c30a7e3ccc41387b110e208440f683231e55084608a806d00c64cf404980991d963d0429382108647130403681bd0c423d0c2618f3311b63fe40f38ef507f60c8a3d8c06d037a18847a1824b002204541e5853f0f6201c478a80dd01b60e741d084371e55236e12581bd0c4201b47a18011022a0f2c29f88da904f01c40368f15063a209a438c06d10e1236e06d80cd0f620902438c0fd104f0b1c78c47b180e201b478a806308ae112c78c8f2b063a03f41d081ed267a23fc1ec89048c430f2c0de80110982037c0668585022a036c066806d0046006432486592a3a3d1c0f7854b0b960b743f788a3128e18ac2f081c91dea073c2f18ecb1e82148c05b43cb80da092c0de801101b603340c4818b1e060f2c79984c31e8608ec09895fd0cba170c31043cb80da00440c58f030312036c06683cb0479196e39a873d07990f2e2608011049601b40c58f031bd63fe41e5845b08a61e4a1e5c06d002206240c58f03068f036c066823a864706f40368deb0f26196ca8e8fd71e8d092e008806d04960c8c0c68f20864701bc81e430f8742268a125c06d04963c82143c0df019a4f92125c24b01d606f426384c101be03344ae85811f5214ac8db424b802200ec03c895d04960a1c037903d00da06f40088131098201bc0da95eb0cb254748eb85cb12490a1e3df87e50f82004401d81bd02621304038806f00da018c0d788ff061e43bc81e9153094623440f08115239215142388286861f01b4008813100de06bc47f87bf0fca1f040de84cb007601c403190ed2076454446881e1022a05ac25684b1050f0a1c3d442dd83de172c0b54287850e21d2125c30f037b46fc0de8edd049646742608323037a004476e80f5264606341e582dd2c9a0c749ae87bf0f8e4cc441782c12276091c147868f068d13ce17e8270868f036c0668019016a0bc41a3843904760fd436a42dd819a006416e80b687974c8c09884c10796592c251818d01ea036c038806322d213cc906831d26ba112c3df93f30f624862251c0270032148432094c909450f2e991818d01ea00ec260964d26ba1efc3e087e50f9a0b047dc802700320f2c28984a4879702ac05681cf0a5a0bd41e5907907fe447a3d8c1ef2a810f2e037902722660454a294323837a3b7400883230795198e24591fe8c4308dc1f195b489e703d4038806f20a245a48f5831d23d90c8e12584c100e201bc031946501ea3a7c8289169031a04549ae831d0f7e1f943fb945323d657ac92a865907f6486485581eb012a21d40b586210381092e19182c7049511ce23984d109a6485a239d1fd09aa480a1e5d1ff09a24852191c2c709820374b25911d01be03341e542ddac9614ac4ac424b89825974751822989a63a52108c0cd003202da0ded10500de386c0de821103c24142108d2151dba00440c880f30076198c3248210837b386c76e8011032203cc066807100de00640e881cb037a459c8278fb72152078405a82f104520c341839139230a4e541238323104d08a6037904f00e2459c8cd892926ba4ee43df91e910460ffca819184837b00440e88edd032203cc066807100de018c00c84d109aa1ec40de9039205a3d5c8249055016e02d429382f1058e41348198929013214f49ae87bf0f8e21d4417820b068d06f60088edd09a213543d881d1037a033403880190452453c7c5916122da02dc05a82c70a4e45248b280990a7a092c8a583ff2236456c18f88da84970b1c16083108453078400881151dba134426a87b103a20644079803b00c608a47d18fbb058e3e5c494935d119a4ee43df87c107460e7c7d887e507fe233c7c8809705ba092c43a859309e619cc23947c58c1614d2114c0db004607240de8e1b1dba00440668019016e02d43e2830d060e257426a84d11216252c29382c710e244fc8c480990451252e26a84d1058e480a485c5410a7a21c429385f9240121c616392108f8b252c49480cd003202dc06d80230392182c0f084d1032203cc29385f910e2465c9008793119a192c2a093b9073a1f148f194ff1215252e49481e1032203cc4a587c50a7a48324a5c0970132460c1ff93b923cd24a618e8327064646541ff91768f8b07840c880f30076018c99a47b18396064407980cd00e201bc03180192c66420c84d9013214a42bc05b81e10a4e429c16380990a7a424c1fed35d063a4c7a0dece1b0f161e4433481bc84530c8c46d41bd9c363b74008819101e600ec49483fd0452028c0e8894b0f62084485480790f7e1fdc0de42299dba00440c880f3007601e43e288112cd2386c49483fd1dba00440c880f3129658cc7db81e1042208a21fecedd0022064407980712cd2252c0f083fd1f6e3e2c26a8fbb058e3e5c1fd831d27723ec2494ce1b1dba00440c8813100de01b48de81af042224a21fec01103a259a44a581e11dba0644079803b00e21ec4108916707fa0fec8c291e906464ee23d8c1e101e61ec24a5c01100de413c7ab821103a2252a70dc06f230e07840ef81e32026410c1fd918703c201bc0f290531c364944b1a51878982037c06685851dba) (ReplayFast.packedGroup 6 0x130c3265363806a0de4482c5a30e7d236e48288daa59b1634a3d92cd0b55358e3118d62a6bb168c0bd94bea647185cb3852118b16484298fd52f1e414c6e3778caaa62b4b2c45252bb827a4e02900c58b2401386e70d81b6a56b1d04a7048f391e61dc294ac4b50d3d497e24592aaa4570d5418c521182824802901c6ef1b7d48063a69314a3fb594491e51ed86c20504984923ca3d307cc0734d9d8d8636728f3c6950e29478e1ec83c2a33700444bd5197842e2a9208dc1410235250600889408237046c2d95195843a07528c4c6d10d69461e04681b0a30b456c5c75183a2da33128c0c6ef1ad945de090815aa2db1bbc65d516783e609028b2c54f11d945861ab8318a2b71bbc5c251518dde367a8a5c6ef1a8d452697a85ac900f238c4034a5394a61bbc51e51459c5e192c75b513f988a44e63778c4a90f3152443c5133823e4eda88fc59f2945447607e834ca23701a4a9f50af8aa6551a4acc54d28b524262ae89088a5b010c29647dd899a1f72486c90d12b142a630595a8a14f1d0cad750a5807a54ea84dc6bf2a51420e198953291af03e446b45f983fe17e2108c10304210f2eabe83caa0f307d4ae5507581ea54f282ac41d25d5413e08280b6a09b07e49f9504b821a4f02468c06711a1231e07588c69f630dac7d850498f3a5572821c3f32ab117de0ff85f6a0770154a0650338dc24aea816c0570505409e34d87a69ff3156c19c80e68f731ee49204fd786e20f127ddc6d329c93edead3881c9f63103420047d58faa000c007937a9f2f047c00e8031094e59042524f918e761ada7c5c0f50f4d3d5e39e83c89dbb064401d93889d9f0dac20684029c370614a0e81b89b97041405d4cef85e60d2a675c55906721b8c38b47a7802a1e9a51ac55b142708143214a0380b6056a4aec8850b591b7e8e691e10dbe46024a5c94b1b721bd4691494b8de21bbc68d46518ca2555c83a49298c1a16f2485c7570e9a1d4c6e54909899611ca482c22b2529236e7a4822b8456592a451c14129d121c6677952319d502a601c80a88fd71fac0b6484b848e0c9c146482781fe517a3fcc04f023e06740aa47bd8b3217fa3d8c73f270a1e9633c80348e2b1d2498d87968e27096495a40a981d602a403c45f98aae17e432146558cf61404373462d80765422251c11f075e515a1fdc25105450c1638980e50e290a1e173831084971be42b34211860e06f602c80b482731a6caee401180de13040de8211060a132c82c95eb00de08440de801104960c1426084cb20b2131c82584cd20be0b1c81a82871eb2387c01d813920ba1964928902303a206449c487b107f6411209cc4c100de0c14263904b00da132c82c82871eb204c409c81b1204607440c8891082731304182806f098e412c7fc8e1f0c26451406d80cd047601bc0388305205e133482f84c720960b0481482470c26547426084cb20b20b1c81a831d050e3d6407581310946415c2388545013200ec031818926ba1efc43a813903d653247679016860b01bc0368ee685231f3c40a82708273018c998828f0d1e12d418289090f4a0fa409c82908c4318442e044478b1a16aa20fc7bd0f2d0ff63da87728647178431f430593fa12d45014291930612d44c542118022092c0de813100e20844265818d0c420a441829171064656e416391a301ea4d7418e87bf26620b048a09441048e48aa191c4c10c4206f410884cb098e0a449028ff900e245c41828011031a092c20f9227064619a4b24807122e2063408a80f526ba0c743df87e526620b04a29914123ea5104123844b24550c8e0de84cb2ce659d2148c621002208440c681bd098e00ec08a813100e201bc0368063064606c447f841f0c5a0a44492957d0c5e248c49b89270b1a16ac44192cb0bca179c2a2847103ce05ac3f387ef0ff21ea443784bf0ea2093c9f490d285230044108818d037a01b4098806f064606c447f84cd098e01c403184b10522458c32a90fb28c603cc0f083fc852306f425884b50c42004408a8211031a01b4098806f064606c420f862d11fe13042638447099a092c0388063050e49444138f79222a434c07582c721c24d7418e87bf266221d40b38290904f01b4098806f036206343d88ecf29921034ada47b180da04c403781b1122219460e881cb1ed518b626081bd098e0044098920909460a1c328441f8c26172ca8e89248647188426081bd042200440c6811502621964a8e841f09460a1c19189250b96194220fc6210cb254740088211031a06f426684c700e2458c90486552676518a191c01102621884adc86592a3a082432484c1037a08440c684cd022a092c03184a3050e19440f7854b0b960b74191890913721fbc45187730c5618b4475885b087e111420e841f01ea212a328c1bd099a004401d824b00e248b48b98fc12446587c049847126ba1efcaa182c122850c8e2e583228c430044108818d037a092c31086510c26172ca8e8323124919460de86210f620844008818d09960454125813100e201bc0369609126a06c41048651115e216cb1a830522e20fbc4e382c723464d743df87e528a610fa3d8ca350f625822310c4c101be03342c286208f63184c2e5951d142518860088211037a132c2638131098248143108ec7079701bc2ee80df01b60f2a310c1bd0422132c2639205002204c426080df01b6)) (q (ReplayFast.packedGroup 6 0x324430862aac330d84b0c4d178ea6164431183ad0f35341e68386231a2d5d3e3118d06ae9b0d8409f8380a9d753ac3cd574b80b65012ba4c3f12b390fce36783f2ae8f0fd43c156cfad9e1bcc3778beca9e353c432757458c2e186c6ad5743a0aa4b74b3b4acf8c2e186c567554baa965afaba0c3e10f0153de97494f707015cfe41a87f08c7f155c31f55098ade5422b9ec6d311895cee30a864eae7304fcabb573781a61912923d2470ee151fe3a6947eae6b038c2bf5733896a486ab98c12b03055cbe08782432e5b038c2c1572b80222772b94c5a108fd589ea7796270b9d143e2ab850eae4f168439f57258c2e1d24a3e889911f2559498581bb082e3b3ab91c79f07ce499a1f9c3f324e15c861ef8782a9b3101ca6c8402acf704fcb3d4343868a0d0c064571f827e0e12b8ec32d08015c6e2ab850cae331574309864cae2f0a6435b5715855213a2b79c2532de55c4e1ec94acae230d841d4570f8eca1adab86c22308894c4e3a79312ae17121c989d313088d4abe9578770aacb1634ab2570986c21d3c1d357078aa613ec29857058aae1912b81c01112355c0603681b68c9748a488a864b24595296b7b840090f70c9c1d0818d01ea21ea646c3ef036d30e63a4874f0e963232617d32d0c2a5292612cc25187218546174c258c36185c61256ff8806101404f96f6adfb027404f8404adf7034c31f56f9a1ee47d432591f6adef0ddc1bc8034ac03580429b56f58a6e04142c256f3865a0bbab78c0e50c7d5bbe23a850caddb1854a529234add70fd493756e99b2a1bcc5f056e79b9a1bcc5fd56e58412117ab6dc5890e4e5b6ab3ec7652cf95b8e39a877cabef57dc3cc56e18c4658bab6fc1312b115b7615486b4adb74be42e0559d8d9e5672b6cc6cf24dd5b5e42a8444adab0bf4b3b47b1806a0ddc3d85683a9ea10a4b4154d78c12535ab69c61b262150362cb940cada336e43628cf4ad9f36e437b8bf8ad9b23ac91e56cb843a193a5ddc6f71775201e40381d49aaf185c6ab56c9827608546dd56c798ee32a420e8d9aad8b1d9433c873e9acf188c30b8d66ad87088cb5b569786e25a5c0908406ad83127c29c56bf880e100cb5ec33705dd5aee1b890a69ac3188c6b056b98e761002b5bd37f0ee122e645c869ead6b11d4b59c05d09495ac63b1873ead5f0dc42198400ac5703e4b1556ad843a567ab55c6090b32017cb54c05b0b8152a698581bb29515a9e3a083710ec21cfa3dac7b50edd5a9621b8400ad470dc42045411883a5042b50c13f0b595a7e02f84a6ad3b1bfc3a88796a60b0d8446a9304acdf0a7cb37569b827e515ab4cc21d1b755a5e1b884072c8e0722b4ac75f0e7d2a5e09e8a96814f029c7d546b18e561cb4358542d839250b4202569391c204ec35c5577aaee16cab48c61b0f2d5a3e3b083db07894dee25a86c326f61dc2b46c8b711bd4dee47388bb0d3d4c0e1b087590f594a5633886ff2529351620b930297a72f4c9bd86f71a894dee3798bd397a21bbc5e948939156224c445875326f55a2eb3b82fd08794dee2c5861b26f55a261b896878eca0f22ad3c59f2b4d518e3b29462961b17ec39f4b0996121bbc5864b0996122e0ab42c26b26eb4dd491e4b0d8dee2c32584c6f316115a0e3898fd6ad03028c0ed567baaee57a2621c1bb03a92e8eb3d8ba30dee310ab3fc165111a1fd40c9567d853e4ef2b3dc6ef0de62e825d4c26b175159563a59654acf308dc332567786c20dfaae7c47b2b9d59d62ac80e6ace7102c1b88429080559be3b28fd6acdb0504a2b566b80ae02dab30c3612cc1518e14f86b6a8af1c7ca314dbb883a515a220c80b10b60874207928f080206ec20b94810882028c1a083149a4b34946dd56698de21bbc68e4c098dea3022b33c47d0cfd598e0a0871f2c3d5986132837eacbb0b5c4138318acb71544286565981460c62b2ac6bf0edd4bd697a85b0a5df186c9774d258dea3492b29c48d255559461b894fcac9b1bbc3788b48ac97138c02984eaac931af4b385393a72623f2a16c1c92859591e1b884350801591620081fd0391590e4028854a6eb0d849ba4a5594aa1bbc51f563d8c2214842a885bb0b3616642884fb79f6e1772b1dc5510b0958e60698510ac6f087410a8ae2ac6b1d8c35d522b882648aab14c21d2225587e9cf8770ac3b20140ed56138d8a3042b02c6c5167d580628885510a7157fe0a39252a32f465c59955f181c610daaf3c21d14e1577632785878b0e1db29eac0a10b7616f423a93d49aaf186c6ab55cb842a519aad7c74928f956a61eb83c2aaaf104c95a55478242054aa9fc0ef2cc554f69018dccaa7700444f15467883a519aa99ca631462186c50c552f99f637243608dc0a94b225ca525529806200840ac55118dde3702a86c417074d0e0e1b08382aa1315dc0735503853e0f12a7fc209087d53a63a09510a9cb168401a538ba7161dc2a70c755083a1e62a51c5a300694fe61b093f925b5527e39c87330ba952761e3948583f6049c0e454638ee245264708835110a4522a2fc10f0b09516ea429194a8af20dc96d5441882e4b82a0bc21d03b54e26a4f9388a81b1d7c2ea53ff886a0f1a9f9c2d506060b4a9f2c2bf27830b1418c4cf38dfe33ca9dcc6ff1a9534b630b861b1a594ede0a0813f14ed4ed637f8c48a73f1ae447053898b1a568a9bdc5ab0b9a) (q (ReplayFast.packedGroup 6 0x45ac037905311e647041d083d912ed418e51880051306265c30d80df01b619144eb807122e61d1c03891e713161d944bb93090b92418c35e86b50dfa107a831c06f20c61b448cd51e78d36479a984c8f30742565c9205207890228de2ae84e494231d1c3cd879707421a6c4d88765149d27e6263920693e728c451b861b0c2e28424f6c9370c3624924ebc005146200444eb96091f76278e4e8861b13c9275e00289d707ae0fbc49a8a310022278c3a3807114ca269c3b486d10d6a1bf43cb88fb11564c444aa49d7800a28c406f80db0c8a475c4d3ca650c36286a229c9a30c3626ca002c00508a61d7ca9d9421133f27e437a8a4288a700143b1801108a6275ca1089f30dea28e24bec6110b75114e0028453002227743b39421079604c4407836112fa27b4984965492fb1bd451e480f933e1bd44d34453a33601eea10897d0dea261a002c75f0e8e28c4037806d00460064a8e8613000a265403d8453122901ee3a3806f00da008c00c9770800b28c403d880f00095dc6b5b820902b606c2002d51d0c26171421c874700de01b401180192ee2606c0db815912465adc0088ff31e4240f40a08004b0370fbc4995771aa3a082430987472d6d203e518807b2a3a184c3a3806f00da008c00c818908a705643b89771109d01ee06f80db2a3a190c3af80cd00de01b4b2f807b126a08f4427407baa3a1cac39b806f00da06c40da844b08a6116c20185f10f25001607981e1044e203c9b087e900f600140b55819828216cac0bc6132a39605603785dab0231d9cc0858138c2659c2c08c3d12bd9603e0c6818b1e0d6036038806f30171cec39983c8b01318243c9555faabe1db2c03c07100de1d94b87873b0799522e207948ab00b0b9c7d85803a91a0b9cb5c5801882a0da41e983948f5f091c3d7884aa23b0c8488e56d783165b5abb0c6d12ec10a1e20782868a5b03bc296415d8c0e0572be7c40d2f9d41e608f9078afff1d843ce9740aa5b00cca96553f80d654fa412c31d10494cf6033933ca99f1e84a6748f18d3623c409c56d783c25f32aa6c2ff2a9a5b5abfec60d0cd15fee027808ea9c71054a7157f9896a46fabfbc4150f255fd60c3836f07295fce087936aa92352443b757f182765622bf7d6691b995fb67f98f21031a40f2bf5c61725d55fa604d80a10a6d5efe04e80a10c0524364868f332f7e3d22bf3c17b0d395f960bd85daaf6b5ec4bda57e382e20f2205cc0ff01715f8614b82629aeb1d246ba57df8d5e1cfa2d8c58d0b615f7630986649b0f01740ac4d2d9ace34b46c3579d86e25ea2b93c7672e4d242e485979c9f8f07dca6c4ee186d253f20aec62f02b93b467e38ef91dc23b42482c763120958c604e809f080d45e60509630a24f190c2fc9123840a100a7c9cf9322f23e6c17c91269f27448c17982fb1f25448e7c282f522455f6e8a18fc105f64692becc5530c895f5e39a86b6ab5b167cad657d5a7ba1802be9c32d06661ba2b9ac0cf2e695f460fd8180af9f0dac1ca57cb83f6049c0bf563188ea00d2427d7cb1fc658c476b470d8e1a214442757cd822a05aabe5d7cb1dce064481157cb8316063478157c988f6142abe3c3c9078a08040c04837906e0dfabbac0cf2ee935d64858d74ae0b5c1430157c5a22a3d248d3905f119a45d2a5ac755296904662e58118af870da4ad657c189fe14c2b2bd6571df15efe2628f3aaf7b46b48eb879523b549b6b3b926d29695eee3b297b10e7d5ee61e497b782561cfa78ec4c909aa3c72bdac76712095ece1b6836f00695ec61b997b0a76701649d94beb840606da5f1cbeb17c618545ee57b186ea00d2bd7c5530afd491e3a49246883f1d2420f4ecd80d23b326aed1551e46464481f88cd21e134b630d8d5c95b734b456d4a37946e28ac30a8a1caf5b1d9c2d183750e7d5eae3098714af531d9c98740a99e4202a47d44d378e7a0f12697d1ad231e10ec8774adb9a5e188c69b4acf959e2b6c3118ad095c32b8456cc61515b11f5603587d4af4f169c30157a582fa52fa654cca90c2e32cabd1c84311f15e8609181250e7d4bbe09f92eeaf3f07e4322542b8ac250aabcec74b1aed50ae2439204a4f710aca1550198032009c03684a909d113e6939901909f249eabcdc5db286a1752bccc29f2ed55e5e3a4874d1af95e561358baeaf271d243a78c92af231afc624496180222582bc7c7350b755e363ce95789aeb1d446ba578b81a2033c21b578984ca0b32bc3c6c11b8d5dae3a9976aa56f188c95b578598721db2bc1c7a129615e060b2903caeff184c82a577daec60e4abbdc41d08795de6079807ca56f164495b577797f609ac6265393883a4e4ca7043ad8ea6188c2c883ad0f2d5dd6069864692eb1bdc4ba4d338b1a164469957738af215c4073577184124dfa5e3c6f5178d305637a8c14979f1bd45e7576f8ec61cfc3d2c6770f495c5e33c9716aedb5b1401a576b911e490c2c886230b9e1e6c0af9616a953188ca545769892e1702bb3c75302ca41549bcd3790b9d52a647088df112e490ca5485e6ac4f238446f88e9110a223c455962691e71d244795765a6e656bc47c5597ab2e237abb1c27704fe00d2bb0c765053e5d7e33b86b6aebb1b4435b575b8de632e2bacc08d09d15d5e37b86ef17f15d5642e87caaea703f4ba8c321269d4c163a7930490c312342458ccc8c57) (ReplayFast.packedGroup 6 0x26cc42d83d9079a51044e4456382c2287406f80db0c8a089e48091d682c3008c00c815b01be036c3228005044e27ccb0481611306286c2b189a30ca204c4985964f11ed19462b196271345158e038806f0ac5058611389f32c12037c06d86450ca21fb451480df01b61914b079609019a01bc8eb8161126a41740b2818f13622c2c889416181be036c32291d70b2228c43a99609026205844d8836125b620cc92192cb0f5a1e5c91a866b0dba1bf427786e714b10586b0480df01b6191451881a907b2058488947ed8ca21d4c09880db00e201bc0118019243245cc82e85c92612054c0e4818921724ccc3f6932511e6212cb0f46518ea658240388995130a16448b9930912ee24ec51880db00460724b398906844f28c406f80db0c8a01c403780230032089cb048a190ea619444ca921922e641742e4930912ee054c49d91e3120f0914b1489788ca316640028a310ca25824a9d880d908e267a328c7530b3218242ff81bb026201c40378023003248648b9905d0b924c24328945b02a60624ac488f306ca0c9c0f6945327be1092328c07100de24f42b1c371101a0f32113ca310c36166400889e913c500164838005044e194406f85c501b61914b048a651462158c038806f243245cc82e8a1111f622acb658954920f001411385630ca2582406f80dd01b601c450d87670ec626c45278a65086e10748f5915d0d361c6c8fd4651800a089c2b18a3101ba036c03886130ca23ff43b0875d0ebe10dc2298a17143a10748d691eb22ba1de434a91f88ca3089c51885c50ca2269a480c06f237e172c81e46519462186c2e28005044e158c038875d14a200444f186510da60fd48ec91bf0d2a454a328c7611462186c4d985c501b60334037824313da088c0b290228ac728c44e396090ebe1942113c0050ac6089c3098a312a3a19464dc861b1391158e113861314621d1c39a85630ee2238441a88850ca22404c0b89110c2a241cb3b977113fa111c3458a14922319441138a310ac6244449389010e8e0014037806d12322692497d2ab240e194a493c9270c2e24da488c2270ca224043a38a310ac61dc4475885b0ed60014038806d0312088c222834107ee580c09897892c3d24063b389f28ca3158c11386510c12182c3a3877111c22214480966d140d2406309806f128a250c2ee8947255612344a646518ca228c4111821d122228c411385630e8e194410e890106c25624098940a920328c430989010c36255a480c901120f01bc2ee89a28ca3194411349018ece251a328c74714621dc4475885b088a23a4455865301fa018c21f831f03e2150439a861311c2201432885ff0376004443e89510a3e5202328d4831201158e11389970c2628c4037861b0bba260a113c227146200143a3873301be036c031877111c2237c4748897248622ac32885c5125e0e743b28645127e241c4df89c92d3a23cc20f89c10dfa0cac38386e709de48d44dd8503136a1934327856303c651a249fc39d0e8e1dc4475885b00e201bc036893f087e10f410483411aba0ed48af8f2d119a411a49fc07100de105c1ee83c2925f1d1c3b888df248624bc49f899720aa25da49fc92f14621d1c3b888e911565b2c1138005127d266e14586a0927f01bc0368245127a06c41b096de925f089c002874700de01b44bc899b12330d84122930d2b1119463a3877111be490c0028733019a01bc00c8919125e1d8c4eb8979133626fc4e483610bba5a7420f89c10dfa1b9ca4685f9048a24fc05a86512b11275e48c8a310e8e1dc447488ab11be490cb65893d20aa255a497c7470ee2237c92189b91346415450e491981be036c3b3892f0c8a414a113ca31000a1d1c06f80db019a01c40368243044e24640088a2b21aa1d9c4dc864513ad43565158a31044e001448c88f3019a036c121876b00e20fdcaf78f8b0ec643bc11189bf23ce454a7c5c9b9083a268a515c22701b6246400280cd04861d1c518877111d222ac988801101be036c2e2864500e201b449f89d791e6107c195822321aa441c782938b0a9a479c7c54919946200143a389190ee223a445596cb122124be3b38a1c91e3153412388f0844f0014518874713925b0c49b4005946200144eb9533044e60744978a1d145624dc2c8924128fe237c0dd888f257259cc4d9581f89de1b9ac0ec0df000a036c322953307de475a829c07122e648648f38a170eca268cb1388f2844f0014a9990531462275c3a38227125e2874c0e8937248223a4455931112ad60768f189b306c25b7ca64492f81be001406d86452a66275c49788f3135a589e038806f22e60e8482e492faa66275c038806f2b52203620b88f2844f037c00280db0c8a54cc8298a3113ae20341138765125e478e21491e2925f01c4037806d004600640ac917320ba3d1c90c9007031a224e8f3892e844f281c50c876b0ed21a3c21c87470ee2162c47088df11d2589c4429243111e22ac44994ef25564c2cb1785cd0c9a193c0a0846d03c61534113480db03a2832113c0fb044e203425d581dacda255a8f1c07100de478ac0dc14125b55dc600889d113d3211c4f455978dea24aa4f4c9e90dea28528b5d16b128d54ce0029532a2d7050409894c913f9418e2c585cca0a7275c51880051306037c06d806f0c8a265c30d906320a645ac48a816523820f5c4bb516b80e2))))) (q (q (q (ReplayFast.packedGroup 6 0x610e050809f0dd9610604f809d080a1e2c3be583f8f122312a43c413290d60f614f86b70e760f12c1dc09f013a103c20254c5813e027420694c4b073103c1838331080e07f40735837881e60cc17194a4b06b166424b94deb06700d40e396feb06313ec31885fcb05f0b9c2078287305b0c5c08180b6b057105413d8310826b0d9409a8380b0531cb439587410daa0ac435d581d9bde607475958278ab24fda9c3d387118d60963a087430e8a565e62695971aa1608e083952ab0431afc57b581d89963a8ac0bd79118893b164598ec50e4a1a32c0ac0f701ea39c2126c247049a0dfac04c557268f156c37350238e9e4d1cb3b45238a46041481148299cee39146ff88291cb5601e17394f48c771cac397863b02fa176231ac78d0f0e18d407357f386520c7473c57d1863a0a3a689cd9f0dea344abdac527095154ce27484eb2a665e2629590a2aee319b498156ef8f1a1e1c11786370cc95b7e1028664ad871d3ca48566983620b2c0d9564f8d0e5d0ab14c6c51a8d18d631a95beac4f05045c64c618dea3182b07cd470d7e352ab01c72b0e5e17542a984eaabff1cc43c79630abdf1cac3979814ab7705045b35597827e2beaa99c10501fe13aa570c78d0f0e15ec11a8668959f2b3c5708aeaa9a71d941e6486983e621a2a66c3f1290d51d61888d451f6117d623d85f50a2151a6171928ea813007ca0440bd80aa02f2a2dc1070479514ebda8034a24707fc8914ee380ca3b8aa20c36307013b8e033806b1dc550de2cc8371038e57faa0ac767281705e42ed53df8e8660229d6c6172c5d4de63a993790f354ea62c5875326e6186c9bc535f8c0e072205cc7910629013602680b8a687165ca5985bb00ba3ff2963d57d0c1a4b1602e85baa5374aac2c592c4961b2c342034fd9a58e3f6494d533385f603bc9485325905a0d22990c52300aa5332986c3d1287d4c2604f83392fe54b1e0e8929aa57313fc23f4d378e6a34da813c54d204d41b6075807c9fbf18442e14fdd908622441d487270ba13f46afa959e9ee756ec3304f639ec6073c0e58f729ec73d8c0e8906c9e9f3f447a747198e32505438d4fcf9f9e07347ee4fd19fbe07347e8529b9ee2072c7b04fd9839e41aa7a9cfe51ea607347ec507783a2073c83b429180860bec148852ca4db10441c78468a40f3c840c7903ca3f73c640c79034a3cf1e84ad951e3805e054a8b5d7a102a5457ea588152a00b40142658ffea2bb155caea50d58c1a1992829d57d0c1a080c2de859d0301411e2f081c8a04715442c04ffd823e50da7fbc4710a8a12ea7e4c0cf01c616027afd57d0f4218340dc8665036216f41ec82031e5b04ac0c34ee18aa25bba65ac01d1969357610181849a4b025c04a8f5e996b00c42524b3b812e0c6c1799320955b1e845564b318816118a585c5210b012ab63a195b295431d841ef960a94ef1e743344a6d861a0c1c1314a59824e5f42528c04f2535293e0278158945706140c180cf003a023a514ca29044608745364a299542085c5984a17942e32d455682171675285e50b8b7f042a2baa50bc223043a29da50ac54f0a861932508c06700d20eaa4f9d5d90599278e3f487ab0b265f324ebc50328e927260cf89c7823e060a4e0c201030926fe09f95f2937705e40db49b981ea4e7403e47b98f724aaa4dac05f0505269e3ce88c4933f1d7c3c14995af6600d40a28394930b10341cc447d8e7217fc301847d2e3525e639e87370bb1255e3a28ee092ab184429c494d845a10c422f493d882224f24a3c355050d251628485fc9287168c2ed48b9917223e249fc3cf25f924f61e7943e9277017c8bc492f8a46534a493c79d0ef9247e3aa926c92331a6c34991c292231d5496392ea921f59a43738d24920f07cc04e810f2685240603293a890d703f41a4856710632204418484b813e0cd407347ed8a8a11c425c47bd8aa2148c6e580b70042015c143850c8dbb1b8c9d64651820a154429180b70042142a2e4c6090f79158e8a983a123590f6e07a807c861f565c48f4293882e601a0b5c2650d7a0b4a0b0c6752919018e3a992c726e5005e06f80db0c8a28c40b0801700de01b40da97ed13da475a00bc16101be036c3228a3100e201bc2b180170e924bcc46f924300c6186c9b9960f243245cc82e90072c4e0c9c2e491e7022a07b40c68169049e0a4a031c0170ac6058406f80db0c8a260c03189f3299227f48b5945680c70044038806f00da48648b9905d1e8e401c20f88f323ce153425e811503da0634435928502d5005e2b1816101be036c322806f00da005c4c18a1b2c1227cca6489fd07ea249409f8fc9109e036c0668071124a090c09f844b07b63fdc1878fea802f28c4038806f00da018c30d87532c12583c90c917320ba401c487803b0b92063408a8935036208243288a0b299228a432788a7114a225c921824f246a4cb49b98471002e4d7a328c5c90ea6186c32788a7114a2214921824f25564dcc236801728a5158e0b0806f00da265c2b181b1041219441fa8a648ca300444f28a1d146201b492088e111d22214455864f13e653244978a0c8ac7287451880db019a01bc0368937109e082412183f114ca490447088e9110a22acaf48a0d299227cc3274161800a008c00c8161132e158c0a98a1d026228c4038806f12ae0fd4532874d2b1249041af836111d6) (ReplayFast.packedGroup 6 0x40405d578780b2506ab11c1072a151fb626387ecaa2b151ca8a546fb10e14fcb1147eda8de1fb2bb6c2972f51539609294e4a61f0f74987573f87d218340a785bd0e7a166c2ce985cad1f0faca71567586d2255cbb6504f80aa413a31fc1210c7d570e080958580aa02daab1c13b03265cfc96d55498e8a5ecc39f530f8ec60a7c98781790e7a176aa81c6bb0d6e53c637e86bd0e29530630b94f097bf1be437a8bdea62b193c98a85e4a96f34b46d9487190e24e449ffc6c50d8636da9c8d7871b7d4c36395928aa18f431c34490faa5bb0b9c2078316a59b59dc96e94e0a55305d41b893fea4d3127c310522f88225302904c7890a7124fe208893d00b624fa1cbc36907a6052c1cb5189842a570a8aed5850d19401e14f91889f3b1dcc0c987f311d13e1e02d80510369360e3a48d989ab3105413d930c9a2f08d43334d0f806200840a94b1b827a04fc58d4c1b983604f409f8b2298372d5c09d8c20957f2afc5a8813b18352afe09e813f163124760508071067a59d217ac2f51f3a3e1c1798f94920f15d4934463f83e6072219ac907066a5fb41e1891d120e0cd431f97ec956f343c37a8d8a956b185c6b24ab38c2a35f2558cd590c36360a483c90702420cd40e481f331352a366c297451b310cd619a8121078662840e481f30816117c2318789054a24f40a992c502ad241e027863f02421e840a981c9082207cc231433587860cd4483891d8f42102c1578460920f0cd431fc3c330f214960f9945a866b540c27783c300e2628468b85250b7e18fc3d0840b29ea5f3c2318335120e13a446d8abf156a2acc5588a69151a188c0a092ec8c7f149468b9503073a18fc567891d156e07740f98f4720ba4824803922d222604540799390923b14ec2ac855109c6236c48e8f4720ba47dc9179007244e04540f6832b01ee4cf255bc3c300e253d419a884b06b6119c22f9479120e072429c80310a1518fe0ff863e8a4b345ca818ab70a49345e1b894bc956f19041e1807131421e844948ab70c1e52dc33481ff0aae08e442594f4956f1904aea915d09d6038ca5b92a926bd14963209503037613bc1ce85252baa457427588db0a762afc55a8ab7123a2acc5678d17200e55241d692271e8e41740f1832b01ee61ca292c6410902540c0dd84ef314214942de84eb11b62ad49668ab0aa070f0ca8184c106e252f4b4781f305560adc15881c90062048420598a508c21e8411e928901d2040428585132fda2b3c7a38fc12fb6558aa81c3712a05629622f8371081652f423087a131474a2432258a18e6a1cf41e3568f87860ac422f5503aa06102cb4755038eca540ac4fd86109a23ceab47d68f0da9627633a86d4ad1f1e7cacd968f05621182c4dd20721dd62661b097f0afef182c3a297f6b12f12647ef54a98b2252a2c4ad1750742417ac49c2050c89624617386ecb11f42a424b988d806a19f41769516b10b0544b558984aa2f140c376517b850205441cc51298f1214c458f8536a24b07cc3e897ce903f1cec39983c4900315040f888748fa304840e447af81f262120dfc11507421eba055c54101e214642f181bf10021ff440f87d109ea002405542f585ea45ec17c912885eb0bec17a9124a137104449f487190e2426c67c5395860a1c6c2ac86eca65313f4a35498586d62612124c2492a2d05a60b493292729622e2f881c8b113620c9458584b10f132cc3a588586424d5a9fac53f09864fd2c41c5810c1e1612a7dc4cd29f555060f29540a6d704449b5588187420a32c3fc5110a1a182c2ff57dfabc20bba356c6ad2fbd61f6af087130811496e0f2925aa6d70ccc9b5587b8402061ac3cc2af08bd5ede09497b6aa2f0c6ca8b525b8a82496a993c28d264e4e5aa80d3852a0161de1018180b0eb03dc03e4ee18d2a0a3a2fac5570be923d607e83290996409a354c5211dc115a607e85430ad223d41a446a58d521a92c30d8611e66132c90258618986131c7a14fd987264bf402d815494fb29f454286f915812f3e37b8bce94fb1bdc37a8a7c979b299c37b8a9092db3f644b643fb87f60b5a57fd23d19112b36207986094ff1bd45e64a79952e2b32533ca6714f22c0c09f8afe94f304ec09e8b9a94cf29fc533814114f161ce08a933c864b025c19258719d8261be751869b1cb561b602f84a8b0d703acab1586980aa056abdac0590e865ed2c33c05d02b55ed623a97b4a7a71d0c00f93d29d4b619c34986951d49619e72e86911ca16196c0e84c909aa3792c31c1c51d9d12e600984b8b0c34a3c0fe8400a76f08bc3324a97a76e2a5c59252ed8b1a4bb42f257d58c865f54073585f82165feac2ed763072d3cd626584c31e69616e26792148bdf14942f7915cb0b3007c01984a6b0af165cb5856198e9e5862a2ac1b928aa06c2c27c29f05a96106050809f013a101420487910e7a180a526c58d027a16b2520d84f1482610435f8a4c9fa33f4482a58558142026c29a57d581b20354050809d2fa9614e04d809f0f160c5a192c325267961462059630b09f508c52b5425a84a1baa872d0e5031e40da239c6bd099a11cab90c7612e4161363c59630b0971e2cc24c3712c61611e04f809d06e24a3ab19c0d701960d727a7d6331e9d6106c23984114c13e4639b8f90b0836104aca8a56b083035c06a86bd2b5610dcc20584794c261163b086bd2e41)) (q (ReplayFast.packedGroup 6 0x409a61fc0cf01c61612613cc3f0c46309a6b0cd611b45337630b861519b9642e33d867d2ea55c669589719294d64263a1942ea48b48f492294e0b20f21c436a91d88913122468d5905983629cc0a08a94b2075bdca6c59018926335268ec1110b0901368ed912d239e46fc0269152897f12fc6e84bef8a6a06f42984a7f94fe347437c8bee94ff1bdc53f4bcb8dee1bd45e557e185ca19f4bf058ff85ca098ac7ec59d02a563ee3778b90a4a70dd492958f98c2e1e6a973d2e7087d55d6aba957aa693076c18f886d8a5a4d2443658f7a842252aaf9c4452716215439095f28a3f194c28f8290a0ef5ec401a867d214d305e3788c169edb41dc7be81cb1ed963d659b8c0f02762aa2c5dc5590a155dfe6dd92db041220cc33292432efd308e31b97a49643026c1894a97887e2c849be4a79952e29e45ad813b1845621e963957d02a6047ca4c55558052054a9dfc019004601b4aaa41a38cca068c0fa93beb1031c44a35585fb1a2252abeec0b30936241aaaac15b03692b1643891d8815355540544abf84ea09f401a4a8f957e2b140a08a8eac27165ca6f54998ece553a9dfcf73277d4c6e2cb85d6a1170824bee507f887e215442b883511c65262834c54f0642079410c934ea04b584c6264fe59fca603c812500d8ece176a777d08b20d241fc80688cd1ddd36b61ef955c9b4f369c6d6969d1b652c7661d8b1d043a3032657d31b195d5446a888dceb0af32143778c8eb0632be4be1c6ef15e15f060598152ac230c7412393332e352de6002961095cb2a9c6578b79042a2b92bdccae7155208745395789970a31146a3966d1b7d5da66a4966d17115d7e37a8dc0ac0b58145c245cd8b22188c2e64c738e9e1d246394d9b9a5a366aba9c147029a00d2b8dc32731015a463a996909e6b132479a57078e86615aa66c41329995b1607a9396a87307e4a1c4f5f846e3d7a3dec1050f7959e639c97d6a68315149a05623822201e2aefc7a12cf1345e2bd8d16a61b183c986558d80da588aa9bc3f52db145ee20a917aaa5b0444a1954978c225da29fac607306129460ce8a5084af095c4da506d807241b24a6c7632ebd24be2a8892e8dbb156436e484b80e2212a1ecc3d91299242e3b5890aa7471824a4b4d2581263492963c597258d4dee0829788a6a700b4a9653518c1a170a893c557224d04662a58118a5e30dd4bdc45438a865d4a95bc74d26f544ce0779352a23b1d4c95b4ce381ea51ca66fc01d2265335630597c096171d14be1490b8e92242a4acc60f2b192326305970690ff0dccb62482199aa338c30d8cde88b31164be643fb87f60b5230ec101214515a608080b68a47016c97844bd87ea4122235c15302ae0174a6b42d9845a117a078c1ab30bd030602d8152809b091c09c93310f7e206c416882110de20649a8869b06521534132828527ea46dc0608fa900b211ac26084bb001211c4c4391c91e42149c25e804d2a6e0bc416c917e8183148c123813926621efc410886f10361a6c194854d008603c4c4388e51e4203048ec93330592463a235c24702722084437869b27ea46dc235856b239112f68c782cd01fa4e8c026446b848e04e4410886f0d364fd48db80590a46206c416888110320ca42a6806b08e24ec42358f21231e03fcaec80fd223a15a425e88e5042643ba291c24702722084437869b012602640078fa9239223c42608523239e4fd48db856b80b211d429384a4897b4a1c0d08ff3207a011c08a87a888d71a6caef882110de23c446584c91e420b248ec40c58aa22c2a060c0c1018a232443f84c912b2159c2b584bb097a1b5c28985190c3a11ac8e4971b23ad622e0ff812131151126224844f0f25618619c86e32911596e371965a9eaf1cd47ab526fb0c249bc8ff55e78c1a1e7433054598f3e62ea59ad4591c352a9e553821704462cd2553d5e7154d496630d9258b1e7186cc764f9d82ca3e72c78c6132bb94dfe9bf9240b1df0fd436658a383f2628ac76c21d1fa163ae0a6849d0b7d63a6111864eb1cf0a8413158e58f3a1e02c71d5f50f3563860c097ff030d637e0c0811f025624a2796cf2d283a16f2c6ec4950b75636e3079494b1b30fd43c258d78c1a1982c6ac13d240159e63069678b13f19b4360869ea4df627c90a46cd8d9a49bab1fcf730b02198299ac33b246e1002872c14103a912fe6e386ff1b990a2e8728f1a82db024c03280eb2c7d01e62aa8584802703ac01c80790f7e1f94433809300ca07bc2a582dd0b964cd4009816d051612fa5ddc6ef1775634e1e9899502964bf2c68c6ed0dce633e19c871ab19b0f741e88156b1971664abe862f28a21aa4c64cfb70ccd631e2ed811f2f3563163af9746b18705941d558c182ca558a815c2ed04c53c46866902b031e3c42c5fc2cd06770cec15158bd83fa10daa1fc3d5287d62ee20883e731730e4c39b8780b16f1834a7458b58c2e4c42251c597296616ec02e84a5006211e42ea85db0406067c0bf84a3214d4b9e97383a6b16708ccc5358b18b3e529ac57c7492c3d065e0338065032d62b647e879ab1570f84aae58a9903e1aca430d3e70dd912264308cd10912340ac53c35b08d1557e2c5874d2abd62960c78ecab0f3343c33f92bd003e054a784c05d2a52129a022c039008601147845873803e00bc0aa544781a2511ac2ec05d2835544e1c79512af53) (q (ReplayFast.packedGroup 6 0xa2c59a8a5c8b5b01c4037902f20a21a5482f444386c259ea1a3c69523dd0a2e51e8013002201b412283470516277427482c705821bdc529828712e10d1e37a965511c2221441a834709025cac4c7844313ea12645034443827e4bd21a3c01113ba01b427289f50aea0012145c6bf0cda595447088b309021a3437b826511d6216c4e18a5312e210541739474848b084c499424380e201b4b068f148427004c1ee801104262772113c499044d084e1138243002601bc03683e904261af40d8806d004600640ad849909d1084e00983e907ea26b41098131131e599452e4243802606a4109c213312e089a109c213140d089e51e86f513e90016002806f002e581c2ee42258b9640d2109c01307d226b410982250e9e089c35e876f11c220d496d898e844f16a400c802302b601b403781b109d613a482684810bba1ee450c422592a205044c7421394ba0fd4009416b829e2de20acc9670dee27fa03dc27b0599004e1a38933042651c4038806f02d6004c03d8f572aa227a203dc24302d6004c03d806d00de51c40db9741041204c44e18159134636ec50e415980de01b4a10954f0bba1d1c826824509d501eea389741029e01ec4c1401382d6090c0ac89fd323e004a0b5c16b00da01bca3881b70412270c121815900e2089c4c08a0d0e8a64d44d083c3082e103454b86bd0449089e0b5806d00de06dc10497411386090c038814f132e64d44bb83c3082e5a2454b898b0d7e261a0b5c2430e9a01b40379471036e0824ba0813100e20dec9df816b0786089c3a685c501be036c036904d0c8e13aca6d82458d7a4d6c1b0880e82d7270c038806d082e05aa121c28b02b2282ca388a65326a20344d841598516056452e4213848a58220acc3471266056451885a92e8204c4109920100275d0476d806d00de06dc00982430bba110a121c24308873e2c50e4243882e18bc31f8ece802708241a39471138601c4037806d048640dc8d4914d1e36110c35e953309d63e7c8268013235d110e54b96c31365090e06e80db086d0896036925509d5084e036806f036e08244e180710786647c20b9493143105660ac834704260894104960900de01c41e18417301a3d5c48a8b0b124a5d9449b42258c92036c0668225048643ba112c06f00e2084c1e184170c9205644e18443044a57b43a385ad2d6d0896a4989828427192410982250886485cc9b85ad868e270c038806f00da091480f90e9219a3be499d938a888701bc2ee97410c2604c4ac34225842628dc32489c3068e036c066807100de01b447f8243122e407c87490cd1df21d3c91e83a12d6e23ac2a581ef10b63b342214213946e270c0ac8347041208941099609122a245c91e88e111be2214921883f0b5a04c4be745ad868e245ca3884c11386037406d806d0b5a1c9c49b843720aa538430f841d255a3c6c19487d5235128de0ac834700de01b4920858b11c222142d68131146e08240d797cf122928de92088e1110a4aac24088e9115651c40368a370ca505661a38fe902b164de90b96b69fd304c47f44ff181e603d49c54fe9ae8224ca0acc37b0b52008c00c8edb02b23fca76dc06f277d224ea8e861300de1a741bd85a9277e01c4011801902b224dc7f88fe91db6224a406c07100de3d5c40659359386037406d839d083a10dc8d645638ac640f21a3c06f00da0d1cc4d570180e201bc7ab94be868f06241a355fb80de01b4bf65471abf651c2b04c06f2e0157ee06d80cd047601bc03896090786105c10489c3051654ec008991f2bf55826104828b2a7600444e1899d0022519c4f255fba92627420b5c43f10aa215c41a88e3070a05ac3b7547180de01b40db989b2e053cc6037806d035e3b44b814f118d7a3cc2145d5fb05152cd6008947085175cac36989c301ba036c066807100de01b421b8785133e28c4b048453166a27b412182231e220a2c1d0901e966b267c06d80cd00da2cd2c8fc0712f39547e038951eac6b58b439c94a6a9e3647c8224edb80e23b6ca789634b2671cf44ab993185da101ac97c2e72956101439d8371040a4cdca4658b38b3248fa521c3ef2e8125d64ba8a42a42f1d343a789a29e8b2fb437c8d1a93f30fbcc59490992123d144fc9216ae8301b403781b49e7f0f9496b4f358dea3452484c9091e6a3cfab68c14f07ca06328f4c6fd25993f863b09740839f47a40e781cd1fc147a67a881cb1eed2dae5b58b5f0c462dfa618d6d11b99309e04e91e8984b30946138c30b25b1e1c3c78468b257103c18c585b898a616ac94d20b2436130c9145927a432489c264922cb24b03f4c924f67812602647b3524d813a4934c8d87d0b24b03ec86e4325822a0c92c91c40f080164863b385db0d3a1cf4a294c738e9a31cab93d23b0b81514eb9394528233025408c591fa3ee172c8f5591daea616fa23dc0a108f6634ac8dc73f12af169c4ab54a3aafe1684a5149578b4a00d223dc47b12ad64660fb8240b22f0f9422f432583da0c920d1c1a30bb1645633481f90cc16206c4098d0b22714bc8515911b1221564a46590f9b3e35b430d8dc0ab33313cb368d52a8db19f417286e8a52748dc3744ff9881e0b9c18a418d882a56620b6c18d02d904be0e385a7025d1fae0f683a10fd65c6a68cc09f1ff1340618e80f5252626e2665cccb1a02122c68c539d81ea4e74a36590d81d6) (ReplayFast.packedGroup 6 0xf1a4a2c36b07d2538a4a0c30f291924de3078912926b1bbc67a49338e9a51f2495c3b31381249634086850e51248e676891b8dee2f0248ac3e308220d5413d818d05ae4a1c2344913999a1bd467648f1881e64ba449c4971113127c22a485985ce5ae4c48480d800a623c24f90a88fab040c1ae47238e3a0ffc4eb471d8a06545c37586750f6d161ea5387390b0d16ae09889848b0f182c281951707fe1802248c00512ae251401a4455800a12944eb81c731190f2e39f830f800a4f9a113c14502d70014bbe4169800a09dcbb1867b323505661f7845e81b7216432940cd83e608ea037c005013661a401a923b00db125c4be4023ab86054c9ec8156803303d40b44017800a3fe417398910dd61cec566936a80275edc0c04005ae5600147dd801280231154c4d4005802224cc009800507c601bc036989b0022008c00c800500260f8cafd815501b60334113823c800b487400c80230022054c002801306aa005c489407186526432013c46d0921009623688f0802f004c037806d2fda115c42740118022009c012800500260af4038816b140e053c00b4071800a009415e8011004e297435e807111c222140098159026205ae917801682b353bc50c401180221f52038d37d0eda1d3450e4027802601bc0368027046e3232013c01307de28c452e80250d7a01bc01380712c12177410498f080e360443a4874f1365009e0b58eda804b0014009806f00da009c00c80250e8a0f9479f81b700e2129c48689dc80e3004c03684eb09d240642948454804b0014009807100da0064012835507de0a0c16940df87ca104403dc7a1046e118a002c005061e01ec0ac8587019a005caf7806d09d201c416880df0b06009429483ca8b0f01b42748027003215d4254806d09d201c416880250e8618341e5c80d13690c3e002807100da246c16a401187de004a002ca5d0d7a01ec009807100da00141328011061e56d4166896107ae24944c7806d04ca01c4166801307ae1dbc470883525b626b2187c01300de0fbc9df4011800a099403d81590022161c038806d126a0b32008c02300320042002c07b02b2008c00c830f000a00460a983cb002e183400884db0b85001603d8587126a1f5400245879486004a187c07b0032008c0ad815900260c3c1f782c12b6a3f9a187c0190046056c009807100de01b401293bf2fda0b34ada891512460a0c20988930026005c3d08e13061d01ee0ac807b002610441f187a108d21d1492a407b80260f8c03d815912ea28c449b86bd00da004c1f1855d00de57ac44485870c9a194c3098209240e547464689ec861f495423442438c1e5e0a113c7a10c1a52c20acc30f14ba090c009807100da1394275848107c60b341328889044e1b4400983e300f61af438e815900de01b43b688e1116622142d585b30e4604c434697ed125522263a395ed12491c7600983e30d7a01bc03681b50262281c2d98889111622d4474876d2b621c743468a38926f004c038806d07c60b52492c74f0e961b444d5430f931e0c3c009807100de25c44d6430f94ba0c3c121480d80264a2c002430f8e9e2494470883512a20d841bf958330364b6c1328131126e625c187880d000924de009807100da248c1f782cc924b01b43b786bd09d5090e4928243126e54ec008d57d00da004c7af860d12ce004c038806f00225c0c8cd89d1128226744b8c4292b5125063a6894092cf5e0c0094937924a090c30680130f42008c00c8669046e457a49ac01300460064ac042438486246e4b0953a84872494121891b02d657f4798491b84862494009806f00da009c00c9741002e5fb4208839512361cf493785bd0c221292121d53b126a0044098807100da0b5416686bd04ca24dc4ce923d11c220d41c1919b00f6090a49ac9250022005c06d80cd00de01b40a7823d3136246a492d53b12c224d40988925002201c403689cf13a20b543a68f1129dd2496a9d8961126a04c4038806d2cbe24944e782d530221af476389d5133a1d3c3b686f50dde23844e689d9110a4ac4abd89d2924b01b44924961802600441f783d707c65c0c4ce897b0e9e2506c4c8940926b01bc03681b5126924de009807100de56a4b8084173026279249ac06f00da5fb448d89259d8e49ba0b5c16b079509161228398922f1cf42de48ff84364cf2407c61b23ad1ee63dc8398901b56e4009407b802601c4036835500f51f56009806f00da08dc0db47b98e7a24a230fc609298516b649387351251114e99887bf07b50d1e2f0850a8527026404a901485174d3c37c887c848b1cf42e0424393aa1bdc4b0421386c21d5420e94e111ee23e49c9883510864ddc1d440dd84464dfa009c0110486004c4ee86d11491004e14580710d6a084c4e180df01ba036c037871928ba1d943b18437002624d453289b1143610740b290448027084c009945d01ba01c435a80df0e321d941fb87630e6a298c06e80db086e01c435a86fd138601b4013841f248a09143098453134613ac51886230aea26947d886072cb617f2145c2431491091603886b50dfa00444e19245248e0a4c4ce42438516090c1ef80128487090c30f828b01ba1a3c06f871b0026547c1f580dd01b610dc34780df0e36270c531898f135a1d441b0841d25ce1a4c1a342438c3e037434780df0e3609142d6818f04850a2e1458a5c8c3f)))) (q (q (ReplayFast.packedGroup 6 0x216c21f841711d21fcc3b28371053e59bc1e683d102be311409d8192a6f3052401a4a0d8eca35b46e0829f07ba28346c5837126f128366b6829f170a290435e9679141a31149088d470e8653249f3c87f2ca228f293ad09b0292535c24a927482b30f5c52086bd046e02340db817502b24f664b392d882b310bc1a98158a79b02341ee8a410d7a4aa49e6829b052e259c276849d092a4f564b093cf947a24a29e6c2d51fae0d0420b843d2bea4c2a9e5c3d706b6117a9dfc42916614e4e3b2829f07ae4d8c11b8a410d7a5d84585808d0e721cb4169852303714dde1b893930799447e88f9376a7272964af04a0d8eca0a7c1ee93630e8a0e5c50653798c4616441e283c9082e057c9bc5381892a28f29bbd761053e1d9452086bd07ba02349b1984f05a6290c9b5835d1a2f5dd468b536b8eca4daa23ec6070e86536ca64846b02425e8433a847ca23f5d8414f876514821af41ee808d309e0b4c88f9363135a290c50181b924ba4dae198833331514d8e1ba97e2a23f1d0c2cc94c9028e148a7f8d3811a8d310e52c83cc97731d94bb2927b0dfa105cc544b0b8d7a518a43ec7650d7a60f2403d75b1771147e33a894a810302046cf421b88520f5cb374081970a0dc43b58a410a3e21c46db874b010210341e88d592f9e310cb39812104363f6458596ce84371d2c6e08b8517da1be42608a3b147e201c88f820d0436107c95787090e0e21f2621cb8517da5f3c0988cbb043a4e2c3b888e105fe5872403d11f2d6d02065c2851f1b6e1d2c1b88c4501020f5c1ee8cbb15e2087409d938b0ee241fcb0f82fd11c2105c5f6880518865782040cb85188a147c6db876b10e20dc47f884292ce606ec6e0808115e204ec10b880725e502066e084c1147628fc0c4808d295a447c6b6937f24f63c84106821b0e121c1c0404ff1970a147c6db874b0ed621c465d821d1fe208fc8774ff1970a130451d8a3f03120234400c21d27161dc479088e911d63fc49cb88ab10b61efc32996cb25c20c7c400451f8a3e311466fc3d119bd147e14f837126c60f5c1ee8cbb15e2087409d95f320fe105ca69815f03261fc43fa8805106a22bc0ed94410a3e0e129b1d66f082e10a465d8dc125c256bc42b4cdfa50609fc6ac840d06e2290435e8765053e0f2466f93538f4a5c3a9a2cd592d9d4cfe0b881b4a677047c1e452f1a5e25f1a984c209082e53aa88fcdc10c26185cc87911f1b154a7614b827705a50e5e13f8396a4f7186c20f4b0b9b8224f449f909b1e7e09dc0a48af112c20c3c9798b0b11d2643c4559310a4eb26b449e52618df22fb246ccb851a8e59b462243d3882a0da4c0083d311b20e4a8f7c40f3005316e4ed840b19da316c52088711226248c49a835523dd49361f197cf06d64a7413b827f13be1d1450e924b143619d40a481452439492e50e96b0a477168450d42398472629a90ec36b08164a741f1827f254a5f3c90bc12102a9481e280912898b7316c49152018a12624262dcced126a315c67d8c5b11c220d44ed8913240230441b091fb06fd4806173835908160dac7d88acd082e10ac4c5924909fa55828fdc265128d47be173828702c219d4376835904fa1c3c28091e9939e274a8dac3ef22bd277e1b583e329c5260e1f7898293b7315c8da8cfb13b621c46768c97204a1bdc5e089350d0e47a40b049dba6fa237c4759243107e216c67689df13b6325c6088b3f083a538482a86f7296a567c21e854f03de0864ba851b5992e33ec62b8b3f236a572c55d51b5928a248a64acd5d2079056611b8158967b183c3344ab9967a3254ae58ab899af208430b862319ad33de3778cf680c7059403151b38c1a4a2a8cdd4c7319545e61aa89f3245506361f1818ca2bf1e84ac7514da98e312a62dc76f26fa1d3c62d50cd8e1e1c440735083a08a3cac0c790f6a0ef52141e65037842a558a44ac8950bd5407e10b98c0a0330fbca43501586820a1a7f4c59714353e9e4b085bc9f4b0344a274fa186a20d5c0734f9f81a249827c5c0f728e53d7e06980e30475146e28d8f5f0a3214547d04f5fa36614747d2451b9f4e471c28d91b49e6347ec8704f1b8aba1f12788c2992bc93b6e39c94629d9b02d42994ec7b0e60e624ecc35b13b102ee08180ba800b0014c994d19800a5c9a613c0051a312de60028c26966b0014c904abf800a493254bc0053235255e002895694cb0014a29447b800a11ea531c0053239297600294a294a70014c854a49800a41da291c0050a45290e0028abe947b0014ba94a39800a640a51bc00531a52186002886094630014b9f4a1d800a53923d2c0050f49286e002976e94330014aa44a0d800a59d2505c0052689281e00295009277001449d49ff800a4daa4fec005307118d6002863493eb0014c1b49ed800a5eea4f4c0053065279600297d493bb00149b149d9800a4f2a4eac0052611274e00294a4932b00144ca49d1800a45e24e7c00524f5273600297b293870014bb949b3800a5ec24d8c0052a1126b6002976293570014b7b49a5800a5bfa3d8c0050f61268e00293d493430014a85499d800a4cfa4cbc00526a5263e002953093170014a8c4987800a420a4c1c005299d2606002947892f700149e64977800a49d24bac005285125c600293ce91b3001446c40e7800a039a4b3c005249500d6002803492c3001491d495194b2) (q (ReplayFast.packedGroup 6 0x28f424f85c28b5f19e42d746198c8a07fc30145af8e7219dc51e85bc88fb0dc47eb895130f90cce29897870a69095e96285bc841b1d2430b92ae82b31b1467b40eda87606da06ecbbb100d020610280e68027037404080130ed621c435f876b01da352ca10892481db1afc5c6966d10d503763b5801301021b1406e8cfb167e1d249878abb04ae2c2a06ec3330027020435f876b01ba5e5c009887101da056443586bf15ee1e845c6813b07ae587c1358429290e2fd2076c0810d7e004c435808100261afc6618d7301da2bdc92088eb10b623a43f997970d8a291c5c640ed8102004c35f8cc31ae61dac43880dd01da352c1068d911b92188c9e6873514290836a6d892481db004c04086bf041a35ca009c0810b5e346c2d780810ed6004c66f9024802718642d7829f0eca037400980ed08fa490461a88df06e21a12076c36907a20f141e4820131bd004e30c85af01da0a7c3b28a0d0e8a0da41e88d59078a0f2410080130cea5b3a30cc5af01ba0204362876b0c324e4c585d0251ab2246a30cc3dd053e1d949b18a410d7a447c812839726a516be10d80ed053e1d9406e80810d8a16bc66c8ca5223e2b5c09d82150dee2f649bb8417087e215434386b88b5f03b404080dd2f2e1b142d7861919f6325c55d8b0b25e5186604086c501ba03b42d7837b0eca5e5c30c847d1772095c5544bb981da0204bcb86c52482237c47488eb0fe6216c5dc8a47827608545234bb9853e1d9456f83712ed62bf230cc6c50b5e5e5c30c921124822b2c585c8e911d604ec10a87f310b6291eb0f938b087e0664136826b063e26e22d7c29f0eca290435e83dd26c6447c9088cd11db624a40a687a528c503b610d8b6701ba020407696052482237c2d78cdf164516be539829f0eca0dec2d78b5708fa2dc41b8976b172d1a16bb58c4e8c332aa465085af8b1604fc3a6924111c222142d7961e841b490447088850d0903b606e911f2c09037604086bf01ba35cc3a680ed15ee083412b886a841b020435f80dd171903b604086bf01ba36946b98619198621ac04086bf0ed621c45c681890e9a03b46a5820d045a59ccc598a15908e249637a9296841b02341ee86bd037205340a3820d14821af414b803510fb1254274420d85aa0d5440040ed94960e742c5814129de220c44688852ce6490c447880b114e06ec0ec90e51b9203b4106861b11465a4449285cf065628541b2933c8c33020435f80dd1b4a1dac4388d73171a02341ee874d0d8a1862435d7911ab2200637b8bf48c3306245238a4b1001037604086c501ba339467d8cd90c36186455d9605042e4dfa30cc0810d8a0374672829f19b233ec35e83dd1771095e09d886a81bb020412b80dd0c32359410d874d15ce1b146589241042a23a4475938b0fe6216c21f8417063e21f41e88c3d0276587c0cc826d04d626e230cc08104ae037430c8ad71616346e6168d590dee2f62585c13b0d0e62bc6be46198436037404082570c32337c54a821726fe186c62746198e9a1b141bd861931ea21ae343961e8c331d3410e924127164dfc47488eb0c3222ac42d865325c20c7c37b86f510d5283661098d5152913b61b88429293a59ca12bc0dd0eca290435e829f2ec20f740469363309e0b4c9b589ad1486095c92e835d019e0444506874328aa13b42db8522941b28346b28c3d242234fa12bd76114821d941ee829f26c61af404682d3148626b4c278b0b103e095c218900713fe139a506ca0d1a6259b46164a0d81020f7414f86bd177224ca342c6852555037635e829f172e03741eb8b7b17722d9a06ecb97141a2dec5b38a73166e186c06e45af8d1216ba524d69b15f92836bb0829f0eca020452086bd07ba02349b182d31486253637b8b0e92671bdc5fe40818ed629040408933129a21c468b8a0d0c1a5084a2194b3258e4a6424a89b3149200bc09096bb0cfe52ac9304a4982a629249a24a0d9b6e1d2c5c28d4715e24aec5068d8a9a2f0f7404689bb045e345c14d979c9a2f290435e93d8929b24cc3b3808114821af414f894d170a4c3c5788dc1043632ec68b82150e86165c963961325e626cc475885b0f6210fc0bd96169a2f2e146a3813d0ed65e24a6e874506d24d146c586752b5928c60bd8b3486671d9c52086bd053e5d84a3190072e2e19d4bf3949f006a4db4043833309d2017c1684a0d8c5e569a499cdc11ada24cc5788a0d1b6e1dac4388b85148228c465d8d171b165644311874d2486223cb1786910b99345e5788b8531aa351c93a94c908d628de0909672946336dc3a6924131aa085446f88eb1a8e223c42d843f082e28c46c586230b9a1a4420f4a318ed621c452094db29ae532494c805d092a27d49304933810228343b58871011a0f746b68a410d7a370468d8d8b0c46345c6228a31081a5f3c4a2929d1a8e24cc51b813111f24bb4b1796cf09de1bf433d86e69a2f02043b58a0d10e2346c68b8b851b82056465d8d8b1ada188c04683dd14821af49088d47279a1cd4399892929be211c24a9299147a1bc414b8db905aa0b4cbe9827506b9346e0408a0d0ed621c404683dd14821af430394292f1210344a2929d146e2fb437c96cf1a3614242ba84930a6150a6506876b10e202341ee8a410d7a536ca6494d72532125451e829705a609d49304a0d843628345788cbb170a08546b6924111d6) (ReplayFast.packedGroup 6 0x1b448ec4ae595ca1bbc5389637232e32ba538cb3314de088c5bb4705ad9e2e4c38281590ee6237c4478c4b16ca04c4a648a7096cb47f454e8b6519051c163778705230529c6538813b306157b68dc91c30986474aadcc2d70d4e0b32a98c40f2bd90dbe4e3818306de52ba5c9d519172546162498906a2c302c48b04b93ad9e09ec5c989df1ab254c288ec02101660174b004b93ad9e252c13d898506d6531420a95a502a23c443d2859316df01b44354b6582b21bbc8c28c8f2b723312538cb9314e22cac5b2911d16dd57ce10a959eabdf5f5c23f55ed959a5a92a98c4152a6157ae3b185972f355276a4e94deab8710748c455b9a312085420e8f9d1af956d613b827f071e3e9aad8d4c506d65f3c0a487dcab5f2bcc65f91891711569e13f805d0735492ea62924aab2321ac4d6839aab1f0dac3a2941b30ba09fc4c251bd806246f2ac3c36d10d649a44e6499587d227344ca550b87c6104439e859d0b3605aaa4ec49d092a21aca39c961125119ce3b18597318e52ea2c9c2992a150eaeabd94cb27d25592193d473188904ce099883f02ca4b4c1d58247064e0a3c40c87a90ce6164c3d652b98cee124c2d292b882b35274a8c8158932b2654017816aaac3370435f8dc8a84f0234a8e428b9b7236dc6e086ff248905668c2942702b21af4145894b0aea1264271428b8026615c3a7956130620a2c8a88daa85171dc447487f311c220140ac84c1042e065c8c19483051556066b686bf1ae5558ec108af0aac35274aa4c9df2d9d54eec84894aa84f54eca4e818d87c61044b67827b031a48ac02a9426aa77527400996cf082a09eca98d8312306461410a98570e9e547c09e914b1a9d547e3b8938b11c20d044029681063154760db94a530f5089e1f4840d044e5f3a06fc3e9046e037c70d8201191948be13f814b245d54664a296cea947252ca5196ceaa170b8c1314f119e222582a84c6ef1b892d563d08b54aa031e8411b8958a9cb2e3435f8b84a99f004c64286bf1915530e11b81b8a93b5274b6754b1961e2ef45fe96ad17cd52b6209835523694d4e6228c8523fa252c098989694bb4d4cbc8449b8ec6290435e97592e2e124c24d803502e62972a4ec94b02b2527424c86bd09d20234a5154a58372047c0db54a389321844423989729b6166c2ce97c12c01527e52086bd0e6a5c5c4b04f1185c63c42a4ec0130ed644fcbc486870dde4dd46475493863a26e299bc1fd266d522624c8538a8f325846b08153006a125468c4d618b7a637451e4d5faaf653bc6af4d579aae3582640c74f0e96320276dc1c51db54ffe0e28602a5c3103c018801d13a6269416f81c301cd358e0bb91230bb9316e3a58c5a95632ac430b8d628d531aa4274412f86f204ba8f4d8c7296546f62d0979a9fd3081410085dc9f630dac20692831f6262f49524fb186d61034941948908013ce607082ef1e5d3b1e1b68ec69e5f10b47d84c6d881647a262dc74d0e9e31b20acc0130ed6056462d4f1f86c22ae218ac315062105660ac93fe99e32e3455cc1412aed05660ac8013122b1dac62d441b957233c20acd6cf02b2106c36280131b7224544c1ccbb0e0b321451d8a3f05e21c146e0491580263214bc98a410d7a104c3d08983122a3cba4c1c98315e1106e3628013190a367cb678f1f19760bc451d8a3f170a106691e88eb10b623a4455874f25c2087420c841b2716194c2b2855f269d3c7e0ac86c5002632143a78f1f15e2277c797cc4531322e1278fc6c506aa004c642874f2da231143b8836111c2237c41a883f2cc20fbc52086bd05ae0b3c0428285053225841d3841708ce117c0d385bc8fbb1d0c7f4447388e61f7479784cf1e713c7678e8f1f099a46f2a38c5970c2201b451e94b2a00f401c5f252618e9e626493053598e921e62618c44718691c1620e92450e0a23ca0acc15928e251e4b6782f100261dac6188c85147e28ec91e88df2486277c65d924520aa1c163829358a8fb1b146e05359a47a23ac42d92450a9e519cbbd81e526b105660ac8dc0a8f351c446c547580263212a39d66d170951c6009876b0d8a316aa2ec6ef0e15492e1f4874506d64a0cbe7827704fe05143d2924aa8ab2eb43798c82a8a70aa415f83c8a89f047cc3b544181c25bc2a14c0d306b94f661ab808905ad4f36bd08154a7270b5c1d882d0a703168c980537992c216ea9bbc6f918314db6214845ea6d7255c2fe53539a9659b45c6497588c619944ba8668a68b371499ec6f317e94c3e06880e50b053b5626684c91da942e67e090b9039a444a0bac175086a0f0a609c37f18261be45ce53018ece5f92976d73526010c56b358314a58b3c847f9819121dd4a7630a8da8a52f186cb6548c99192191293ac0d301c6090267fcbf10df2347a5e8cbd10df233fa6cec6c51b3949863788ac0a23f4af4bd64bf38dee1bbc5f950e5a9924e04a6b428b8ee223ac42d88e91156088c9888653271610fc2a080fd03e20c7c1455025841253aa803c6f91a213b6e4ab86049b03181c3c94d619ac2360268dd079078533dec3c916a9347268c1e44cdf819e5cda5ddd8b325492ee612b803496171d0c4b089ec948f0f140d283cc942b10cc21a80e6932f00844cb4a0d94b23b3a4d1c3690766060408f8394924b095c4d1486b82a24de2403c6110d0a16f42dd849714791a16308859b12c2))) (q (ReplayFast.packedGroup 6 0x236cc84857c95673c948e984cb23852a365598a8c96c7186c8e04b338e7611fa0c6c86b0729052e0a5818c9657426c7ec87652f412a6e54d91b696131d4c94a4af599b62d046698ce7157a316410b9593027a59fa577ccf319f5037e20883e522be1e84bff98b90576037a0a5c14b24050fce2b08d2682970fcc182814a8f8714a495a414b88220f943cf945929a21cdc1ca8a9d029649c41f28189082227e413d82bd055602d48ed8f21231e454c7d4832901ea1f0ca184aed82624b9256acd1d28be11a2546cd651b62188c5464ab3ae8a2acc5464a6f94de312a564c393072a016c9354a8ba38a456434a91e094df33145378dcd07ca2a2c9384a9d834e55a254dcf21098e46fa545c41107ca534439b8395029651643cf818913f25a3c15e82ab058609dc05a918f2706454c7908fa9274e5af48bf4a6f998a373457c879f07ce4bdcaae836f191e5e046bc4a57a512517a515c6d30f092776b46876e93835dd4333499b811a15d42724983a9fa1e944f645158a2a14747de428ba6de02d42bc866881bb615cb6780dd128a0a2c625836112961d3c0ac935b13062e3c0a08d4e9307312c6dc8159204618441b0874f26b604c43b788e10d0635c446a47b9a336584a381c59712f91c0630e81b885170374a8c828a88331644981428b85161bbc46c428bad9e106489f860d0e9e05643b788df107e238441a836120464b6c13281311252170c4a58a57093e0a2a193c40f2c620c9c51e4419ad9e44fc3a7918302b21dbc470883525b604c446f883f06c2284417888051296625c48a915122b6520c20c466f881e0c9a20dc41713e90c9e1bb82e3080e2b343e8428b92c21cf45c582e3050a5434c914245842a465a107cba72af62eaa06ed85701ba083c0ac8af9171e570c6e7420f81ba3312099d90518362b2a06ed16d0dde03745c9828a81bb1bbc193866f048a2f4c122813301ba083c377841b174605643a7876d11be20fc470883506c24b6c50881312afa1bcc584896b08322f92122c1590e9e1db44708835048a1bbc60e8a9125b5091609981590e9e1db4475885b11c220d43b583f722da083c3778245227e165c3a1840f02b21dacb3b92db04ca04c48b0902724d255f4047823f14e243cc22299090daa0d04c298763062256e412f89dc848b305c930964c841f63dc099c133041e09146328a9d18de63545954245ad9e260c1078c4b02660914632969b153909160ac820f0ee6238441a8c4b02662b2496d420f82b21c045c98c5b0eda23844428245041e04cc62b8c6718e21c0c54d959316591c0e33893d1256d1c06122813318e2319c596870124222a2a122c66f048a04cc3b583f702ae64147f942458266083c0ac87031a622b2c0b282450d3e0b0416582c7056a2f4c1bd82f130561ee40c1818529f22704094802f01c25f7a3dcd029206a40bc773831d214a03d440a93248e0b511c4c047038266083c3b583f7159609146984701b1aa2cb2107c20f30ad1b7e19782a2841f083c36f86ef15a51b7e107916d02661b7c698874f2d9e105413d8b67027a0854a8f46df841e48f447088350dbe5d3461646df841e04cc698420f841e19be8b68b930dde0a2a10fd7df0811083e36f858b041e2a54982866f15e1083e3b583f722da0564599816502b2083c10f9040841f5e041078185138207d41648d2e8dbf45b40998acb247a237c41f8165184252d46a9469fa0be06144e48a2b03ea16ae8048f4903224452122c20f14565e0210fc183030a53e44e08d5d025200bc018812b01c2038cbef987f0e2e1b7a107d781030a271c0fa92c48267615cb67821f02b21c14655813315aa083c9a9421f8dde2b52107d16d04f6105462d876d11ce22ec38191810d3e1bbc1078a6f0de22b043088499048a04c40a8928317e629c4a8f420fab4a060c3b688e90fe6083c53885aa841f059426087b9205204c47ce8195042a083c10f803d129e240234fc6710e0212dc34f47038ce21c0c4cd4ad595aa528c6554ad584f62e0c57741338e0a316c0ac876d11c220d457a813315da4cf2099cc5b0eda237c0998b6318562d9456a4aed8e0a316c0ac876d11c220d457a8cb702b21c1462d876d11c220d457a8d6904f61bbc5c0958715d92fcea6f827b298a2fcc15a8b8b971625825f9d4df09d225841598b8b85c6579257acb8b1b6a2bd4ac18c4b198209ec5f94c418ed6641a099c6ef14962bb40998c409ad31bbc6b44d718b1216f24f9c311063248dc4f94133a6ea04cc8fe4cc182b235c457a9587198132ae65596ce996f1bbc65b5197966e088c5bd4cab8e0a05643b586d519560fdc8ec4cb9896a470a655c98330ad29c65389637232e32aa4c1c27b13062e0e3779831198a2e3cae595109307260c577c15917062bbc65c8d6b2b0f08542d5c5ab1f3954fe39e9586844f0dac11354cd89c25b72970c02925c14936a62924ca92f1b44a3145cd8ea61732872d57121c921662078858a8df1e7ca665439821e50e27b3c0951ecd409e2cd949693c704744f14fdd863a4cca0dfc069037d3f661b48fd893fb026c4fe4caf8eb63f72021c0432a7d320e265946e8fdb00fc3f64b658e9e6262055c1eb01552036ab8880c93d361044f44a938652409a4fad83b13e9274eb7e89d28267011c41f8361142204ca382cb930e0a055c3b583f71fe62a443778a929667) (q (ReplayFast.packedGroup 6 0x42c0c695cd27460dbc94189df05860f045e1436f8822014479f801117560d6c08384690f12032ca8583e70b7a1d141b48997320d004694194c5132a1044028851d04ee0dbc00882d52b4e552479f87452a16063449e844f06d61ab4a35493d8cf600c4208874521360da44cb8a07077e117c23087a1251263421b7d5a7014211d40c6401186b60a9413b84110a3a569c49e899500a23cfc3a28a7b06de53140c68031092e00441b58a9d8ed2281a008cf3f08221d147c88d71072a16e446d80111579113e16a890907f60cec3d0844e94f7014479f82a514df59cc2148a6994b20f0a4cac9952505295e31e829d159e489a4cad7cf08221474ad380512a9224f4a628277031a11d4a8586d50e8a0e2c352946a927b104428e80510f3e1e0439b83950b724ad214ec29d15cd1476941805104f65314a858ba329be15f478a451594f62abc0538a6889130c349b8444f9956117a1e7caef19e906364e6818c853b1584561414b8c2214da028c3e300a24a0a06fca8d23ad014606f83e30822014415d82a9058609ec40b829d2a56608cb91865101a2034c08584690f1214e40a583cf10e21c6c8ba8fc32452482c90d8ccb24610f3e20886b51f2261841ca9217080d052e20880df05760f8c14e982308d254ac085827b102e014432887890a720b0cb9180d301a20aa40a588710e3645d4914920b243648c428a8cb68297037c14e952b08220f8c11c82bb304611a466f878905865c8c22f810b029609ec40b8675079e1bb41ff86010782245456a43c1951a649a14ec0df04f6205c0a5829d12450b66050850113290a7620882bb07c6457c53782c3053a21c47e182d90afa1284914920b0a3a122216cc2c314de0a74438841105760f8c8af808900a20b64c9484a708ea14d43c48a9d2f9d0b662c280d90aaa19544ca429d88220aec1f1915f01120144a628995053a15f42508dce853b1954866842d05b1037e1e080df07c610442278a57127a3b1c16b829d0da9295e1f180df04fe09ec328892307c62a6a227c3e32506037c1f1827f04f6194422789228ca3129c01881552f9d113e937827b01be052c33a83cf2e920f8c227824309422a6c5e1444f84f609fc06f814b0cea10441e083e318561d1452b857d08d2626c53997cf279a055439a80310242129c4eb91290ca218f460e43c187c64a0c1f1844f320e037ca6282bd054a0d6c0a583c1089a2b141188c6fa19a1ad2562c23d03e63b3a1e0c2bd054a052c06f844f07820d4c1ad83e31856626c55e8ac5048635c446d4ac5b1362af45628c6e957b245455e4c6f857a236a60ecacf21712b1661f9623141651aa23dc47b0d261a548e2447ba29e1a448ac444f857a5c8a1e0c2bd054a0f8c06f959b08f62b1214ec79f2e92305a06fccdb245e0f8c0a584110782037c16a844f18de5314119822d132a00c414e83fb246e0cf46b4429da19a0a74a35850501cd113e20883e304ee113cc278cd6889f1e7cacd97491211037e1e0922f07c6052c20882a501be113c11b822d089a33041c59079183a158ca62899507ca236c48a8c58889f037c15283c107c632340dc838b1dea113c60e94f91d9d307660e8cd790e2335a77ac3e30822118c9df951c9ae316042aa86b481bf09ec06f89228f8703dc9cb40df8296037c208922f078253144ca83e507c62aca1f2c57d2c4619521e0c27b245e052c20882bd0f861b541e083e5046608b4a628995219a19542508f14878310441f182bd22be1f0c36a827b04ee48bc0a5857d187e0f04a118233132a433432a47c388220f8c15e915f055609ec91781890f3e1f0c1f392f713f2118411694c5016a2654018987b25a2330478a84a12c4a49e431f81199ae22cac78e8f371dea3cec7658f191dce3d1c077831d02313cde26591be9e3b468c7a19059242a42cc913831d1f32046278ad26f1245373e8e791bf098646da667cd271aa250ac6d74903a37e240c79043e587ca4db46374bc3922a333c37c8bc29b6b4e543744a0d925628326b8c82123ad35a637486eb01420c3a1f3c41107ce1e7c2344d5da22a3d240c7905e99e73c348a084cb227533a602e84a699bb49549d24cc1a5fa3302665c51d196f1a6c6654bf3996e3c52595cf1522d2132c8b84a6f87ca2fcc938414b87c6052c53797231656476266dc3e3250529be21c837b029629ba595c1591b990f3e1e78b2a99835fd40da4c5baa3a118a537cc5b14dd052e0a581591982335e1f191d8927f426c49f92172ce5334e018802102a9330662d814a996f458c263916899570344070823c98df0f94a8e991698cb1d14a62836b152d316e3b58b930da9052e21c814a985710441b78369159119de33b86b5275e11fa60ec7652779268e25f830524610c0e18196f288f710441b48765078a10c41b4876513450f062088745037206dc70d8469322e0e2c1e0847b283644a2595c4110e8a2caa56acb412172208666b882119ba33a2484c2d5067611823e1c79f0822037c917857d15aa1e0406c85510e6a1ccc4ca87c308fd11ce239890888df11bc2368ef51e8254547a3446f9e6e3cf4778846f2a29305ec5f846097e70b0ca2c4be58aa619925e9cd7b1b2e188c6e84babaa56023c0a8839a84731e8411c4ab39e3a2aca5d3d36f314e02d25d1c6110822542c4be85bd092e0524a9f816a9707091c7ee97d09703) (ReplayFast.packedGroup 6 0x484a6c840303ee626c54d8abc9dd34a0c13f94c504ee2584be7886b00da336e1b594e31b2531964ed8c9918b2107467e4ac395861bd45784bab8c1e53a25d1c6f518bd295e36a88da93ab47d479584cb23d5181626390e88233531430281192d9d1946072942882330464302c36b29c5175e5d58f2a87cb042418c4119a50609fc6c9836b072a0f940aa81250242275c0188ac904ee066c11f86052db253642019335019e448c61f842b263a175ca95989b023118160cd928304fe0f94328836b072a2b240aa8121047e53640678c3f2a56626c9378abc8baf3fa451c451593b633e2244c497240e64221f2d28304ee09fc0c6867b006225840cd874507ca0dacbe7873f09120e6c0678cdf082218242484489806219ec4b084890c1214249ff8491268e1912244c031030608fc31e841101c2038c98e8c3f0912626c3ae8acf0e36195452b8514891300c40c1989b157a01b452b43e583364a0c13b827f031a00c41b583e5073657640678411085b20346c943e583364a0c13b827f06d65f3c1f195b10e8a25840c6867b0e7e1d7c36a8871266a08fc16a8dcf07ca236c55e442b81c2033c1ae4411839253621f1d7cb27e2100a1b7d9091b25066e66d836f128a5b3c1b7922f0022023420883e30e8a53141b58945044e4a0cbe78033006219ec215842929ea59cc5328ba305d610b428498630912175c0cd8ee90f1213ac85784908baf53d41758429277e4f2c3c480e70dce156c248442da24a52140db442ba98a0dbc113867b006648bc008808d07c63eec2eb842b18ca14243b486d1257213ac8578edb1c361bb44ea946a88570dbc00885d707c64a0ca6282272f9e2514917808d08223cdca8e842d085608cc4e785050912364a2ebd4c506de089c33d803307c65f3c9178011011a493450e8f150a12175c79e83ff0c0a1edc37344898926122279bc36b080653e489281b68baf0dac20894c5044e358c019924d266a0f8cbe792830802100c17585d7057a645c23382331e6e2de22ebc011245e00cc50e8031011a0f8c16a8f3b0bae55ac2484f1586de0dac0088411298a089c6b1803107c65f3c9418945245e07242038403066e3c5424982d90911363e4a28d92983f307c6c74f3d8cf6177c3768db508ea4c3c2724f3b80220d4c15e897125b13ba623082a507850dbe1b78cdb99b609ec1218d929d9f07bc8504be98aea364a5edcbdb17d22ec45ff875b24b135de37b8c8486df0f8c1b797ce9a371cec39b975c931718f44c54ba3857a0aac68d845e927f138c16184e4889f19ec6b4927f0e350dbe1b7844f127d2a5e3998caa90fb0aac8ec46778da6566a227c3e306de113c66d838b00221d1478a8499108e1cd439c92f105565c522efc5010dd9113e1b78cdb071610441f1844f159210447ec85a32019155e2ab86ea889f336c13d80112842364a1f3d7050bfd0dbe43e94c519b60e2c13b827f08221d14227836f02aa049409085df07ce1da433b8a97257a101c37286030c0a1e24c51926c891344a44d884890a650f9e66d827707c60044208879f07ce1b4c23089092512563420345df99b609fc1b78155024253141c5827b0022104433b8d77254a048409289d727ae177a4c5ccf523ad177e3688f4d0bbe138a33bc44f07c6037a2efc08b219a533206fc63d01bd0dbe22794c519b60e2c13b827b07c6004420887452a160524ac884950bbe3eeca6b87690e7e19ec1b745df82921044a628cdb04ee0f8cac880110da21254a85827f07c62e8c27484e301160aa49878676889f21f4a628cdb071609dc13d827f07c600442088a1d249a3ba40aa8ac9243a04842038ecf1aee0cdc20b8fbb0bbe1af4227808b13161a74c0485dc8bbf548409081311b26275c2ef4f399a8e55ec6c54f378a0e18e22efcc392a4e4924b3886fd0c26177c39986e709de332c37b8ff11b153cbe69386f51b7d34ae37a8d2a9e3b12346a84ee999b609fca628277143a0f8c00884110292564424a8ee929ae1e24936928925023eda78accdb1deb09ec6c94ee987c6004420881492b221254a214dcf9e4a43cc0c790409b272f2c7a24d77885a3b3a43eccdb298a21f44d6812107c6104413b827f031a0af415d80110e8a13a427584a90a5211247674ab19562364c30a8d769b372ac46d44d8993fe282c3734d718dee36fa685d7251b1121f666d82bd057609fc008803110fa055233bc0310f4a1ad433b95ef0aaa14042c14cf59a5a52dc6cd86151afd335e6b496ce99972ff45f38bd527122f82660c6f715e132de30a8d0a995736d4b67439baa56023c027839a983b03d43f6401187c60044aac8c1d07c6641a615c8db0d593076926801097872bc42458aca8157045c0554baba3ea13448f24aef8ec6055450e811f0bbd2b567f28191031e3f2a562c6751209265e2be84a1132d2416482923b00692abeaea98d094f719d4b8349df8062129a4cbc4730d59265678c91a30996467249ecf59314a3de2356c91519f100461f180108a3b603c774436f86de10443a2825f2a963cbc3e8436f86d61044b5f8f390fa10db68fc98952f8908e639e859b10d60e62028c9610b7d00460288f3f082200445d580cb06b6041ca8584690f1216f40a4823900660db40b5423980a23cfc208801117560d6c08384690f12032ca85823907ce16f40a48ba30b76034c22f98930106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb044c2819b01060fac1f48515058e0b0415a8043071a0e2411c80451e5d09be10a8fd08473066c04183eb07d2145416382c1056a0e241c68043008a0544ad294c50f4a083c2c9902b2dcd083e11c8b6e808b0544ad294c50f4a183406e8287205621ac5ac84971b25010e1c683890e8a0dec0218f2f008633e41f18d3b0d1e144c307926f008a2becb7382f1292a197c32b831900aa1ef490b96151e622fcc123831d051e206443b8813214a11bc7994045850e5482021c6bd01ba0a1c6c980dd050e276c69d860f0f2649bc2ae865f0086015458f40438a26037414389db07c634ec09890a9041e485ca6c81dd008601147c2803d1d95083e06e8287003a00dc20881dd0087083c5f9826f28ca131c7da8043226909be7868f1900863b2a107c77311be20fc473887311c2221426c84d71786585449e8f310a5a0bec3e787d3041e2054417874f214a09bc869836706960e9a28ac08307d20fac0cd8abd01060fac0cd85d70a2a10344a24119823229d24a2c6d50e8a251456a857d11b633e256ac7a30e8a50ba4a2c7a313b650bc4a245d78336020c1f4823f07d6145443886d50e8a44547a4840d06d6175c80481912f71268e06e89a28a2b066c04183eb07d2145455ec2bf0f4610341b58985009e023c06794d90242033c0e493df242d147656a851d1db125162be88da8a2b10344a2851501060fac0cd87a317021ab24cbc7a33211251604183eb0a2a265c0cd87a30e8a10343c989450a5230aa4a2c90d0d59175e3d189971a764b543568473187e1f44a6c451581060fac0cd87a307d21d1416382c10a2a2514a62840d06d626147638d3b047e2af4a4a97f7050e319418c80dd0bae015481d86df14262bbc9378af4957b1e8c3a28945047e261469d840d06d61e4c96a8c650bae5e2c36f9883124634ec93745d787c6100c795904521ee04840e4818f187e175c55e4c659a76105c63284030242072461f926e928b1e8c20699088a2b020c16082c703360fac2be89450942145466780dd1a7b0a1c6c94945928a364c04182c10afa0b1c1f5819b0f461d14143898501ba33e493785b90f2534ee6698ce89a6b014c0474083881a020a685cd9f18ff1bdc5f34c6983ea3cb25f5d915047619a25f1c67d089d2f4ebe9835c96b305449bc4b3393a249ca558cbeb1c35286e93a945e93cb58ec29b444f889e0c3a4a2c4151b25181677c860521cd1e6631784908dbf0394af845a18b425a52352cd532772353a2e9c73d166516ce01e8f8a87830344069871a810734f463494c50106089c018836b03360f0430785b30ba610440c385a50bfa1a9436f86552a311b7ea018c2708011a960448235036d174e0cd808306d6531411380311a7a0f042d98c690c1e5f3c01989450dbe1d1407080e322464c7476d8fb10caa19ec8c294e90a6e634437e84770d4a475c0cd91d90ba61e6448a8cfc8f3351f45e945d392462f4c3628c85248a32ea2d9d4511ac610421e0cd3d18d25314041822700665f3c94192d7128a0dac36f819b0b66279407080cf01c6448c98e8edb1f62195479b808d05760b0c15483c12db21c6a1e0c6fd0cf65f3c09885d30e6a1d1c23f84810b0a07341e089da8ba75f3c098836b0e8a1cfc35b858923ae208467a895d18721b0c2e991a71f860bfc5f145d390422b6c69687990ba52796018836b0822182c2d285fd0c8a03942ad86551f6125765588d9a91071db447088851abe354a2e9c76d0e2a23844ae8ada8b6753143a280830dbe5f3c1138033143a00c41b58a1b1a7a31a409892d7128a066c69a87330ebe5ca424085d3102e02240ce8d630bba536420886133116571c4f28c7f01ba2d642d98883110a490c4538da71e36193263fc2eb0bbd174e0cd80830dbe2514a62822718d234d4be78033143a34f4018836b1ac6104430585fd0ba606dcae8904d0f891e666ce86c30d8a342a0e6cd3b0b66220c9218799039a370a3ccc7990f2e5b1c654861729c231fa69dcd4116b234ec30b8d549a7b31a4a628083044e00c44a2836b0dbe066c16c84ff1f6203842084d35a98a5f3c0198a1d06d61d14ae793850baa44a489194d931161e4a651cd431a6a5bb469e4bd1994664a25e2cbd10dea1bdc5e24ca3b0b6481426491fe98d3363c0414b599a822d646518d5531da31a279bcf3703ee547278ac6f51a4d27c6c16831092cb36646a9931319251b7e13f953885a70b5c36f82d2889f027c06b844e927f27c44b2439581ba5b9a1b7c7890f01070e3d1836e8107066c041839503860dac94197cf04fe485c78a8403224607dc1b594e3127d3bd66c58d4725762e12660c6f717aa2f84a6e8bfc996733045434bffaac237420e6c6f717fd070e941827f072a5f3c0aa819b1e2a070c13d931d047e0734bdc90ee97d3085c10a8cb2839b08fc8778fa9213e07348cb4ae9aac62bea1cac083250609dc13f8395298a0e6a49fcbe90ccd0e6e4b0949c872b4a0c13f82770106066c1b5839502925314435896100da1254a6b8411019e038c2c1893e82332ba410e8aaa8107066c08c839b019e020c78a81190736020c065928304ee06344b0806d1de93c561b597cf242e5362774c1651af5046608c819b06d64a0cbe7827f1dd21e74c5b81550242536420180cf01c6448c0fb866731061992774c36b2f9e0f8c941827f03363ba40aa8cd319d2) (ReplayFast.packedGroup 6 0x221420697cf1fb204c4092812113ae330479c40058086004c1b485290e8a0e5ca62840d25065f3c11382770262051422787652ca20a7cb378b9324961e9455f8005082e1aec37e92492f2e220a227c52900860e5cbe78131250609dca628227081a004c1b48745089e0e1c33d8a6512161db446f92431106364c16c865531a21bf41e085550f2e02d49398a8c889f14a402183972f9e05149418277081a53144ab96cf1b26113c16c94a72c5a1abe2ad98d08d5b1574958465f963e14c232bc7f70381164e37b8bae88df29c423781688a530f4402145159b26122620694c502a2122443544d7842a0752237c94d043a31fa203c6f5193d0fa637a86f71791083e5f4820f04462df21cdcda1190e370c65e8b871b1a185cc764399a00a3b621c6cbdf1a190e2637a86f717690e1eb5f819b0fa10a3e78190e1222e434c88290fb20ea131c549427b880e07343e8420f95562fa459c41c3893225520cdc0e105de0732021c19b0086037404183eb2a7905a65de86f7197504be37b86bf17e9036e30986fd2c69010e021836b033609ec17384d7050d010e06d804302d2070c0cd808307d210341b58389298a083c4c2861f025e12544d6420f8b326214304836b081a531404183eb03361d141c78149061e1cfc3b494430b2640ac1768295040d070e0b4819b01060fa4206836b0712531406d804307d6083c4c2827704fe0e6c0e1420f86d61034a62874502920544208830f2246073417689610e7e17743b441698336020c1f4840d01b60fac3a2828f041e05a4a9083872a4d05a64c2827f04ee066c04183e9081a0dac1c494c507d61d14303812f02d21e643b4438798721dc461c88eb10b60e1c4a686f7177a2ebcaf98a86841f083ca904389af9653641008402841f1e8c1078c390ee223ac42d83890dee52c45d7438998720e1e77a8af0851f010c1478d9301060dac20683e903360e1a147c745081a020c1f5819b0f4604c406d952118721dc4107828e870f15d41a5921729b2100c20380cf01c6448c4d086668697017402a8906851f330447088851e71083e96a8d9282ab448cc4594d881b7066c04183eb01b60374a9e40db82aa09ec02186d10106036c15682b32a6611ba06dc15504f6036c20a83991a36010a103c401039a10da0aac1551b25073620081fd080d055604183e90e8a19d41b580db130a09fca628277120a283415f840d00861b440cd83eb02aa15d427541558f4608fc96a884f0c7a2b3cbdc911281b7010c041834b01b60fac1c78389071a073441382c502a907360cd8745093218441c385310a72508c280820f102d036e041834b058a0e3c06d882702ab11bc6c940db80860d2c043808307d2055401487450cea4f343b18735242e1fe415982c501160e3c36883eb0336275c0e6855d09ba15d435a8c6f047e18f437e8207051e02d420b80db248e34b4bed8bda81b708fc50b9115218e036a0e6c74501060fa433a80430696021c9e68735242e275c0aa80290e8e0acc045838d07121b440cd83eb0a2a120435a8c6f0dfa0a3c90b81310806448c20b93650cce073492389648a2b1d1404183e90cea010c1a58087279a1cd490b89d70ec60b14045838f051e04c405a89070a6618f42778ccb151a5f6a107c20f10d50e1e2ba87a3285d0d2e041838d07120e3c02183e907d6066c3a294c5070e01741a5859319a6145425485750a524f8a2c9c49510d50d2e33a834a8a2b010c36884ea872b1bdc5ea43879e9a010a06dcda301b632fa021c19b0086020c1f5838710e21b544d1438781060e541c382bf13090e1e04183eb00860e542c989850cae020c1c38277008614541f58745298a197c2508cb52afa2a7232fd4c50c1e15c429098d12b6a1cccac7465794ae1ab22ebc6d508e5164e04183eb0d5a020c1f5804307c50e5604183eb008614541f4819b0e8a0e3c1c4838d072a013c94380f1011e032c06786ad0b2634ec2db95a5061e199c39f87690c5e10422c9c6d517a10e56041838d07120e3c1f5804307d20e5491b86d50d5a243469d805d2b4a236c2c994092669164e2908be30dd90e560418389071e0fac02186d503360b441ca943d060e135e1a89530872b020c1f580430daa0e3c168838d07d2066c96e839487c71b5448643958daa1ab44868d3b00ba56945f18bd30222236a021c08300860afc4c2819b01060fac1f48043058a0afc1f195d9071a0c641ca43e3abb20f8c237c41506310f8e1f18984885b0bec5fd43e3abb2013c1c4838d011e033ca6c92170fa2048421642398ab6191a107c675053263fa021c23904f62614021815101060e2411c827b082a56941f194c50f4a164c107894a87c70a3c11c434b853240aa147c36b298a19d413d8287291a0b9c1ab8acd219908e604183eb04725482021c08307d608e4021898504f65482021c08307d60fa40218239051e33e211cc51504720d2c3068083298a56d44c2434b83360d2c28a823901060fac4ed804307d21d1420689852b1e09ec3b18a0d11b649541b3c84f196508e61a5804301060fac0cd89db01ba236c9bd838f25ba08e4156952d0d6908e6041838f033603741a5804304721d141c481510b6e052433a873f05a20a6435789d10dcd0d2e041819b07d6276c021890c851f34ec48642398336020c1f480431a760fac48689da808b02cc01a40438106)) (q (ReplayFast.packedGroup 6 0x90a299c5750c1e1264c6b94df26a219a42fa936f0a65090e121951113d2090c6278c65192527a6121893291931bdc5d242438dde00144648c3104864df44708835189627a4564985730364b6c0988d4f0c224df447088350e9236ac5e394b306aa0fbc6bc861b2eca577420b96e49593090c62588c926fa238441a94ad178d27a61218b8e9193090cbab4723a75a2b24ad1471d8a06624442c87390e451a0e173948b32220d644e74243800a090a335c5030b32508424c93a313ae07fc464458785ce601438e8586848731bc4f4866b04864df446f92430d06319461a8c3d275a2dbcbf54683a6fa238437b8c310c2220d43a48ba517c2408c1b092db0d0604c446a94b30b222f62637c66b0486164c621d37d11be490c3a48c7518fa4eb430b86fd0f36105c8f749e98cd6090c9be88e91156238444b888513d2310c5568c65a3f6408a556cb23186a30845568c3c8cd719ac618850318ca1ce4c484c65a6fa237c9218749294e184c3cd8b6f0e2927a65968c070e3e319a335cc310cd619d461d859918c919ae618860b26fa237c92187490d761ce4335867b0cfa275ca5386130f36105c632859326fa237c30588e1106a1bdc4008ba52606102c0e389e9101a0164b6d4c658b26310e9be88e1106a1bdc4d18ba4955b55ecab281cb2995090e6188aad0c1e4a2c5c3824306aa52b40ab81331c1638541608286987758b4a5386fd2f552ab661882430dee30c4307937d11c220d45d78ba5155a268a388c2e702c21c441034b5d8c362d72618c005186130e6245844698632f2437a88d904ca4dd462f4b2f80b62c06a02815295c713bcad14a6586ee299246cc00512962c0457188d887a30f44abe4ae392962b8c580c7d31b252b8e002894b0dea34a437a8ae300261d249be86f711c2201441a888506e22cbc5804c2ba91635141434b2f97922cbc5e28bf382820e1434592f4965f4b74a5580a30376523c6814b01928e2cbc580948b050e105c1a087b493db19d44f64be98cea525a5f2c841106a1a1cb3b4ae3800a1bd45718c1918be1a1c9ba4ae38dea2e8c3a7876f11d6216c47a8d93128e03745d18c9d202a5dea43bcc3b15c62ddcac18c78905721dc4154bdf9b26104c1aa965c97b72ff4b428c92979f00145e4cb591889259611b83ef0f4202344b24bc795f22e3cac18c8e928f364c4a3894a978716f412b85bb196a054a2d0c7410b41299633e902a8cf319e453245df8cf6177a036c59b00d92eee39e8bba93c7019c4f14bb5800a4ff2037c05500dd06fe02381be972703ec92d402380aa008a248c60109211c8e391858693fb040c4fe48f58dea34a23e9c2e7305e23d43e9801d0042187c285873b033652aa285d8913222142a5c3c74323652e06173948d159a43346da4b6f882e1bf48f74b598dea306259cc73d2951180604e80a10c010e361c686f7178d2bd64e8936a95df0dc4621840295ab2f943344ac98dfa607a55fd551310d2af614b902a95570f748ec47698ece1da254ec7a107ae102c2304a758c1a1e8420584292ce6119411898b31252095caa34a698f420f5c214948694cb0dccc734a578b2e52cc12b930102a528760bc869c942f05e40d949cd83aa2f140a089cc853b0a748e74a0d89b619824edcc31184127369bb8ba48e3f050438f91490ed926b609892de93472f54c0d8b0e930b1e84332845f040a191a4b2cc5b15621e4433249578a06624249ed387286124163c8831891eb60bc02c92dc91bb06e40da81f5030d1aee281962d31a20f042aa8bee8a53352c69884b519a104e61238fdd027113fe83b95e085d30ba463644ab8f42360222cc1ef08b11226067972c881b0604255989a87d74e140b543d186d2429c33e886a870f26c427542d98c22625cab3896084ff033cb7d4277af52372c33442278cea1aea0cdcacd039105ae93e94488293259c33440838dea340a021cda1170e087465e4005800a020c0218d5907a25b64a904145867e1aea041c93d028a0faca6292832f9e09dc13f8a1d0086505449e81450ebe0dac1f592832f9e05244828082829324f41f58145209214a430893192842165c0a4878b00da559c0b54145927a010c3b083eb250609fc13b836b2d1e5f3c20694c50a521d144c28145254a066c1c381210c16268c4ab84ff140e25942fe4145828a24f4021876107d64a0c13f836b2d1e5f3c20694c50a521d14244822705b219ec32a88dd31a20f042aa8ecc8913051449e804307d64a0c20688f4828b010c49e83eb250609dc1b5968f2f9e14a4244893d0ec20da46ac83eb0a5205240a797c7052e0514482943e93471d1413b827f12ae19fc4e6873e930b010cbc6893d8086356449e496599be5f64766495585ce09ea4a2c3412cb124f60029520920b0aac3c143918196023a041c08306d24a0c1e48391159114a62948cda91eb1d841b48ac907920aacb9048839e3a349a430cf631f9e3d423ebd409270a19fa002c0051ab2010a3e9d82f00aa4b7214ec29d15751e967bc8f9b1d963e347ac87d71f651e667e28f9b1d963efc7dc88f51f1905163a28151029205123b4ca69080514565e78cfe89bf00d42848860889f1bdc580439789be16ea002d6cf000a14a4be7928304ee14520a2c791028a19fc01a873f0b6e5fa20a2c4972b9e052c58f9476800b001402180130a525b3c6c9877311c2) (q (ReplayFast.packedGroup 6 0x14961eb8f450a4a021c15b82a916de2f7a292c12b1e8a0f5c2248a75056213a424e8a3702a51126306892926a21cd42ce849d178e51e2095c12b02ae0f5c612812b8e863d14095808b0cee0f5c7658d590a4a0abc5288449078529be1eb8a6e8a4b04ac21483d708be1494b394ecb87ae1844651835505763d626acc743010e3e9c14b862d0b79328e95183e6984b04cc7f9412b87ae29bc09583551e8a19dc1eb82b1054a476489680132eee36fa316c7351ab104ae214812a87cf1e24aad412b87ae117c233812b1a6e0f0c52c81f507ce037a095c3d71e8a04ac61291ad231e40f40f68157207a3c841ce97ed1fe618b408a9552984b0f5c22f8ca31e8a309420983d70536117c765874319ba13aa0b6d1b123263c948e191dd1f5a41047fa831f0a9607c40b64ecb855648ac9448980984b0f5c22f8c25194707ccb394c2587ae117c233812b31420a5c76582d705364a244c0823d021e522433b82ab15b72364797412b87ae119c22f84c114b241e40fa818102560f9c31e8f6323ae46b48c78f21213e3fcc0f88acf184a03d418f8095007604fc4808adb0a8e15046514f6387ae119c22f81f5030204ac83c85bc9eb3236453f4f4d805e00741414f45a5ee3d061eb821b320d20860099248879f18f418283cf1042477a79ec6172049073e0e79073039e3da47ea4b5d8c2e2d7279dcd0f2bad3ce6a6d90e50b32007c79bd27d13e13cce30595569e3b532c971957a8627290c1894f1b8aaa6342299c5750c1e635c29999151ac6191a786d8b30fa224a277ac60d02913b6e3b098e4817b205cbd480bc9db3015cae84ecf8ea253aa766c4ef24652d7e10a8b5e92a30dc44a884029d970a0c4da96a89d8f274429a4dcb8cf648044aa4cbf8eca32fa05ec0bd0371369e173948b0882105c47e93729b434b040ed4d9db09662aa6cdcfe10f1216bc2cc96a693cb27942be4d8f88e2320a6c6cd0f204d35d66ba879a99b70dcc66d450586aa548223fc505092a11fa6c0ca5907cd358e06984fd0ae22fba6b0d89706962dba6afc7610e82356639c873d25e13516369899e9a37122c68d4d438b32529c66f92630a453506a0984a50b7d34ee1ba811f199d34b600e82570e7a5f1a451ccd9182233ec4518b3e9a4f0dc4a4547578b161d5c3944d1b8ea212d430d929a9a070f04a1943f39b5e0fcc67c49f184be27c267fc40f12a9336e13a97e08cbf184432f814a83ff529cb16951713ae337c0ff8c2699a7529c28186ae999f0a7cb434ccb83964cb2660c05b05053236a428c8d0c7e06d265fd687023e5f1a63fc3732ed931be2bb84e4957b0dc455e430b8e8616649f387430b3249a41b8898284f34ed4625418d84f21054185818c98cb02cc68c4c31810a30c2621c01b005a129cbf44c318166053424f80608ba725843a180350796125c28085d2861718442ef84970a020c2c29b4c2b8c1e5efc9fa80e697b710a47eb4b21813e2c825e3c02f06e60a5cbe34b6f908e63f4c4b4b3992c2358252ec053094d268e141825328011abe35786e6931b140401a49339f5261ac79049159e4a24f47d644938a02124c33d97289127167cb8c483184a60b32406d7cb0bb107ae0f58ecf201d07ae0f381eb207d1b1632a86e905da00d2342c4fd139d1a0626d85ba8beb1664ab887430816536ca5389d70956148c0e39263020a2032097c005025d126e240868c848718443428d60825f20c4362891504861afc52080dd18621dacbc98b390bea224c4c68361025e103c17389e90bbe0994b3b8833107e284424d8bff14860de4388449b85e20d8420e9411123e4b34ba1883703c21bf4190854f01f20584525934e825f04bc499894d2d921bdc5f08a8709362f64340868714b9263612188311482037461897910dee26345d248939062090c52080dd1862533c37b898d175d17d659c88310d8a245412180dd1862140c38e94db16de224c2fa812f28d61bf4a7092cd11ee09ac41a89a296df30c412180dd0e3a164a59cc8310d7e290412180dd1862330c37b8bbd131b103c17389e90e22177c4c64a5d8b2258624fed0270b32187c9348454931b0de452148938dee1c745d24831848603746188831131a224c811826513d224ca449c243106226343a782430ede237c41f836114221bdc475885b24860374618902304ca27a44a68bbd12e6224a4f4c40f05ce0a1c96e85df013602cc4d589d30dbe27f24c6cb23189e1d3c3b788eb10b6237c92188c905e2303c4c8898d11274154bbd94e120d2567a418cc931862090c6038b2d18aa03749be88e111d620d442d859311260504207937d18ce1c74621883118e9224e1c0838506be09946154831826255f46388b39125119ae96e8c2b016626aa06dd4e101b641522b6c2e7040d148e2cc88932561090e00297931862090c362815913d2290448a856d10621d0c3088499284219ac54682e70bbe297433a86830e7a1cdc1bc89ab0b8202cc29192dc94bb1afcbc88c8b1b4a36445c68d7306c24dfca3f81cb2b1120c6618824302b227a452088310cea0b9c34185df06f226ac0598a4325b920c635f8a5c8adb104c17884390a26192430787a1170e54042ba879302ae04cc70883551c1203f41a788310ad927a64f48bdb189d27a64f4824295930bb413d49e9a5e6238437b8687106a2e94b3b8bae8beb56645cb4243800a) (ReplayFast.packedGroup 6 0xbacc0396730852004c180912329e625c419a85f117de02ec4a382a505760af48ab8ab31e4a47848e180711f590cd6a4294bd0c790c0600983d72ce610a48ee82bd056223641e18335290908ce0b683d7081659cc214861304660a9415e83c31a6e52142fe878908c60e5c1ba42338c260f5cc039673085208cc0f9886903120dd400988d90a260cd4a4281c92b52007415882af2ba244c47d6830112290cd60b683d704360cd21bac371085259cc43497130c2605b41eb821b300e4bdc67a8a7f066b182c0ba89568467184c1ad816d07ae102c10d94f505d6601c21484630f1205d4373842f17de251a0bac7390e6617f4276416d87ae086ca7a98072ce610a497b84390dca1b7419a87890f4217e40b6823308ba0dd41e9823307ae0dc4c289673085205d21e9c39d05620abca90801311b247848d890f31e4a1aec0f893ab01e652144268dcf269a41021bac39d235e477c89790f103c60cac212884926c2206c0b1915505620abc8ee8f2300264e4401e9778846705b4b39837130a20f5c00294f505d610a422f8375297a04ac1198b7909fa251a0b6d67306e2614419a87a10bf20f5c00294f505d6601c21492f707a6117c76c83752b5252f415582a9025608cc5bc84fd0a0e18fc0b6801314fd0dd619a87a10f121e1ca7a86e506e20bacb3994852b5a17ec283837504662de21e9c3d706e26144b398429054a05d61e983c302ea521428389d8866b10a420583d708c659cc230837130a207cc4ec85070c7e5214ad48335055e06d21eac32b0a9e4eac3ca870c87a710a420583710ed22f6a1c9c1150031063664d941281b72cfc6ac891319da036c67c812f002633ec9be86f711c2237c5e08d57248633440c68ce507264d6498586fd0c2624d4b1a8ce10c463364207837112aa55f21c9c0db19f204bc37b8bc106d224d20c6c0db19f204bc67d801326fa237c92186f7178224d40c68369882e349a0c6c0db19f24d6498586fd0c26185cb1a8ce081b733ec6768d5f126e33941e98abb1226168464b8b3f01b63044974813b1246214ca7b89350e3a490c39098f919c1036e59f85a1192e161c4898ced13c2036c62b893512460da41ea841522f606341c945a19226161c30895571245161e48983d3157633ec49b8ce519a22cfc10b813d1e3a33842c38f331245161e59f8cd107a62aec49b8ce51abe33b464b858718224ba46ab88548b0f0f4c55d893719ca2cfc10b8cd119f604f478e8ce1122633b449a858712450f4e59f893719ca357c6768cfb13c2228c6088011192e087406d8c5706d224d449194ed07a6336433d85a081b724dc672821d19da33ecc76959f0c2e214c49a86f519c2490c06d8ccc914724dc6728d5f19da0dec48d8cd11146410c64b821d1aae541248dc93719ca33b467d891b18ae4bdc64b9551126a248c66c83711b4d246e49b8ce519f6246c64b9699043a04c47e894c90c2e338248dcced0f3e246c37a84133212333249bc9370f3a1d04a4a89229deb059496989111086184c42b94ff0cc9357e4918cfb1dea315c20e8d5e9deb105c676891b1a4e24d2765c755074e5e8c9754ec386c21074a7b4d8184464bba6afc41728de325a6a1c835110a350a6acc0051821355e442883517e5350e1c087272d4134ee1ef966e95df59f45774d2d8b96417a64dc59d0e723f7c24f86c498cb1b3c493439180360e42612c06b013215149ab4c1f863a058a5efc5db0bba167c9464bcd8f224f02122d197042e09146584acf99762e1410e8d9e9547017c54c4a9d99ea04bc4c5c98b1aae35ba1f4c3e9200d11ae23584c509a63bf254cc253000a0a0a4abc60b12ae1aea53ad4ab0e766242537c3ef29cd294647088df112e490c3914a378ece191a3f2d641214512e63f288670b96152c25c82dc93bf347c62e841d1935262e6ab8c1e8cef2bac54c841d1545174e5148ad08a4b00c46a0446ba1f2133477d440d9f8e57821e7c01d13bd0ef67af93da839f3b0c0e784cb1e9d0dd60fa8d8080c30184b6c898b06ea34ec2354375adb20ef2030c06106ea641c03081570ec21e043c48d2d1a1e054c4d9933a86eb0dd41dec98b1fe65324acb43758ec2357c3c087890b7a309214ec2c905860c620f5c6111b2501860f5829f320e5c84030812b05560adc14f829d02ae343cb5983751a1e5acca6b815686eb15f498f87d3079d0a7611f857d258a0a72030c29f320e5c8414f99070ec21d0414b82b1055601840ab992b00aa25840a9828706e9018661282ab056e0a5c30883bd18ca01821dec297093e2584a0941eb853e641cb9081eb02ae2f347f941eb83d604ac6c9829712c200dc2cc863d0b3a0a7c36a8761056e0e74308849f0a4a01543c0878b0a722544b4b8c3f13ca10341de83ff01d22b3c791903f26aa4282292c49f1fbd07ae6c9829f0daa1d84b5382ab05620adc14b812b047e363433f8d432826149437281eb0296015432f41eb8c7a0e7424f85d30226047c090989b03d62b3c7919191225e006481f452586e21d8413d878b0f011126375842f8aaa1c6a1bac37525850e5e00991d880c3018468c412b94de0e5c0958f4502ae10a41eb842f00262a7415891d8885f19dcacb83d71fe50e5e1eb812b0f423d143a1860d08921494316825702a600bc08f83c3085e10c477a844d14a20e5c51b82ce94a30b3451bcb871981)))) (q (q (ReplayFast.packedGroup 6 0x31fa4bac07118991c3e38793288d3f062434f42d985b2504a234c97508d12bd602a8ba68517015414542e981ae0ba20aac79102a918063008af4911b19d45f146bb8d762232031c0630e4e5d9a2d8c58d2b1616c25dcd83f29652e461c282650d75114e01e8453183d2706009937c93633fe415e92dc928f31ec6d4841d195915b638f8d3e88c32854693445f881e15b2214c3d7053e45e211ec3551642104c97b967329ea10a41eb82df08c2117c91587a1020207cc11e894701663d044d889c1320227d24e0c08d19190a8624c94210aea537c15092090b324ce49b789c083a340248d38f491f8647e40e89114968f2e343608b8483a3074476e4b439bde3a8c2638e9a9147004c4aa8b431b8e04fc4514b438026354259fd10921fe131c7834ac98b76170c39e859b159228f255fd54d03b52aee28988d8955b1d746324a8ba152166430f8a0313ad15264e78a1501b9151e2a485470a9e484a2a4d20f0a92487a4edcf7b1eea172c7aa44f197222dcc2788b4e9327121c08d44ff86e213fa4a1ca152d4523fe3c987310801224e0368bb88f2f1d14adb46ada8e23632299c763128657aa228c005180d058686681608543536c29941378bf648fa038c071026e303c62282a1185a089c610924111c22214b298c1911d222ac59187970902224c61e913f0d5a1142449cc45054230b41138c2124822384442925f01b62c8c3cb848100e2594c60c8575256244fa038cc45054230b41138c21248223844429653183204bc47488ab112e30d44ed8c390902036c89f8071187a183c2ba89930a6104de62282a1185a089c610924111c222144498c3d29de04bc1ce88e91156237c447874d0b1626445918c1b026e313c30d927b2eca52e483185cf065615340f688fe912731141508c2d044e308492088e1110a224c92f8c1091270a8461682271842311492088e1110a594c60c9501152a564c59142a1988a0a8461e8893155a036c5458c492caa31141508c3d11262ab406d822718422a2c624866d11c21bd460c860f0aea225c44288df0e962aec61a89db0b1a12043d6835f227e14c4277947b03761bdca558ba49577531c89c4aad844e3084245877311c2221437a86ef13b6453460c4a8b988a44e45f4812e91270dd462242a1854244fc4498c4514a301ec0974893988a3124b2a88e91156238444b8885044e1bd460c86490ed644fc62787a30dee2e9420788930902276c2cf8cd30e5a4b52449c2270c92224c55642a1988a04bc00986f50ee630641508481227e23a44558227184219d46278a31112630d2518c58d14a10a861138c45025e004c3b988e1110a1bd460c89db227e167c33a8c3b189d089e6228b59227e28c4113806d054128c65458c3d188a04bc55f9797185a28c461a8013093e1db44708897157602cc4644abb8296264e27792330c46313a150cc45025e28c461a8a8b187a2afc616979700260a846248993182212d43b688df111e173462749938c2215d4c4b84e5011a0492150c993188a04bc4d98a8b187a2afcbcb8a31186a19d458582a10eca30b4009876d189e5dac46f4227988a04bc0098a8b187a264c55f97970eda237c9218a31186a30b424c8497093e2aec33a8b0b0eca0a841138c4f0dfa5b8255dcc11002630b43b58c490daa5cca545cc45025e28c461a801316461dcc47488ab00e230b46279551316a2a52038c64916465cec10e8071181d28d6b0080b52c72197a518c8c90e3a44fa501c0552a8d27860a08b2893bb055c70846a18e96277435049cd806600841414955b02e31324a2c0f505b600f49d049378c26176248cc1f728b521be20e95f68fdf183c46c47e3805200bc5184619a2a6246454544f5aeaa13d2288c6190c790b762f085108397130c29f82dd0b961fbc437941e822f045c0e587e327d124d600e8379295602d2491c56101b519062f08640923703e49e4438b8716280a451caf10d7e2bea42fc7c110be009a092c15702a604942dd486590ca228a489c00502a5228e3e4906c90fb1784aea48699c2a1e4a429c4171a7521262148460903f004cb3847c590664b6a3cbd2ab303230b2122c2452f711da648180da85630b1c158804c8e1b16340a093f88d77087442d880b088a2514a0b45f18b321824036825713e9168651a91270dd5161e1e092570629137e0e384de88bb085c78e44258276560c10b8da0882b148432080c52812128465a95cd29910f4e548812f2b2d0a56182833d246e36d2040c5530101096e14a825b040d0f0e19d8408872f007c8f14375802604ba19ad1051e06132c8874301992208ce0978c8482eb178431e40bb8daa02ea0b6c1572f7a29e47f940bb90e23fd203dc371081610a4c28800507ae05b4038807b02561d9ca2884ec80e30dc40b683d7043653d417582ed300e59cc214807108be119c05d8175128e004c11986e710fa207a119c94700260f5c22f97a903e6082400286fd085e0f04613823d2e26242c3b788df248608cc1ba876f11c220140dd851506020cd21bac9b50a350cd64e68b470c362d0a180d3a3151908ce8e891cb1f561e5c28c8d2882eb10a41eb807108be601c23380bb25ee29fa05dc16d07ae0dc4c28821b29ea0bacc0380bb0dce1ccc0ba84ed12f61f140808bee817710bc1e08bee80e3601c97b952104660d6c0b683d708160dc4c28821b29ea) (q (ReplayFast.packedGroup 6 0x1a748dc467f88e655443a185970ece240c1b8817b09fe083c1f59613214e49f4b3382bf047e171415c82c110e22b948868f0721fe442460e90e288e713fc008955102f60dc448187670b2e1d0c85383eb30f2103c2cb85c10f1211ca27fc17b04fa0dc433f802909fd19fe4c2861106e255443ee9567122655f2239c3d706aa21220bdd55102f610a648198f682f711cc214817b2afa083c33f8611047e236408c857d07e6443a33fc59702f616f2239c20f0daa11cc2cb817b282511ce207837102f655f410789030ece165c3a186a70c3e236406d90a7223e19fc23980212e6a33741f281c92ce6046423546a786e2240c3b387430fae429a239c37112061d9c3a190a70fae0dc485389030ece103c2cb874308e60f94010867e8d3b03cc3f6417b82f6526227fc5970e864e044c1417b9162083c48194d702f62634308911c82f705ec489420faaa2083ca59859704ae00149c08152841f083c1b889030ece103c2cb87430f12184430493190efa62ac853938509fe19fe33f816b003e27c227fc7670d4e1a743f1936709fd263646c97ee930b240c4a5495d8142263248cc6e931761bb21f2d5d907ca023a481c371116922de07a831d2522307a45ac919120622d4abe90a70cf619f453d8767081e165c3a194bb282652cc3c4949902f62574ab788d9006a127411f857d2af20464c4e8871116d25765038a412ae60ae415e91d892af213c5614919943a429a481c7670b2e502c853867b081e240c9c0891892074e04481491986aa55cc5214903916a1d9c20785970e8655bc1e583d706aa48ac05780591946170245bc3f3222122d68539381111a165c02e805b12fa2b6c107d4430f1236b208cc20f023122c6002889182ae16e452b479f87a617da331c46712320f9a2fbce0b0f2509563b191bc83370954129819b254d16c62e28b6b0c362dd22d1c5c3009e04922c9c5f704ae551c2de43f181a24e3a053c3f1014d02f62cb80bd2f3514be25380590631037e37a8c84817b168c018801d1a81029e00280a7188a44e405380bd000a311205ec0050f3e1e04aca80a70e661cdc5ac86831191029e3cf955d0f02029c05e80df0a5e164c93386d301b634c46b6848b0cda0d843a385b10dee356c37a8bd91e6634222c9c9af017914be06f852f0f3e5674933955d25ee319c36980db190a319433140df8a5e1e7c3c087352aba537ca6b80de8a5f14bc05e879f24ce557436980db2ff235b2297d2f71122164c3cf955d11224bdc6388c93017a19b424092670d7a1e043a387332b3a1b4c29780db04ca319434688b1116e2c24c4f8c8f0dfa5232297c8b52aae14bc91548b586aa1e7ca73841324ce1b4c3c087352b3a4bdc2509409182e4a1c08385bd32260c62448c361017a19b424080a70f3e499c35e87810e8e1cccace955d25ee1bdc1c08839106622d434682650f5a1b4c448841306aa555c4f9922b13f2644a448cd932d9e2f644ab859117c11bc661d8cb4817b56746e4879f2aba56743c08747017a1bc46d28d7317ea186ca739309290d1bc637b8db6817b02f4306874123cd02f6ace8d4b0de2029c3cf87812b3a557497b8891261a35cc6459345088602f457b4891ab7a1d0420984ab19162fa46c840bd817a1e7caae92f7046e2ac43c087332b3a499c986860f12ae2f0416489848de30014ace8c48817b08dc3cf92672aba4bdc332879107ce0b2462d40a791221e7c3c08737026252bcace8c4911225674b13959d1122352c448959d02621e7c3c08737295e3124448959d014e2e3409d8af6814f2244ace8b8d02621e7c3c087350b7e2244ace89292aba53244ae863d28261ccc69086f11b8a2abcc888bf5017a029a448c79f2aba26bc7dd8cd911221e0409892670e6a34c449494130afa240c16188272456364a4d7c79f24ce1b4c454d7f901b52246454814111222e5a454c8910f3e1e0439b8131295e313a448c8910b521e7c3c08737026252bc099879f24ce530c164840b236922463cf87810e6e04c4a57889111521e7caae8c2c915322443cf955d2b75224644881410f3e499c36980db16f6346c5c24891935e1e7c3c08737026252bcaae92f7187a186c4488a9502ca32548eb48918c36162c4d7879f0f0204c43a3926719224ea42e78417112222a43278209166132460af81b3036a0824a7583a1056e454a4d7d2f7192226bc0a08b2c935f26bc97b8c66935f1e7c3c0873502624bdca649413125216fc39987372b3a557431e8b2d135e317c54686f1191e2abc07280d321462e040538bae99234bdc3cf87810e6e04c4a578c0693c327846024c8d921a036a63fc8db01b51b0636080da81835d2c0604c7b846a15e4bfe4b758c2a2dd2574d4cf02ca560238bcae9000a255409d94e517291b86370871698cb322c25a8c7098af165cc634c4da1b2436c2e5901c9763017c5da4bad975a04bc5d84c3b805e00a440383ce8a4b5324c59852503911c167af870480c31dac55083df00c130e6665973a87ef00141fb4c27a41a172c82b4c198e423046009876e824b04942e140c1871e03025f7cd0f2d652cfea598789263111ae2358b3e97d355d496d4be38e9e5c42382c1f30e09246e0f1891a8fc700743f1445d827a117250bc3e1142d11fe2cd847e97b755c46cd4bc18c1e358a55ec67d15790e2e03d96828247048c1c54ba787ba) (ReplayFast.packedGroup 6 0x4d64239440783ae101c13288d8880f20d444b837f0e4e101c2f7c095013217ac510451b9412001404a88050126146c4c845e991b2075a299c5331389161e4d49677131114ce0eb8a3f14a2295228dd48f12a510a60b5812a841f055c3a1916a83af07640eb897283b31bdc51f41d78b0e28cc28d81d71442103c28d8a5f175610a20ebca5f0f3a254c3a080950132024c0eb820f0dea103c3c9860d140251ec2c6889d112a202c10a948f03b224b45768990841f083c29941d794be083c0eb89b7081e2eaa0ebc095012617bc44e880b03ae076410a8131081e297c04a8093175617a4490948f25ca25fa2f7c095013251ec20785e994be1e743a08793175618344f3458792a6083c28d8a5f012a02640498587145a272ca41821d10062254965858d0b2217a45078a1f0c2650322c3c0950132161ca4188032596528428d8a248b0f083c4e245338dea26f228dc50713ee1bd451f450f85ce52aca4585f3082e3f3437545078e3a295227cc13f1d8513c68d590eb08764632251d0bf21121a6c85643b18d363d92081c09101ce0e7404a80971a4a42344c080ff02060ecc1d88eee88e7291437a89fa88531bd44f54411911a6242203c6f513ed0e6e50685ac841f029c52f41cf800a26420d9c2e710b229d499b86ea833f51fc91a81bb09de29d20b9c4ad10f1055600d9554829f017422a4129813e028406b80d9284902ae02187b92afa584c0148597015615ac290812909f26322094d613008602ac29087b92afa165cc6486370fa223c2055c16b00861ee4abe80ab025218dc3e8840f258e01b404d8a388253010cb09852b2afa165cc6440ab8086103c30687430a6a494402187b9258e584c014840f26363e5ca4280ab013e035406b942c8157010c036819a808702ac014816b081e165c021881d02525ad42ee85db03f21cdc0a794510c7e53620a7c16b0156010c40e80290bba4134943823f03521da2094c0290156010c943961325da08fc0d4931f01b5010e0558131005205ac02183f70356053c094961329ae055446c80db058224320aac39b1a563cd40aa861719522dcc63b9699186d05566308407039e3f42094c04302d602ac1fb8147033e00a420787430b725ad4251873727c617740b5840f28a218dc2084043815600a40b580432d665ad423c8f2f31220372021d0ef015604a4014816b0b2e584c0aa94d701b605cc0d98043039f1bd45a78c9f043a34520d9d4d7029e584c098802902d604bc46c8b1d04ca0e144199243036615f428d41b393be34446868d1f2fd631720b9ca9b033a17742ed85f90a1e1cdca5540aba9765324014816b025255f40b980ab005252ec65a94c9039205ac2078597039e1752055c0e32e6a57542ee81772f9605540fa83f712da3f6c87690f11ee241ac05590ea82e755f4094816b081e05cc10181f9041e06cc0aa90ee841f0fdc9f281b082e700a4a648597297632d40b5840f039205cc2ed81cf8e6e53620b9d4c92afa05ac9b4928d048200a4a5d8cb503925ebc2cb85bd0bde184c094840f286a05cc252805f11b2243c39d94d882e711e437380dd02e606940e78b4118b2326467e98ed19cd073e06e8335039e63ec021417392da13c45a08b4f16fa15848e34129825205cc827882700521da20b9c16b2b0a5e2c067840f07ee067c0b9961329ae1f449468979080505ce0b583f7033e561406980290b2e5acc2b584792afe617a094c02902d6103c2cb957d02e60fdca6494bb02521bc4067978b251a07242ea8737080505ceabe8827005205ac0b98701297505ce413823f02e6055430280da82e708fc413809b196a50249bd8059214615ac01a80cf2f1611e40bf8ed101b62754b2b867731225f0c5534155823204bc53841298fca52ea014c16b0e8650840b98155093a083caf58533005e00a40948ac51295083e107816b085204bc2394429800a083c0b9942102d636fc46c8265179210a49ba80de88ff4e3418c4473a8423cba214d29918ba2b04b32813b1691083e0b9816b0b2e1d7cb9e878923d1055600294bb02e6083c02d8153023e10a40b59443254205542ee4429800a10a4a5d820f014e099409884728853083c41e8429057e0b04274442991d6584c05394bb02e6083c02d8153023e04841cb84292542510c3c4816b0ce6103c331954f12121d1ca5586bd0ede54f2214c355085111ce1c28974885352ec0b9820f0576016ca21878902d6584ca10823f2e7a0fdc0028153023e626c561420fa8861e24b9e942115b505cec7b8173013a028453a417382e6535ca1085970852083c5314429811a05ccb0994212976294c23f944309ca40ecaa28ff882e7165cc759421092a63dc21484730c1a18242dc820f02e617748c39275250105ce0b9948513a229d227fc71b0dcd083e33e820e885311cc21498f728421e24537861d089a3fe2214c42908e763dc24a859731d65084a598147111a11cc8728035013e2462239d8f7092a5084207874305ca51b437689190a0e3ce43b1858688531e2480c420f85ca24620cdc035135651a20bdc19b006905ae21480b989fe55440bd820f06e2240c3b385970e8611cc853927d02d60facb339613047e19fc00298791b1a170430f869d057654acaec82c328a60aa406880d3021602e4a42851b0dc225b430c8b4a8d3b171436a823f10e243cc79291c3239a))) (q (ReplayFast.packedGroup 6 0x100231bc7430e8a055a194c15710d1058e0b183290c6e1d0c3a087450bd623844ba86e51a9518de0b18db68653004c0978db682c71cb40b197d31b6a57fc19486db2a46004c91b8ea50e861d045ff80132c1e1cb4be9878d0f0e1c6ca79855901c618e4adf8d8b1b3e28c431b46db8e5a058cbe98db50db61b74760986f055a3a2236dc72d02c61cac39786af0ba90ca6395872f0d7e0ca476094f30ba90ca635f8e890d7e0ab4c3743038d363a8a0b1c74502b20c1476086db06060cb472287010e3e04bc1ce8e890dea1bbc625826b055a0f5c1628e5b1bde0ca40b188190f9a231c6ff83070fa91c7e6dc86ff1b811c06a848db68db71d0c0ac83051d821b6c35246e59aae2e3236dc1591cd21b6c6dc874518960564744812f2d360f7457c46e19c8a0ae474446a7b03a036a350c741197a321c4378dc28d3b3a0c346c4cb1cfd19feb569643232919e610a95932b82567a339c005025519ae1b880908bdb107477a439987323b542f642b1857a0ac22b6cc3d0ada2dda331c2b51d0918fe1bb99308c6f04bc6408770850700ac00d82828c57001403840978cda025a30ed225245a178c85d4605970a01c438f8d468a5f5a7c29745f9825e1dac0388301170a2d9457845f397924dd406fc0df18b917be5cd955f173917b67fd8ed309aa3ffa2d8c5b116d62d745b445eb801a5e122f4c40f1f3e49d45bc8241081a10d4201458787c24d8a2a1c1e3063e246c40880c88a671d0c93e8bb1198216fa001c003281d146e001962a8a1b000c3d741bf800606fa283c0030c5513fe0018b9289e3000c4f144df80064cba25bc003120112ce00185428687000c1a143ed80060fb2251c0032ba511ce001954288ab000c88d444180061f62214c0030f51101e00187de8193000c06443ff800621d21eac00326ad0efe00187aa8773000c47243b180064d3a1bec55b3125074676881af15f5026e04d81d0866f127c4b0432f87820c142178555018a6202175c6df31250a4e37a8b44850b59b469c4207800a30520eccbe10dee362a0ebc6ef1b29073e09f8d42839758f428641bd8f0e1e3c23293fa823f544c1c7974a820704344ce40ed9dd20c02061c005085102d6acb801307a5026619b809f134203b204bc419106502561979237040d024e17384df29550246a4582e7082e1104c564019b212055a007c4b3096e3362001c1d700062384278800d80261dca001c005001a000c52a81d7003209940078091138230441b88a0f0e9a22d450f40918032099400681d711b22954299843913d1006600c883503ae04bc2c34019800620d40eb89c1182248e44cc400f8132025444b947b001a000c52a85330872075c2f48507145a27044f4400d800a00344b9899104d628fa006c1d9000620d40eb895b2cee0dfc60c895e8007073c0018407001a1bdc37a8962801b25ac37c89ee8007101c0eb837b0a3620d452a8093012e000c1329677001a127c24c89a3153217cc2b580131f2a0b047c7400d8a3620d40018265070a04c41bf8727080e187c00640038a36184452a8407106a000c24f96db001e140c006c897012a0264006400f8c2220d424f96db112e025404c814b00aa187c006c5ef0dee17ac4b440038a3601b404888350a36075c2398611080e239c45d8897100a22cc52a86d7012a026404982eb0e4a1c9c1b0810305da25840018d190be6120424c801308aa00347a8837d0d1a3e0c7ad8a210dc60ffc2f68f8907aa3e02006c6110122295408182ed1a32258404a8099037a149c7e9837d20f5000e0488a5508e6040c176803512c20d8400680c3012a02640988121023e0e144eb828526de2c7c05a8817287a4c74069800320e20a4c7799095031e0062001c11f02421d0c52a81d7001e000c04a86e30dca149cbd085f30eca28dc0098a4b0772128c0e583b1216e406c8588ef70b96320a0e5c7210e4a072c35143b98a6602541dc83bf20d6426421d90908397003404a84a320164204776908520ce063c0e543b18d363bc48379013119a424a142c09114aa0bb401a8121147a1d0c299843903ae1dac04a80931ece3d8437186e507ee3dbc58597a114960ee41d88f5c82070d84392809109fe17e40818d25024200d414285f28bf3295404880950132025c84786ed02420c3a081ca55012213f42f98285006a048405a931d0812034408145f38bf2075a27fc3610e4a18440eb809109fe17cc2938d19050a17e609789a88be7026404b912106fa3fb227fc093012e3dfc1be8f50850b075c0098a55012200bc532867d0cf21b141428a4b0dfa1a82175c51b14aa02441758961157a13c60eb812f147d0bae28d8835070208460989412837b024452a82ed006a149c27882eb0e8614cc0eb80992ba20ffc09381bd042217cc00989ed09fe1ccc1e682b5234247cc21d910c89ff034c27f8a5489e314cc04a8099213a57441ff821109e117ce299843903ae1dac048812f07ee253c9ea9483145d11ce39e835f070204c481392691355101e299851b11d6216c41a8a5501220b9c20385df0cd62954207871d0c2214cc0eb82e70872026404b8265070a0dfc098835f2956522c0e68417087e10f41a08ff9316652142e085270dd645f481881b30dfa0f740c588211271101e52a88350a36075c46f92430122101c46c82652d560dfc1af94ab2916071c20b89410dfa) (q (ReplayFast.packedGroup 6 0x1a943d384c10bd61284b4f88e10a2614ac4e688851bfe0bc422384f5118d07d63968f1b0dcd05f634a8dc681ef383c34a8e0681b3036427482c11d09036674282c101b62d0c74c80db0197134c6f540958e8611d429084a880ff025418186bd00fe1cb4395874103f9025604a82af055a377a04ac0d9058e39fc06c82c700fe036c2658e8300fe036c26380d9058e01cc04a80cb305227fc7e4851301ee24f473e852b1bed03de0c481f502f9036675c807f01b6133474f409580fe036c3a1874505e202544e682bb2d3e0af40ff409585e2025407b80d8845b00fc01e8e3a81ef03dc065807f01b61e343c7878704520b1cc1489ff045a54b2114c1af276607fe5a181fb83f608a46f241fb898a13346f141af9bfe37e42668dd281ef0b2415782c50e561cb435b807f0e8221c474440d981b203dc1628e8281ef036403f80db1bd23a742668eb3058e3a0a06cc07f01b60364c3280d900fe036c163833081b30b1473f82c5059201fc06d84c91d11025606c80a305e201fc07b81af012a036c3c687431d3a133c26a8e9503f6379204ac6bd00fe036c396872b0e82025474a84d303fe37920d7c0f71d4603dc1638e7e81ef01fc06d80f7099a131c2658eaf065a032c03f878d0f1e1e1c08881af058e0d74c1489ff045b588c1188468835f025474d40f7835e03dc6f782c51d1106be051807f01b61e343a184c5099206bc74b8de903f712841e7985900a63b1a0d7c07f01b6131435e8e99012b044419680cb00fe1cb4395878f0f0e1d0c25098590a420bbc373809513fe54b4b1189cf0462118c156871881b301fc06d872d0e561d0406c81af0d7a13340fd81ff855e07f635b887083f7376c17c8dd8835f06bc17c8e69058e397a0d7ce45058e38e206cce3d05f23982065c07f0e861e34621893f01b201fc3a1878d1886290406580db0f1e55bc2c082bd0576607203fd5ff00fd052675f8e5915263a8203fc14900fd0646395873127860f1207bc2c70592377a03fc7410e861d1403f80f71d0a0b140d7819102ae06de05a8e1283231e343c787870e861d147198def03220ca20d7ceb90e822bec00993fb06aa32ca0becddf1c521e343c787870e861d140c881ae81ef01fc396872b021a03dc74481f502fa06dc3478e7f0d6e1ac415282af0aaa156471c8ddf1d0616cc74041b781ee01fc744878d0f1e1e1c3a087430e8a06da0bec17d01cd07d6395873103ee07d41e38356836f1c5c0d7c1570bed03de03f82ad0e82115c1fb810d0e561cc4825932b0799025607180d301ca1cb46c4407f811a01fc07180d301ca1cb43a092d9070e27fc50586e72fde056475c407f81ee1cb4395873100fe2b8404a81af085651145e993bb277a03720d7c09500fe02343c687871f4208bc9db8959040606dc15c88d8812b01fc57080f70f0e1d0404a8fa1045e256479740958e621e3c21594450c7101fe03f8fa1035e0254396872f1b265b3c0ff8a8c835f01fc04a86451d6d01fe395807f07ba4aa203fc0cf01c202340c484c1012a1e3439781af055a0ae403f8987287608140fe85ff0a0a08140fe84c11c6238846f68ebd1cb2390c71280f3273200f412387bf0f821f1c9aa87f71026227c1cf83a3045a04bc13993e92b1101fe0c481fb012a01fa116c6870d9501fe398878f22461cc43c78e911bda3964721803d048e100c03f94f90f7e3884998971a83f702543c6872f0c2614140e285fe835f033c07080950f1a1d0439781af131e2de42ff8a9d03f506be0468095284e06ba0fdc7310f1e448c74341af8e621e3c0db81fb080503de04680950f1e1e1c1f780f713b208b4231843112ca06ba07bc3530f1a038c07b896716a903de1f78355011a0624395838b01c60d6c1aa8353012a1e34397863501ee282c4b885fd151a3a1a07bcddf09823a0c3e187c911021efc07b80e31cfe139c169802f27a6061c2898e19269612e4745855b1d0d0b4e3a289b505a518d607180950f1a1cb4395872f0d1e1adc35882a513fe156c48e85fd0a0a37b475e8ea11c863ac42d98eaa835f0fbc1ad835506a610e40c480950f1a1e3c3c3872f13b208b42319893287607f40d785ff0a0a38c46f68e2528322bd46fe45058e822a7225fc78d0f1e1e1c0c8818f0bee4fbc70c43578f1a1e3c3c387410e861d140ab879e86631a346ef40959d0a0254396872b058e0ab435b43039d0a0b1c75c4241860a12fc745417d8e621e3c198971c82c704341204095812a05261638e84812b1d040b1850502c6171439680951d121b841628def007a0524be9817d24ae10bc2ac8eb31d46363c756417d82c6025474482ad1cb61d046e383031d8105263a08305097e3b0204ac74102c657fc1a0872b0e621e3c39788710292025415682b9058a4fecb01925702fa3e840bb91230bb105f63a08dc717fe1d443a2895517f605f43498e3506a309ac6df417d9c8e09ac35040958e82371c398878f012a454c34a8e7e829318d41a88357029257fc39587310e5e1b6c073817d0c765e9450993c707991b6e3a088710e561cbcb0185d505760abc16294f30aa6013231ac74102c654820a4d5ff0e821cbc75c88710db61b94611814906ae0d4431a41498e8221c43c78149065a5aba0a4c78d0f0e49740a446e58e820fdc74246db8e823ae443887310f1e0234b778d1715c2580ca838639933a) (ReplayFast.packedGroup 6 0x1d0c3a28049246e4e4c1ee83b7020a02544518149319a38120a4c7410d0e36fa082c07f004a60540328e771c8a3a4c711803d063e07b42598ec119d61a9c75684c10a7a12da024c0e9056a032c03f802500121e3c18880eb303a03a415a807f00121e3c065831101d6012400a40eb8e8202545fd404980fe1cb473b8e4500923b0419e939481d3032c03f8025002a605400482d70e821b5426086bd00fe39ac71c80e905fa512c3e48881007a01fc73589b9018e0c8418f856724925d7a074c7410daa38e403f8e6b0982512c3e48881007a1d043a289751b7e09ac4dc80c70dea159a065c009004a032c15382ab1d12025414d825101d61cb407482e71b6903ae3a08dbf0f1a1d0c3a289b5205a39f429c888281d31d0412040cb84a20024398878f2669005600a82a71bbd005600480e91bde02543a0807f1bba00946f48dbf14b61d144aa80fd0f1e0b5c6ec80eb2eee09ac18c83112f6a48dc6f39393076e14f46f08dd7063e07b41d840098012041401281af00fe009400a80cb00121a3c3c78eb31d4660740b38e89054e0522024c03d06420bf44dc401580fe00940c898150532032c004868f0e8a06bc7598ea30d6260740b3853f136a0054722803d07b61efc3e0886710263fdc75697b5009239a417a89450dde09c20d7c6d1056a1a7406d4191801204120b3d81d09ce036a0a4c3191c8a5ed401e83db1d5a4f149d840cb8012009403f8e771ce2377473784cb0da2036a024c6e30e250026024868f004a0a7c06584c102ce0a9c0a4807f302a1a3c45f88c310ce1f2403e944b001203644658e3c82cf1a3c02480250196130414f8e8302ce22fc46188670f9239fcc3a80091195059e260868f029103d6260807f302a1d0407a81498d9204bc36340f5915a230c41687c9069a5b1421c818907ed036671f82a71d05032e06d84cd09aa3a72024c0251bd2012406d84c91bc9012635e84eb004b009435e80cb009213a204ac72d0026056414a92928093025406c80491d51036603f8e731c821e3cbda8521063237ec46c80f48093032c2608deb00fe39cc04a8e41007a0f6c3df88671d3e0124012847119c653ec34780d91d7503d63a0842c8197009435e809501b603d40c481670a26032c74c852b035e05246f54167804a1af406d87430942243207ac09500fe009435e874105a221c414f80db0e861d140fd8f0907a603d20a4c07f099a24f473782fb1c7903d670784cd1ba903ae6ec86891bc5036619e842e8093009435e8095046100966f580d90982012404a8eb91c82136c74c80eb004a198c72b4025807a01fc73983db0f7e219c74f846d26c203d4032872b0e5e0c74229802508e60e7475d81130f6e3adc2ea854b30f60f54a0f81671c3d03666f58741012a3ae436a868f1d72036c03f874301b23902082cdef01d30ad46ef40498092025407481050da23912082c04901d603a2011c1a9004503ae260868f00fe3ae46f58e731d3e136c01e80f51d3201f423687bf10ce4cc425d854d1d761aac72b82472bb503a6024868f012a01fc3a180db1c823ae46f580d99ce63a7c2638e99094214ac6fd8e8517060ad472b404981b202540fe80e91d721e1c395809500fe1e343a0872f0daa130450685d50cca01246f58e8f020a390c73a8ea1063e03ac0ee81ed03d2259c7108e2529f2296414d819081d701fc73a80f500fa4d8425b8c250a9a3aac75f8ceb060a03ac733410580fe07c47398e9f01ea0c7c2a584b681d71b5c4a240e981b20254074857d261e130421782f91bd602542be84db00924c3c21784c1020a24bc0758e8f1d760cac15682ef056a3a1a082c1f5129503a604a807f0f1e1d04074831906220414295892f03ea0b4c39580d9060a025403f872f098215bc17c85d51bd6052411680f504e639e20a4c84b246e0ad4954847c81d3144c3c380d9012a1e343c7822911fe633c07484c105f2136c0248deb00fe39cc07a807d0f821f347478ebb063e0bbc72180f50a5a37f40a4892f03ea1c4a17cc07f1bde39dc7228e931d7a3b0407a803d063e0bbe0f8854f096d03a606c809500fe1d042c286d501d204146f78e771c8a3a4c75e8dff1d82019401e831f03e20bec8b242d381b61b545a142ad81d601f43df93611d1e0ab47508e510a9e1152156c0650a9a2a4c1ff81f11cb109ce03f8e6d1cde38dc0128e4a81d701fc07a80eb1be908c603f82d0845b13041828ebb1d3e2a4c72b42298a26036404a807f0e8214ec2b780db0daa08a46f78e771c8a3a4c75e803901de0bec032831f03e223b20fec07f0e5a027c06b8b2119550366398878f2c623ae404a80d900921d0436a84c103fa07fc7208deb1d1e3a7c71780f5063e078c03e84b70f8e15342a2882f1d763aa46778ceb1cc907fe03f8e7283fb01fc7398e9f012a03640fe8049845a378c0248dd883fb0254720897b0cb24c3c28987410daa130406c81fd1bf624bc6f58e991d5203d403e87ed0f7e171442e94410bc24d020fec7410daa130429687cf26c241b46f540d98e823ae426d86d4812b1cb439587411d0a036402f809505820a9c35b81fd1b8e07fc2aa98d11d0a0b0415387410e561cb435b81fd1b8e0c140ffcea530e107f674280d9054e1cac160872d00be1adc04a848100fe1d0c3a281f502b20c147518ead1bde39dc72d8ec12fe6151423880f50d36))))) (q (q (q (ReplayFast.packedGroup 6 0x1d043a1803b1d7202343fc8e851c260acc359871680770064003872d0e561d0401d40398032001c396872b0e8200e4011803b9d7221c435982b31d0900e60118e1f00323aec003872b0e821cbc75c8e9f0bb61ac43488dc7011a2ba4ab14025804a066200cc0191d0a001c01182b31cae3ae4396872b0e823a7c35b817c804b073c3f840239d0a0b2c00340199d0a001c00c8209035a008c0248743000e01cc3a2801306ea35245798c47191204fc0cc87f52d99008e742803d004a3a1437e9247000e006415f81ad0e821d0c3a2801306ea4fec01c803b004606da01dc07f0f1e0c6421c807f0e821d147398dfb063e0bec4778bad150a2d945d04039800e0afc72040258dfa3a149238417000e006415f81ad020e036c943808f2bb2007401b805305960acc01293e1025e00e4361803b1c8201fc0328e6d1c2e38247258483037d019618f80651c9e37cc243886c80cb091cbe88819102613ca01cc07f1bfe39dc7228e5b2c22388a012c00700fe1cac398839d002620a41e640198e861bf43a280190c2600e403c871514f20094032407980ca0064742800700fe2904009808b12ee02340de40658032184c37e80db0092107ca3e40499d0a00f600382cb1d7100ee3a19628807300f474240199d0a001c00c803b007213847098eb91d0a00ec3a180070e821d1405a81a5230d00e674280390e861bf403f8745007a39cc7178eb71d5e03f42a091451a7e30f458d814112922dfc2a19246807b384c01dc0070e861d140d58156803300e43a180070f1a1cac3a2872f01b6006475b8eaf0076451474c8d3f187a014c1e784a730ce00cc2ea8e130c0205042d8403b8e861d147579145099e34fc245856c8033006400340398f1a1e1c3324025811a001a00cc10b00f1005693a979e80132784631400780fe00946f5981500ca005406d81ff00121d043a289750072001c16682d504ca1af43688e8322a638a418e84ff003206249cb803d0f7e524c998809480331d143a0807f325a3a0c032831d1c5213fc74389750032032c21d8e7b040a12fc57d9023153d00663a2874112ea1d0c6638ca11552330c09f874b2c3d001e01c87410e8a25d403f80251bd6605400a81ff00121e3c3c387431cae0c7400c843907ae0fbc232834d0602105c416836126c2206ca25807d000e00ecbe883830eb220cc41f83a92736055c701401983fe009400480151bd600e472b831d0e821d144ba874300924fec1ce8453018e00640658cc719422aa4006813f273d00663c787870e861d1471382c11c66004cc128e032a52047c1788019273a61b471540cb8e821d144ba831d00ca1d0c27f843b0196207c5248d5281971d043c6878715f6088c3348dae818f0e743a08e2d1c7e23341608e1d1d660ecc0098e8d0876331a024c1ff004a002400a8deb0072395c18e807f302a01940c483dd272e1efc3e39361105e0d246bb80c71c5a235c06c80490195036671682f1063a55040f28ea707aa153c75a82fd1c7e618417b8e62818f07fc0128009002a37ac72b831d00fe60540c493970f8e20bc1a487c91102031c06c8541049503661ee807f302a0c740c493970f8e20bc1a48d7700fe605418e8189272e1f1c4178349069a3f44a9240cb80fe605418e8189272e1f1c41780cb0691031e03f80251bd660540ff8009002a395c18e8189272e1f1c417834907ba019427f88d71aee01fc0128deb302a07fc00480151cae0c740c493970f8e20bc1a480cb00931d043a2897500fe00946f5981503fe002400a8e57063a06249cb87c7105e0d241a683dd01b60124132826b05a259246e040498e821d144ba97432046370435f80f4807b1d043a28975063a4e5c3e3882f06920d34003803d264e5d0ca92403980fe00946f59815002a07fc0048741009200e421c83d707de112c18080d905e203a4726831f069a20b49b0807d0076031a074c745063a0d344169361289601f401d86371c0a38347a683a127d6380206cc07f302a1e343c78787069e20b49b0944b00fa00ec0638d010c6e381416080f710d1031e3a1874501b100e6024820900fe00946f59815002a036c0ff800901d20b4435e86d101d600e403e949313721f2472a80c706420c6c44085671cba392467585171ca500e63a2803b007200f470280231be103ae03f981501d6032c18e87410e8a25d43a185eb0dee23844758d471976370441a885b049a567c229971f264d03ae17e8e3481d301241608025002a13ac06d40d982ae381a065c7411ae101263a0874512ea01fc0128deb302a005406d81ff00120b3416a82650d7a1b448a9831d009206249cb87bf0f8e4cc44178349012b35c4811828d0bd64c1c12640498e821d144ba878d0f1e1e1c3a186370bee00eca4986f7158d00566f580251d5e132c74f4009801200943a08745002a01247598955012a03641a8807f004a00243a0801500923acc06582a70f1e1d0c3a280eb062248dc1ee88a313b9032e01280151d05012615a8e82802b01fc00a80090f1a1cc43c787870e8a032c07482b500920bc40829237073a0f5c9c983dd076e100c0a48e771c8a3a4c71182fb03da37fc501870510d214741c941498e821d0c3a2809511461d043a187451b7e5ddc0ab8e04820b0bc415a8741020a0254a90410580fe39dc72282f31cd1012607482b5019601fc00a80090e82) (ReplayFast.packedGroup 6 0x242fc4049a5e62bfa004c1910192182c00495710b3201243d082372ffa577c318863318f601b4403825705d2270a024c0c9001206440978049026a2fc437985f51b7904d60648009026a31cc024819102de053c685416f825e35b20a7d5710c364abc2ae85232d9d04d609780c900121664ab881910c16012409a94b30e0604c424b91fd029e5152004c13500121d3c097877111c220d46a3981b17090026008812f001204d2064c011025e04d40cb80c90013318c00494568193036c0978135032e066cbb4874902de01d430b8361041a1dc4479855f0aca238446f88e90842108c4428897107e22ac50880c90ffa0eac6a3419b83220666307800723cd065e0038191032e18448f341978322184409a876b032e52cc09891fd0601065e0248135025e31cc03a823323fa1dc468588e111d2225c4558b85187235b20c8cd930093004402488d904ca04bc2f94049802201242fc414999122e245b28af28093004409a8149009205bc09797690e920d541f7819703221c7423383e700ea105c79e419782b218120c8c04908260d54ab98ff905ce02c405985df18da14bc072870f09fa1124298416f825e31e45bb91ed1a7d012609781491b3e1844289813501b601240c8816f00e90646024841306aa55cc3b5812f026a0c042cc92f311be490c47088350c224b6c0989027296649a40c8817d13fa35aa0c8d18102fb106c9b9416fa5e623a445588df2486238444b88350e920bc4097876b0c2e532c10693ad0f3603ec2af832b03c62e141808a3b25b60ffc0988c390df652cc8c041678f4203a20a4c0070f42104c09a812f01b62e1c3c984ab0c1e1fbc03a826502921d240b38b532e162d220b3c0070f42104c3c987ef04ca2e1c09a812f2cc6351a0a4cb891a92264c68f4135825e0044622411f8ec21dfa07bc1270bb903d68e18d2d23b903ae1b085ec81970a7c3b2837115dd031e20e8833106a490c42a9055211610fa048c3f5145501d60ec80750122031c3ce8d96818f02440748ab6816b122c06d4075816a01d469c966d16e101d60028091018e04bc006801311c201d446c8265182a02b641a88b30d720dfc098872509364d4203ac0ad00ea289c403407580ea2b7a056c07515be031c0978373005602b40ec40c783b2031c03a8add14462adc4038373015b201c017801f00da0c9c171819b159a625c2924075812200140c4807501b602b406580eb1ac2236413280c716da30ccb49800c81d702b405a969b1a71032e07a80ad00ea366406d800503120244097800d11c220140658b19042a03ac6b08a8f09ae076c0dd80f681d7081c065c07501b600140c48091019603ac6b0829281d702b4065969b16a1032e056812f00ea0034470883501b600140c480912d3604ec1c2826511b2358469c407580ea02b60758d9680ef0a1c20782e713d2591c7d0407596e202d409d8d83015a03d410a961f20fe4e2c3b88b652fe2099418f88e111be23a41b183651576201444787f3032e06640c9829100ea01dc0f681d303821fec3ff87fd0fd20efc42680c902de12b421386291dbd02b65b880b50276032c097800d11c223a440288350dee1ae43f9813504ca09b455d80ad042a329a056c199032601dc0ed81d5015a079c32b87ca820b21b40ed40f7819600146058d830ee223ac42d843f082e4e2ca3382ff1806578c5cf40eb96e203d404880b52f1a3664b648c7481bb03e41d840919b0a001461a8d991b1603ac07a80dd06c22dc404880cb043a107441b86f71b2a2adc13289e917c103d60658ca681d71bbc6c540dd98ea02460ec80dd1b2e024455080da812303746cb837107be02446678d8b290a52ac0eb409181ba365c1ef84c105e2032c6538d8516e208743b08d9906e236440488d95060a1bfc87a823f1f3e49d450d85e903124aa44c091d501123ebc2b0893d1e4d02466cc8d910ea2103c0658ca71b0a2dc41b88d2705ce024421984350b4250b49ae8a8c81bb076400380cb0ed61e8c5b88005292a2adc03886110509032e065807b01ba5ba2074c00731b503760658a691b0a032c03d80dd01d2365206ec0dd0c922a32074c0cb014e365c00688df24863664b4e821b1b210376065876707ae13b206cc1cf114d032e0538d97018f04bc6c540b5800a30d204ac2a1312d01fe2278b4880fb2364132800d11be490c4708897106a01f428a83e9071a1c8c3938591182501f62078d2705ce142c21a8433006250b203cc67d005e0bb41bb863f2a2e5912032c67d005e007c3624039873a04bc01c8cba809304bc6e0403d800a311a01cc39d025e370401c977b10ae238c91e4039873a00e420e80dd0dae48f492288f328ce237c19081e50a9e03e441f870b007721444508407094601a41d240398d1e10743a7876b000a00e4437977b10ae238c421937d0d265c244aa4039800a10743a7803901b61b0c924967129221c2438381e501f20e74097876b147625d41d882fd204500e6002841d073a04bc3a7876b14762e144ba96c900721dbca4888e111be082441a883f007500e61b0841d0e9e00f434987090e0e5c2497388410432082c41a8038807b1b0c06d841d2a6a23dc47c88fd106a210c42d843f04120854002803b8ed625d457892db17c602344d64039adaa0ec2011c0f903ca0ec200cc0fd0442194a003c02300720064003872d0e56)) (q (ReplayFast.packedGroup 6 0x135a113c7b9049505ce056822702e655c4125800504865b3a125c59911b25aac0028b01125105ce00286f7044e04bc00688e1106a02b4464817311b209941c286f514fa04ec03f417380ea009c06d8513025e0034377824d04962c140b98b10849b2a240b98a8084971bbc00688e102761ae410d8ca502e62efa10dc00d11d6216c47088050026086a0b9c8df111e490c47088972dc2188c0b9832b2615090e6c680270b3222245454227815a1bdc002839514ce04bc00688e100262c3c6ab85ee8437462410a821b088902b61218395025e5d5c056820d11b105ce2c885cd25fe05cc919420d82522af440340ad8dee08340028265025e00344708013049602b4113424b825e5d5c00282831e9a0dc45e5824b14f60a7c3b2867506162ff45469502849704bc1ee80130ed6009caa880db10021b5465c8bd8841b00140978265001a238412186f717362c0c10686b8848704bc00688e1110a20d43158bf3129909068b088d8846f2f4406d4231804e364a116c7a3023108a68f782e70dd60d64342417d8b225a441d688f70376225c5718a7482b3085409d8abe802b36e46a3816b1ada088406d817d1b6e12d43388159002a36fc38f92b6802b36dc0b592f7159e0c1438f990f2216005490f417d881e252c0b58d6d02b2367c0028c4502fa4bdc65d8dc1321e2b3c114807517b62bc45c2813b2d96229c4578835172108a66cf8591262a367c3a986d9159e53020bec16b1ada103c1b88dbf001a05f403a94a91b8105f66df800d11be490c6cf816b1ada0dc42cc815129ae127c0be951082b3088406d816b1ada05646db84b51296103c5d586d510e20c1438f922082b305ac6b6840f06e21d944a58bab1b7e37040ac800d11be08a4bcc80748453103c5d58dbf02ce32ecc238599306a067c9e78af10be22e1420b91888443009c4a5411bb08e088420786ef04524bdc5d591831b56046c6a7816b1af254443a9861b171e087442994ea8237611c11086ef081e08a45d58dab25ee460ca88822d15f20f8436680db000a122c6258b8f02360504c0c82650d7508b61118765000a312c0e7813f1b021fc445381931e3a35e4c74815f00ea167c49b42298dde611c110953d045a08a46a7422db08e0884a9e800d0dde103c1b8816b1af208b4a8894a900ea50dc185422db08e0884c18800512ea1bbc116813b171d08b62079847044254f4377816b1af20dc40069511295201d42cc874d000a25d4a9d961f04ca0c4406180cb22c20b7c3d18435185508a63778b8f001a23846ab8005227d08863878d271ff202c450a421b88764d2210cc5b719d108365d2814117a9082e93784e501b5081e250805f079e2cca102cb4701b5077e0ef851a83ff07840ef901683fb05545f789c31679001e0038bb083f7001ca2641f5800e33da0f6c00707d507a60038f3683cf001c31641dd800e27b20ecc0070795075e003833283ab001c4c141d3800e2ed20e1c007166906f60039888836f001c58641af800e506a0d2c0070f61067e003887e8337001ca4a4197800e4a2a0c8c00704b905be003825e82a3001ca7e412b800e4e12092c00724f9046600387928133001c39f4027800a009c42387352c16009c1fa80270c2212642d18048812b1d6cc614087975231aa024c6d309d1009ea6d8499004e625c04a94df00da103c483866f0b3a02640374027a9b6508431e802709321844bf4804919ea021c08c9897048619bca90411987ee046411f90f0810f0014043409982a21844bf4886b00f219bc51a40878c22102c0248499010e625c092805b00aa48aca9040878c221264bf494db312e090c564866f2dcd0126003861129b6009ca10812f009256cc01c898b165231e46358c53043a4dfa024c78b004e5084639812f0c221264bf494db00ea1e8c02481590eda238441a8897131602640439897048619bcb67409991d222ac79f836b1ada52a46d18b8926222bca024c78b004e04bc30884992fd2536ca108079048631cc03a8611131601244708835112e0014043c877255e157429884ef0bca48cc3938c2916c25fc45694081a4824b240cf403fa19241942f190c2804f126430897e9004e00fc04683dd29ae625c0a385bb00da05bc40396010e6a1ce439e8297267213949de8a430ade0264131403f800a1264308803f003a049201fc005312e184424c802702a601540e1963d0a6d009e30884992fd200fc2bb856f032e1184013803f0aea157400688e91156184424c97e9000a5084095846f0ca6342a01fc03f093218440028197024900fe24c808709c9009e0c880050932065c6b08a8b15420014a1081910c221264bf481970256009cc4b8119047e33d401f4027b12e009c0c881970c221264bf494212882513c13f819b0b7613a427282b50102196a0cdc197000a126430885a2807f001424c86110b46126430885a909823c1401f8055024900fe87e803f0a263dec836885f220d009e30884990b8600140c881972842184424c97e902562a842d4851309822dbc2d1803700aa0d2c08c823f21ce43a47b88ef910ca009a0cbc61109325fa404683dd312e294c0a688070b7605bc14b8cdb1a6e3d5c99c865f038613f49f680990dd10646550953c82df12640458c6e829f611c69382e708c225dc2ab41358afa49bc06d40c98c1601d2004c12f001200e464240098022) (q (ReplayFast.packedGroup 6 0x534c20b932b036e0c649bd819e836f005400c8341058e0ff46ae8aa4833f0a7ca69868f142a33cc5958995066a14ec0ff851a82f70574089802730a602ec24f849702920a7c5c58d4082e7079c65f9412815305140ae811302920a7cc2980bb093e125c4d980270c220bc40c483dd100e1bc42d79687059a067c185948514da0864054414582ba044c0a4829f0eca1a3cc2980bb093e125c4d9878b0482009c308808f148e0f7437885af028a5a1c8a9830b28c65214a1d81a10592427c29d90ef225a077c8c7414982ba02ec24f878b0482044c013876b0292023c1ee99068293057401382f10ed605cc36a814882e705740138113093e004c28982f10ed61b5406d8015000a236c8ec8f4926f607ec7e1893d0b563ff46ae414982ba044c009802701b6144c0c483dd15664dec48a40bb8f16614c120815d022602ec66d814902ba009c06d86110ed6170c40397fb07c505260ae81130176336cc29878b004e02e414f867500da25f440394631616079c05982c7063102ee0ae80bb30a618444be94d70b86447478840bb82ba009c3b586d502ba044c013801301b6184400294d7121a170c555911d017504be00480132461039e38f8db6807b166403a401582e605745c381730032057400a8009005204bc0738149007904be0ae811311b209d400480290ed60fbc8728a9d0c7a475a073c15d022623641328005003208cc639877111c223a441a88ab10ee2bc409780e6802b05cc0ae85a9003201ec00a417382e601ecb67417382ba044c6c9415d82ba00646a341718a9e0c840f780dc82bb05743158141027b00645c2412f80325b4c5c2411b81326444c4897c9081e624417381b68227009c00440e7acee30a2061d8b100e9006637a8018812705440ee40418c3e01d200cc04100321bbc64e8a511a45006600c80411a510066020894b08720dd402080c30ed6006402182e7025e0dc469394ab082e207c92486fd28da5234375873901ce024c03a93232e9d024e1b8984701265aac46c40e78c1a2492061c12f0dea039c06181130e92006400688df2486238444b804106e2349c17394ab082e06ec410881f0dfa184ca3686eb09de51ec03a850f038e2364248828116b2355c5a64113808223d2073c0411295030e041804181860104315812f001a238444288350dde089a061c019025e004c061821b0dde01040b580db0ed6046c6bc86d52e663712061c019025e00341b8804111d6216c1a080c3060e53d4073992281870064097984700260034470862b018612047628265093e125c207831705c600d4089840f0c220c5c17198471f4d044e1a08019025e003402088eb10b60484b3995e301cf105c21e91828187184400c8041025e030c3088019081e04bcc2380410c56003447080e704ca1ae409890270c3e1884b00859d016605ea073c019081e04bcc238319062202cc171896112f9030e0cd8371081e611c3b580e7016602c4183928f039a030cc5985310c4207c413d40e7829658f429c40c386e253d4b5781cd13861e8a05dcd8d07ca57643c8960080ef1844bf48d188083086c06d812f00260034470862b00820994762848b09021ae409888eb10b60064178840f06e2294438e82e72956349c03a81cd082e48fc3108ca11aa610fc21e8821103e189c07c8a050279010610d80db0c560dec097800d11c2004c00c876b0186039c0b58611308e103c1b8871d05ce349c96e8077050e066c67f96af039a105c05980b10e1e0d043d180411386023c36a890b07321ed4c7a404198620f740c48cdb0c2216a41ce902702e651cc01a89611a32044c0b8925303ba120436a8ec527b2470c820826d04ce459c87980bb00d6144c02088d11f5a1f9c293842908e247320b9c6113086559c39c892881cf05cc00c81290186086c06d812f00261dac20783710e3a0b9ca558077039a072427e870f07ba0f3c37586d50aaa57b2061c019025204bc07380c302e5039e00c841306aa0c44170922b025e45841eb876b025210e436b821b00260f64073853b09fa1c3c36a9131239a464c09780130ed6086c36a851300320bc434591b926f6474c8e180fd08e20d3c41584f684370064097800d11c218ac12581310d72099411e812f0c56092c10d837b0032090c305808d004e63340c484c10a260bc43b5819b0f465f744cd815b22ee24cc29397a6848704bc00688e1106a092c098862b07020d7c00c86ef19fe090a125c21b025e09341254251811a0f7499f424d80320dc4a55871d290a0f74ad0424b8dde090e013862b025e00344708885106a089e5c78bf31a9d086e013817283e333544fa84fb0a9105ce315837b026618ac097800d11c21ae41328513003205745ab8acb043608f4650415da8ae18aa082c6112d81006637786f7003229445fc40ad8bfa01d203fc5c900e90066097800d11d6216c47488ab00261bdc056807f129a05a4659896f2e1a4c4400c949b2b8a150418f81f1076101fe056807f08de1bd4097800d11d6216c47088050dee2edc5838a83087e111418f8005187a04ec08286b8827b189419083b080ff04bc1b880ad02e61d9c03f957d258e584c9c08153025653141e896ce80ff01fc03a812f001a238444280ad129a1bdc6598a4d17a901fe0b980ad02ba06ec113807f298e5b3a03fc12f001a238440286f5178a0e2453e807f027a) (ReplayFast.packedGroup 6 0x154c09786bd002e03ac3ae892714821df461f857d082a1e24322825b092e4f742cb81a485ab1af400b80eb0eba249c16a80a714350b5616a801701d61d7435e82d70d7a005cb7580ea85af56ac35e801701d61d74493824485ab005ca0682d50d7a005c075875d05b201fc32082d685b35d1c3ed42d785ae0b6413991010bc641ba16cceeb0bc63bfa16ac6bd002e03ac3ae89270afa30fc09782d5208e00bc09082d885af3c14139910685ab1af400b80eb0eba249c61f98b3082a5f6415641a5838e0692097c6bd002e03ac3ae8927093a127c2be401780122904097800d02761484295801685a71074a7842ad845a02b2075c0eb054e21c2150c0a71811018e30d841d00c5058e65788f881d7029c07581630afa184461f82ad073a1af416a829b05425f6479694f105a50b560b182d5055a1074a9742d599861b0465d42d39ae61b046b6429baf161b7c2c2416381d60ab41ce86bd09ba009c244930f014e10dc16982a102c60614b97829a85a7029c35e839d09124c3c21b82a102c65f640c2972f05a60b546588cc9194a2aa430d962085ab107447a42d3a9e2420c56b42adb08a0ab46424163814e0a841fa8e1b02c60fea156d845055a1b040138ba2855b611464542a1b18a2ee43af8c56847b00f411685bc831f445c830818f1e9503ae07584dd054208f40138bce847b1af42b982a70b5a04c4053879d118a183411e8cbb2efe370211ec6bd0b5a04c41ce87851392029c11e8cc3194a636455487c502ca0d8441f80950d2a414211ec6bd0b5a04c41ce87851392029c3ce860d25b6031c6be8dc90cda1bdc5fe98d902624b6c419883f24860d843068a4108320a643328613047a41547d08afd1e620594969809508764082150c6bd01d60a84b9082a7804e04f2150c02701bf2e8c06f40eb8d7a21c4c6c88710d7a1e144d385ad124e1d844e480f101d62bdc6b982a102ca322a150d05104e63b9a075c871014e1af44d38005124e1d843ce86c101d50a7e7e880c70c464b6c61640eb8c1a2bc46b68dc1188a32ec0758c8485372bc46e08cbb190a107484142998cb2043c066807e852715441a340cb8aa60c8a038c0cb00e2185403e42918982123a06dc4d901b50a3625780da851712c406d42858986036a141c4c901b50a0626380da84ff132c06d427b89a2036a13bc4d501b509ce26680da84cf121406d4263898a036a12fc4b501b509762f0864684b7178432140758bfe01d212cc60300e909362818074838b071403a424b8bf601d2121c50900e909063188074847b18cc03a42398c5e01d20e3c1c700e908de2d280748467169c03a422d8c1201d2115c60700e908362cf807481830e3c06041cb84b208320bdc551039500b6016817a82c3508c0b0421988ee0862113c44d2a1d086e3b085868423175c06d400380ce000a106c29704b507fe207840c83f7103c38841f1851609da0f3c6111125077e2078dca83ab614434141d182ae08fc5388a911fc5072623580da836f138c11b419f8eb21c320c6c4e919190286b3587d280ef103c03c80a10166149c01a8077024224d20bdc0330d5905ce3778012801300246df415d801207420a8c00915f503b600480ec829300246e3414580120fca09ec0091e5d04ee0049520825f002478a4113801229fa073c0091a65032e0048d668177002453040b9801235ea054c0091729026e0048dae810300246e8407d801235fa038c0091b6501460048d5480730024628401980122e6200ac0091aa1004e0048dcc801b54f4004c00900322fb4009803900125b3c0ae8113002a05a4315800d11c2201400c8b8502b208346594039800a01c40ae80130226099400688e91156238441a8611002a00241c28131007201446858169296604f454696ca80a300e413280510e6a05740098113001a238441a8385026255f43088009027a04ecb678cb302522f041ee8807031a4aa4176807904723c343c58f73128501460ae82650026044c00688e1106a08441c2403984ca05740098113001a238441a8385026200140048f4d06e2009c00c876b0b3255c4b5589fd03aa0c1407386d5025d004e6c9800980a205743048013010219ec00a809b001205743b580430072001403e8232810301d400a809b11b20064004801305ce103c0ae876b008600e413e89d3082e51d46898081264635ba028c009081e00543b5822c8013004c004809b11b209f413a815d000a18340948b3928f23e9c94f81212955004e04d894a8013026c46c827d04ea05742078009309225841b8801302a21294028801502ba026c3b588d9008609f413a840f309225841b88151053e28f465f82c10151004e009800907ba3102009c09b11b209f413a815d081e0024c248961002600140a4860d178502a600986b501961bf420b88210175026e0ae8027022602e400980a9028a1dac04d91d90556079ca0992a1197e641a04dc0a902ba009c08980b9028a09f413a8013073a184400282a705720b0415f81732f8a3ff4495809b1f4d05ce0ae8113002602a401380db028a0afc1608f49002a08ac20781fa8293006400a8a71047e43bc1609114828b057408980a904ea611c40340a982ba02a4308819a8177005400c95ae815305740898149053e614c05d849f092e26cc3c582410026009c05c80db002a00140a280a902e605ec0a98ffd0242)))) (q (q (ReplayFast.packedGroup 6 0x8609d80bb00121bbc009849305ce00641ac835504523fe41438021148625dc07b893480af006409d40558c26185c0614051846e09641198034800f5c8436797210556086c02f8761000e1ce439d888d03d9001e1f097210556086c028805500be00143b08a99000e268c6b498271a6d0156028984307c25c84155821b0ec209d4521893b0caa0dbc197853480a30dc4b9082ab0436017c1f08761013204ac0d793bd07923f84c2682010f16290c5dd40459ae6188c94e4031a5ee01ec0064019801a015c1b894ab00324b74018812100b60112018c00d00323fe496e82b9001a00647fc82e7081e015cb5792dd05760dc4094803102ba04345c082a5301500c6006801925ba015c1b894ab024e09f402240198146003402b803100320dc4a5582e7081e5abcb238d27025201140968127012636d4399980b00a202c450a84fd0dd6155402a815d0e0a17a4494825128c2075a02ac2af05520a1a028c8270ad20572022c37129560b9c20796af2c8e04a418784111b6a04dc049403186e252ac173840f2d5e04a409081df00aa00d418780791b6a1d9408d4019801a015c1b894ab1a4e0b9c09483b50032048412d805503b2092c2084019801a015c1b894ab05ce103cb578129008a007401881c7003202dc0698272803300340948057008a00c41b894ab025a00740ee81c71a4e0ecc0dd841705ce103c0588a15029e13f43758555297e02ac308860f01ce01c42f388991136221c47d8d7500a2001403e801929dd02ae08c87a30cce0f74382404585ce103c05580790bbe0112055c371081e0b9cb238d2707660ed408d8827061e02bc1ee81510476213a051c0b30279015e05580a32f16003405082e7025200242078113050e0c5402b80790bbe26ac01a94ab08be07ec0908127038e0cfc0a486eb0cda1ef429381232f9e25d40548301033e0052091c3f7024606b4272821082470fdc15f81b0822702ac006830d13d204f2055c0a3001a028417392dd1ff2089ca838acd04020aec15c812302b9028e00682e710b247bcc91855901560086173992306ee0de48f788590ab2103c20281290146044c0e2802101662572010c0b700420d1a089c2e732460de48f788590ab2103c2028161208e495c126831481470b9cc918379081e10140a6885881430b9c094840f01461cec1bc86ed022610140a380a1029b033c0579047048626aa0a3c2e70e761ba4c8880aba5ba3fe415280ab24ad044e17380a30e761ba4c8886ed2f164fdc05092dd1ff20a94055c9b11f21028603b80a081470b9c207845f29162b340689507067e0c547fc86eb00ef140403b404381920934298402d86c21d549734029805a00a402185970322184412b806d10e2002452086ef002626ac53d4043805200b405180ab02260b04021857d028a48a2021c02d005207a400880a30086044c16082bf02a20a54207861132124d0c22d8d5c822700b401480430146002408996410dde4a840098a7b320d044e051814700be00b402180ab0052044c2be8145094a474c12a86d4828f00b401480ab0b2e25f40a34043852a010c051829504ea0d542079573100e0642055c295005a059c05540a383d200e4016800512ea07342ae802902260514308817302a202a4180809b01020534ac180a3107614d4455800d316a09320b9c02d005207340a2855d0c220a54c2a840f00121c0c0b994b283d300b409d8043805a010c20780ab132d05ce0b99470839b07a401680090052165c0c88611039a1c0c12b86f10a421bbc16c80130ae204a444694710dda63443b1816e839b044c16f802d07ee064430882e1005a0024014957d258e476494f86d50dde0732170c7a3033604ea16cc7030c2252cc01680090052559ca388295081e05ce16c817285bf06442cb897d03d20644295802d245604ea16cd56f05ca294c18b85270dd907a60f481910c2200b400486ef00266154a3891cf24520ad453241e9800a00b4089815103d200e414a89752456028c0a64295805a04ea0f4c02d02260fdc8e741cd94f6004a0c8c02d027905deb5985ba82d707cc823414d8602026c21280a8828f15f40a291ce817b00bc1bb92a704a60734823402d805a2cfc1fa802d29661e24b9e80bc805b1d7c0898c57097a05ac2078147029a165c01480050ebe029c08981910c2200b42ed95671ffa05dc0f3955d04ea0984188950713a5064608985970ebe55b43c4944302d6029c0a68147081e07a44e881b3129505ae0a68597005200143af81132ada0fd4a9b87890a66510c0b58191094a5ad42ed8479033a0b3414a82318dce5b3a0c8c16b0b2e00143af956d0a661e2425e83f5028e00a4ab385db03ce06740c882cc82d755b43af95370b2e029c0a3814d2c66340c6c981e704c2335a014c029046102f63af80bd022700140b587891b5a044a16bc12b1e75044e0b58611022505aea5994432aa22242089c16b02250b5616a86648483090433042d595aa0972139c347284908de11b824304b1096e20781cd251e066609090468073066401c8167814e059c09e4039814e044a00cc039028200620d2c1a5220644441398f00834b069413f82831e0d069677e8277221104be30685c30cd219943ed9053109d005e09780eb293e0694075801731de069400b80eb262e1e242de812f0eba009c24a8a410a3e286410741a585aa) (q (ReplayFast.packedGroup 6 0x9f6515800884f302645f54275813249d2139c0991ebd09be04c925c819b026406642638b5a0022122c0990489096e04c918284ab55b40044251ae7a0022121d5e7001108fec70800884770264a234239ae42002211bc099287108ce04c8a28845329dc0044227924e002210ec9a70011086e04c978a842b5b8c004421181325362100d049001107eeabc800883db0264a0141ebaaba00220f4d2b30011079e3c2800883bf026493b41dda4ce00220ecc77d0011075e3bd800883ab1e7400441cd8ef200220e3c777001107163ba8008837b1d8400441b18ebe00220d7c75d001106b604c8ca483470264650419f813232720cbc0991625064604c8b36831b026465d418581320d720c1c099086d05f604c823a82ef02645544173813233120b3c0991985058604c8c5482bb1e0c00441518f0200220a7c0991779053604c8cb0829302646644147956a35f20a2c0990ca1020e0418b56827b0fd4004413b81062c9a09bc08314d504b604c823e825747d48d1917120063d0c43d9058824f020c58a4123803600f40bb823c8227044c004411f9542002208dd61b0011044e36992d881ef08f40d740abadb20022051c00d164902464d582e3324501c607180d301ca154c05140658d7a005c63f400d989e00a46168099181e0024048800d0f3a2ab4abc8029015611446248c4504be1b04336806511725382032c2790dfa00345e4812900ca201c54a821501ee184c311807081ef3f44004978d180d00365e48c3d01ee1d4c30d8105043a4a5ca7588a7114a105c44b92432d221bf40068279188a1bdc8f78ba4820b026460740f7805230b2006c6fd187a186c89f946b1d9a0032076c0991ebe07e412e40b3b1ca0022048c0091542002404c8091000a303401382a0812302440028027180a1bd460040918012006c01480b3000a30f43ce80910c26635c86a80f7041204c4082829f01d90416004801b035263943c287350d0102461378a950122002207bc0090036170c3ce839a81db002404c801b0f3a635c14c8664816763b4309861700fe08f40dd81310cfd020e05980ed0106354c04c8ca11a7e63cc63340839a8e1bdc5ea80090f3a03a404140ed80125e3404c8009194234fc10e83df0166026432485c521de354c93a979f101d02ee0028092816702cc6a340b9800a3082059c005001202cc69f8d3120920f7c0598d3f017602e461040e780120264824875f0f3a08ac1068239034502ee004879d0dea1bdc68280e917ad02e604c8009016634fc6988ca1097a2b2cb648c66816f0f7c00440b39aa600146988099194208740598c671fa2184c30b80832296030c6a740b38132328410e8c210106452c37b8d4f17aa015405987210ea2352c1b48009087e215441a83812a6e04ca059c0990cd63282049c0990266024a058c0551fa102be4308f4f04c63db47a940ab8ea21d4c6b940a98da60022053c7db02162792051ca0b0061026eb7a857c8133029c0044093800a08fc12281571fb5009609f802480c730b46078c4f00c6301a040c0091b92330c6b9861b00c61d4c6458761023e1e2c4a8841731c64ba2024c04915b22baa024c623009101f6064825880ef47948f582811e55017e00d89c72e6216f200dc0090f12006c3be87350c22499c02f8d928093185c568401b80121b4c00d800907ea00240f587890f021cd402485b91fc218440148791196a2374413829c80b71b3c004401b83d6006c004878900921cd43c0860d0c2215f403e401b8c1a184402d801b058601da00dc05b0c2216d400d860d0f220f9403bc57d0ed1016e2da801b00b5017e00d804900b700242dc860d0c2200a405383f5047e017c36982cb00b6255a02fc0090c1a0fd41ef85b90c2200a402f87db0012029c11f8489030a255a02fc05f09d631fa02fc827057e2f32024d4df0b7616fc4be805f00ee012403e818d104e2f3203ec2cb041501de004878924ce082c41382c30592241202fc0090f12413c02f92670da615f202fc049120a0b14163818c80930afc160818c8037002400d849d0b7e013c024401b84ae183400f801b003a079c02f85bf009e01da02fc2570c1a007c00d801d03ce15f4004825700be016448280530f1231fc03e82c70f0101f600487790ed101de02e813480b700243088789094a32d40c180050ec20b5c1d787808073103c01c4057807a096420a897c807300243ce860d014e00e4a6f820b007a493c1de801880730014004879d0c1a029cc848bef047a00647af93db2c7e645412e401980121e7453b8fc905a9002609d801900720022006c70f00b500260048057027604f430880272ace0034013867505ce6444c4881d50bbe0d644d58077037a041203dcf21236e0a048df405780120a9c02b405b8c2200a401e824d0a2201c202bc00900b6184401480392ace015c0a88673320e21c436a80ed0d3d015e004802902920fbc43886d500ae470a038c24d0061016e0a48009005200e42be8145242a015e12f80b8806300f41564021817a00f4092401581c24bea009d6df05a900462c587530f59002609e80130012005409d80b500ae00444ba803101523c7c180401380420024009813a806300c400c4013817202ec377801300e2032402d824d01920064114989110b21ce41be80ac80e30204038809b003205f437e822880e3183c02dc1970031) (ReplayFast.packedGroup 6 0x77413e801f0aba044c0558015008e46fc8ec91db0d2200ca023c4170f160b5c20092370c31005600a94d480570024055802b21de03ec00f855d237e01ac141853f01664764164805305860adc8c7912d009a454c12383c1011e0624378804727ee633c8d68d2f22fe078c59d404781c6156c14a818723ae46b481e85cb0fd5007e00f811f005746dc14291be803f08e4055811f003e01e415b915300d206f40159363010a0b0c164839d0aba002487780fb008e14fc8c7912d009a0c7460f830510363f74094830f07aa3ea40f2856b0d5e475a023c0fb00d20a9c0de839d231644ac18e8c1f10363f747d1856b237614f41ea81e303ca07848d491c120720eec0ba819d01ed00ae00f82a7023e0014030839100f1007e004801f055e00a415380ba803f047c9c08029000a00ac6c38a4f003d00ae00489bb174e05e414f804f0385002601580fd0011007e8db827b1e4100260158275005609cc0158295010200240548005008e01ec0da801f05860adc8a991ad1fe640f48968563037e04ec13389e080f7080401580e3001202a40d0807b030d007e02381b5236e07540a8873700560a5404080e5001202a41e798590942297430785710cc2007c2ad8655043d011e002800901520204081820120f24a1c0ea81510e6e1cd401580e30416499432e8551015a06640234103879e619a040c02b01fa0202059c27f1e41020600d802b020609d4059978f005602040718009015202cc39b82730de2011c00f904700e1011e015829501c603940558409042207fc91b804704de0b32081c02b001202a400d92870b7a1cd4059827481fb0a9c13a4089a432178c8554081803600a4634404786120222015c02b001202a4040945f045e080400480a924ca475c8df80fd008e077c11f807b8de201ea023c06b015202ac81e81ef0b9635cc146804681fb0024054926523ae0014943807b0de21054c3391c90062178c823909e808f40f40c481b51fe60b0c15b81152f9a44b48a987e7048e011c21440818056062400480a9239e01e40d081a705920b0c15b918f1fe603f481e91cf015601348df93f7319e14fc8d68563064a45fa015c02b040204b203ccf2104fe46fa015c12d010207540a88737005607540fb991503e61e44201402b81560024054807901020a9c015823b054605f44c0810d020e0b34103820a80f3020405580090152001400d812d0476075412182a7322a09e412e8079021a041c11e803905462cbc1664081801202a40558005021e517cc4181d502a21cd439b8733010216ec2de8415019a634407fc23b05be0e5c10f4081821e0b7c00480ab01520204932800502d9020611d842e8013079c11c81dd0f16057439b8009010202ac200923727e6041c170408184360b82004c23903ce020410d8008810302040ae873703ba1e2c11c82ad01561004201923729f207cc04482cf028a040a044cf87153102060f3812c8067020457b402f984e488a015d859041606dc16182b714ca082c0db82cb056e0c14026401f83aa038c9af816b0481001e01080ff0212026c00381bd059605443c5847f05862af4b6740078136008408580070596473a003c01f00f200840038033220a0a1452e90fa803f00bc00f8021019e001c0858033005626ac092808904890496114879126be084204dc0790042042c0198a5d036d01e6010800500f2026c11e409996f6248c5a640798132502406980210216006c01980ff0a6a0b7403c82bf0566299203cc01f01a600cc010810b00360264a0480ff0a6a0b740928d410e6a05443c58078824b0084002809b81120e5a04cc0210216006c07f8109036e16ec39a82cb02a21e2c904847f1b25008601082ed003e00ac017830f013203446da4091a332094c78c4021804200cc015801f01225b3a010c21b01360a940de80b703f60a5c3c58021059902f60ea8f7281370a940699859041609540ad821b039606f405b81fb054e0b343c480bd024a4a9c125809a82b708d40028007019e00bc00f878b081e07ec0ad817f2cd20d9a12ac0330056007c04880d101320ac4b67417f830e09540bf42b1803e00ac017830f05da36d2152c11101a6026411a80cf00563e8415282b0846b3234a049859005231fc29080cf01a6001c00d82350c8a00c400b802f208e1872129c281233908d62bc8228838b3c0c13f910482df489c7a3827f2431040630a86231b61001e087810700660b94014820b003e026463f84a5021a04040b7878b03ae071411a8297178e001c1664235820e043410d8235246e20c211ac033003e274a0b7c10f020e00cc06982e50052026463f8005021a0404067802f005607ec0b7831304a6090c11a825d072e08f2129c0d1025a04f454b815082df033c0148099021e041c08680d3246e094c16681cd027a05bc01e825d048604b2172c10f020e616410542e3835e076204cc1af00b65c5a031c09900c5020604c808080130264c8c4007800e002214dc0990535028604c80a083a302640e842e1813217a216fc09926550b6604c82ea836702640d9406180c2002216bc099128d0aee04c9506839702640e542b981325cba157ca1700110ab64cf80088557026433b41ff813207fa154c0990ba50a9e76d8008854b026468142a19a8a002214fcd9d00110a7604c89e882d302640b4429981322f4a14ac0990dbd))) (q (ReplayFast.packedGroup 6 0x1eb42e3811d08825b5c46792e907da141c06d858d0b2a0a4402584de80cf107403340bf883a0d8495680679082210c41a88572d15002e14391ef291a0b9c15d873b159900060c683610e121d4420e80c900ce000400580bf1422247c421827110ae2054992843c819303246b681b1083a0d8438387090ea2008c95694b50d2e057c066861300d6215446a85890bb101ae21f806b087903261b087070e121d4406440cd9fa201acafc40c98116107451d8af100464b4a060c1ad01162b5cb648b6680d7078406e40238f76210c47e88570f3610fc011843c805b19b41b0841d0ea200b41d38ecb03ca211442188bb10ae1a8c21e806b01b902ee03c80a92a350236045808d025902ae0558d06811b023400d85bd0e6a02a4113408d8176023426e8107019a032403f81f902f9001e060800681e303c400341139392001a087c2b3000d04360d5800682130b2c003410383ae001a07fc1cd000d03f60e3800681f70b1c00340f7858a001a07ac2c1000d039615f8006817706a4003408d800e01f401384950352023405495c9021e08dc066807e811b01f424a8027011a0a4c08d408d800e01f401384950352039405495c901761ccc139808d31a1039603e8027092a02a4ae480070352009c05d8737021e001400381a9019a03fa05dc227057101f602e800500fa001c0d4954680fb001c046928700fa31fc0e680bb000a16dc02e81a90036039412c824d03e90396003807d0352032206fc243020205ba064c029025a03b4121407d800e02ec01485b700ba41e40d4801b011a043c2958521002e08dc066807d0c3a07340eb8119081e08ec16f8273058e074c38d82b5005e003e2a3828b001e35ca05dc007000a16dc0d4801b1785022678b8f0b1e523c4c76496111dc900be04480b70176178c82b919f22de3ef48f8802f01de234a05dd087217a425c83e81391ed502de8a1905d234a47dc7e0961122e50226044920c81670ad4003408d80b60232056d19d044a4692055c617196d024e2218d64811b001c09e81af010a0762045c13d000d02160ea812c810307148874079816e001a027c0070dee02dc09e8baf153e037cc2b807918fa2cb4050804f08ba319a03dc0df30ae01e463e8b2d0142066c633845d019101e60ea80e880c3005c274404d835a0aa41198b5e802b00546cf4047881e084200fc0b52e7100560c68b85190a35b4c798dc08013006c2de4007800e09f400480150b5202ea004c0150b52001c0048005011a06e4a529867000e02a4bac4015800e02a40ae873503ba1e2408f827d054200548e780ab000a4764030801f1a7e011c02640619a6203ac2dd404d8346354c6338c212c9e351a023c61b1aa5007e00380a902ba1cd40ee8789023e09f41508015239e009c2de85bb091242bca0e801701e9001e03c804d003e0a9c05581fb0f1200548e7857d2ace00140238061187e5f648df91d70a52097c4038147000e01c42c24079802a473c00f82a7187e011cbec80ab03f61e2403c91bf23ae643c05a91b7082a01ec6e4825f1af901ee30b861b015a1bbc39c8d79065e1b9a03cc0ab008e007c1538da511523592026c015239e007c1538c3f008e5f640558d73009a34fc4078d4c809b011c0558d73003e0a9c0fd8789002a473c2be9567000a018461f97d9100e001c2c280710202475a023c01f054e00a400a91cf000a011c0bc8092808f06c45ef92630bb900ce0ea8664803f007c00a91cf00660a6c0238015239e00248d68d2f083a588c68e814523de5442023c033008e00548e7829b190a319c05a86f7236e2ebcc2b841510b1011e00a91cf006630fc14d801f015600a400d8f2d009a011c645404d802a473c61f97d9235a02ac026841d115235f2026cd7305a63722019c01f015600140ea81510e6a00cc6e48c4919160d84026801b0b7a031c97c404d815600cc645800518920d846db8d4b016a33c2019c1d50156080400f80050066011c8df825f0a5235b46168d7d0dea342430780c730362d9a019c2010066011e4548c708067006c0ea81510e6a16f40988201003e00148df825f185a5dfc6be402b801a2c8a00fc0ab02ce007c10088a90359007e0a481610156059c00a91cf187e053400f8029035a5f6412f8b62803f06340028046802b007c00a8201005600cc026404f849a06ca026cdb1029a107463e4033803e00541508029000a00cc6e08c931aa6313c1b080b515722e5a019c0150542007c0148005006605840c68047820a068c1b08045816a2ae40c84033802a0a84491801f0056105c1568009083a321462f86f7175e34bcc2b82bd053900ae8d680ab003e005415081eb0f160ab42ae8295008e4fdc03c82c300990056015827d002a053400f802b0aba044c13e80151b6231f40028c3d15ce5b245bd4015803e00ac054855d002a00cc02281dd0f160024055864b2df20a549fb847b008f072c19d4045803e00ac13e82d9002a46b2019c02b015209f42ae8113015600cc6d24015805609f4055801502ea011c02291d6808f105c01580a902ba1cdc0ee878b0802007c055923701521574002964b09d6022c0278619060a0ce40d989a3030a0b3a00ac417005602a40ae87370e6a07743c58789003e02ac00a80ad008e1004027d2370dba1862023c01f0aba00ac08980a904fa02ac01982d6802b00ac054815d0e6e) (q (ReplayFast.packedGroup 6 0x132007c0ff00b6002c01480050042022c006802d0036066c12b820f0b76642400c803d2066003c1fc807900be03d405980fb26f600ba01ec0ff00b6002c01480050042022c006802d0036066c12b81f50b76006436b8513025a01e402f80f501f6042401e8081007e4dec0968f9317b202b44ed852d0f96208c16d8c4c807b002c0458244803300a40ba400d800a00840458d0f072e016c00d80ff007a048c12b81f52a8e0934028400b80ae537c01e859d0e72042402d820b004201240988029011601e402f8005003603fc016820f00720e5c0f880370016082416f8273047605ac07693db00a6404438d8513029613bc6598029000a0424a6f803d0b1203ec048808b00f2017c07a80b3001a015402c80190146018c58b401984d6006202ccb0500c62c4202acb8900c62d8200cd14700321e545cb4019a26e3c3c140913c801b0c7c0148005011601e402f81091dc603d40068019228e0e14419883b259620242f281db0a9e03bc17f88ec803300a4045807900be03d405980fb00b60bf402a801902d10156043806317650066b64958317ba2fdc04b8bf0801700a400294df007a1cf42c4810900b6022c03c805f01ea006c0168ad500660b5400980190c26164c070821f0e361b5c0a584ef196658540c78055001a179444c92bf2b06002a02bc021009200a4002808b003600b403e803515aa00cc2c0851301d214ac2c98057002632cc014808b00f2017c07a80b301f60424b0a8f3121060c7c43687a480ab1ecc0008b96809300a4002808b003600b406880cf01a602f412e803d29be01f40fe40218212006c014823d0b8616f402a80cf01a600847d383370092097405e4049847a034c00d85bd0b360d1c2e18059019e016c014808b00f2017c07a80b301f60424191857d02de012410d83c1015604ac03385190f3101262be810902de022c014804880cf400404440638c4602da02ac01b0b7a1ce42e1805b0052022c084802d00aa00e413c80c500c608ec217823080c7022c016812f19650156014808b00f2017c084812d109e006c016819b1965014e03e80f100ed00d6bfe802d806a03dc072802d004e34f4110802c806b00d4016810309d500d60168035092a127403c8005004e1e2c3c481d501fa122498781832dfa26944e998b304c216f40909478806b1e240458005005a040c2d184e8805b1e240ea808b005a5764053802d011657641c88079020606dc69a80530436026c4b080350f161e240368535124a269201ac103011600b469a809b0722014c4b080050f122f0a016c03503aa022c0168103009f09140d24035809e022c016810303aa03f4b8b8035048a072201ac1d50f1215f4ab3806d005230fcbec8103093e005c29080351f4e00c4090861c809f00a403c808b00be00b408181d518fe157414d8c3f0afa5f6464680eb0a423574018861d23f206ec1558c2f15ad00b60458084801709942288c8f190a002cbca4003844603643274001800201e40278c848003001400180010209000e000800500060bc44648c448047008c54a400380021bfc001800518963114016804b81162a52016c02d187a012c5ac402d805a00ac041404b873a088c0588062805b0874011cc2d0cf22c8a001c0010dfe1bf41ce8005189603d40058ba480031c1c384875106c20004336804b00061af407f8055083a00b40348023296a057c066806b0c26215446a85890b8e176406040558006012c1ce86ff0dfa05cc0a780f50015000e052804b0dfe1bf405f80a500ce1a4c025800106c21bfc3a886fd0006210447b83a900aa06b406485c70f35032605286fd0dfe000402580670d26000c47b875106c201540d6866d2ee220cc96d837f02621a2c97586230e5208f40d14055843a032401481a3091a067c0b9814d00aa4baa064c66d073a032413281730016053a064d15d2ced000e052806700021bfc06487bb11fa1d441b0866d11aa162441a92db0262000c0d18029125206b49b9814c800720d41b0837f04da1d4433688d525b60a2437a858b0b1a06b400189110c2605cc061819e8193000405280670ea20d841d4866d11aa20d414492db06fe04c413680c90006068a064c029035a164411e40038192047409f858b0b1e06b4001821d03c23b3c0a640c9823a07bc2e381ad0052068c09f858f0005029603380690096000433683610e0e1c243a8841d004652d40af80cd00d6184c42a88d50b12171c06081b10bb1019e025800106c21c1c3848067255a2f940164067809600041b086ff0dfa029406481a301b606b410e8173017e019a06dc0b50cda1d5a064c001014a1b04025866d06c21bfc3a886fd005206b412f86a3117a1eec05f83a6814b000433683610dfe1d4406483a71082235405281a30b1606b410e817300cf0534765805500cd032602586ff0dfa02fe20b817323de053a052c02700cf1bd40cf404b8dee00060c6841d00020d8438387090ea202fc34b828900ce52d402592bf118259dc96d8269019257e421e8855100a036c2e381ef023a13c4be6844100061fec3f3858f0b2a07043f0814308b20294a4040dbabf2171cb64974d16c200a45a940c9800202fc02592bf2da9012e3a887090e0e000403486970512019ca5a869b0d2610741b0885711f210fc21e905503ca0d141a1850d250a218c37c82fd05fe0dfc41c883310e6) (ReplayFast.packedGroup 6 0xa001c0018001001600340fd8b8d00123724b648c8a80070004001805b02cd003602d8002800f040c00140018006001c03c808b0016042407d80b301ea00240008c8518ce04fc37b81571fde3f9c76b88b71fd5000600380090152002c1b08001034601140c6400186c200046e0801f0019000600082128013001c03c808b001605dc54f8af115fa04cc004400d800e020a005c04b0312000c07d80f50016004400381d080173114003800300b601e4627800f002611446248c21001a0004005953511ee221422380e68027001c00780b5024d00464648287227d003e05480038116000a004c41d25b620cc41a9243107e2154a709055296a10f421f80010a9e0c840f780f900765172001c003000a2a54004800f02822bf40bb893115e21bdc6ab884110aa23dc03c8a9f083a36eca5a94e120aa05c421e400f94e6000e00280071836000a005cc4f189230b4000825f02ca058ca9a40038016000a006c451083a0412001c0070006001461e800d031204b40ab8fe2801b088c10b8196801701e4001821d0312001c00280b908a2313c01181048007000c005807902c1000e0058013002207540078003001a002c03c8c7100f62ebc5969593259e0562007c00b001d004e005800f000600340058d8100f231c2007c00700f2319a001c00d0016004c00a80070446062403c8c6700063c74309800e802b001c0098223043a002c1bd818900f2319c0e780250fe2229c03981930ca6055c096815f04ee1472009c21d0016004603c8c7c801b002c03c8c928017002c0a480070016068c00688332e99003e10682510f12003a006c0070eaa002c0d18361107e223c006821d035a00440b292d3012a162c4df85cf0846108412785d10fe218a434c8193032a03cc1dc400d800e002c0d18361039e2fa4b3d9577114e06b42408013001a096a009c19f0dea0632006c0c30086184c2ae864d0299002e003800b001a004c7618d3f043a34c2009c0070016354a006c00725b620cc41f8165296a40dc5ad400ba5b620ec445957b2bd2003400581d50456031c6be400da5b620cc921883b1156222cabd96a10b1220fc0c4839d036208740ec8789001a003c30998e91b61003e0d8880d00e900360d894b520aa057c49b400b812613e46be4009826e001e016800b05c6001c01680090c1a003c56a8035001a16040888012801b003c0048035001a537c04587db0052001c00580390c1a07a40168ad50a426344b6740138016003c0048227037a00a41318113006a0034a6f801701161f6c00380050c1a0e5c0168ad50b023e9410d82a306d9001e045800b0012089c39b81bd0c1a00b40078ad50066004c00381ed319e00142c984088027002400780350af6002c11381bd03d2004c0508298800f003c0048035001a537c04587db0016089c39b81bd03d2098c306803300260014a468593072e001c16880bb0785004e0078009006a002c00694df01161f6c354857b0c1a00a41318257005a2b5401980050b26054c12c801325c25b3a004c00d003200540868008802b006c00a8019004203dc00e4021801a03c408587db0c4215fa00ec2450032005407295d9001e008401390c521be440c7bb810f0039009e00c801501ca576400782831eea430486e992505f6043c8678825063a091c1249133280e43648808ceb2215008600c801501ca576400d800f0016444488490e321963df414290ff1a6a043c06890d702721c6c88c401da1a20c7412393331dc1006e00a8019001e003400580290b52034c071808b011e34d4bfd95d9003a00dc93480410302411c057857d0132081480190b520b644440c58116802b008400d800d0b7a0064016800b03b206f4086873704ae009caa395e10029009e0168796802b00a401580150dee2f645878a87175e407c5f34021801a006c2dd800b005a07640de8295004e00a416c85bd04ae006408680052a8e01fc43e873330bd00660458029000a0064006801b04ae16f40ba95470036008400c800d001616ec63f8065007a1872010c00b09d6003400d85bd003200840718199001600b40ec81bd052a038c39b800d003616ec0238409028a2a8c05d402180320084006801b0b761904016800b03b21ccc39b81bd004e12242c18047078208c2010c00d003616f40138019024212248234019801a002c116801900fe00c4010802709d2125449284eb02f64c3c1584021803200c4116800d004200bc2dd803d8a425ad2017c00d082a1702010c00b18fd0066005801900e231fc00584ea8033003c00580290032103c66f86450406008401784eb00c235740458a7c805f002c2bf8c7e8043003c0058027187e022c0274019845a00b408c400f801a006c2dd85bd011a01f2006c00b005a0852005c0a9000a01e400580d701aa027c04e808b0036060c2048155122d002e084800501160084005800d0032003c0909547208e017461f820a80332fbc09a400f801a022c005812d0212003c00c8641048a020200cc02d0036066c014800d0042022c005805b00f2017c07a80b301f604241058c3f07e24c84505829b041630fc06583c10032040405b4019825a0134147400f803600840458005072e003c2ce821900de14da007c00d0052022c005812d02120064007808101be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38766 : (runProg 6 (evenMask 217) (s38766,get4 s38766 0) p38766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R (R Z7159 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R Z4567 u114 114),(R Z7800 u99 99),(R u71 Z748 71)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5316,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2345 u125 125),Z6102,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z3696,Z7324,(R Z166 u20 20)⟩,⟨Z907,Z4775,Z907,Z907⟩,⟨Z1712,(R Z5494 u114 114),Z1712,Z1712⟩,⟨(R u54 Z2561 54),(R Z6546 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3899 u78 78),(R Z7468 u99 99),(R u71 Z362 71)⟩,⟨(R u54 Z1095 54),(R Z4926 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1903,Z5712,Z1903,Z1903⟩,⟨Z2837,Z6788,Z2837,Z2837⟩⟩,⟨⟨Z541,Z4274,(R Z7650 u28 28),Z541⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5042 u78 78) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5817 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3120 u108 108),Z6950,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7195 u99 99),(R u65 Z23 65)⟩,⟨Z776,(R Z4627 u114 114),(R Z7832 u99 99),Z776⟩,⟨Z1571,(R (R Z5379 u56 56) u120 120),Z1571,Z1571⟩,⟨Z2412,Z6222,Z2412,Z2412⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,(R Z7359 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z4829,Z958,Z958⟩,⟨(R Z1759 u114 114),(R (R Z5614 u56 56) u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2635,(R Z6642 u99 99),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z4007,Z7506,(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R Z4948 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R (R Z5744 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u57 Z2941 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z577,Z4330,Z7721,Z577⟩,⟨Z1358,(R Z5202 u114 114),Z1358,Z1358⟩,⟨(R u121 Z2123 121),(R Z5841 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),(R Z6993 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7255 u28 28),(R u1 Z40 1)⟩,⟨(R Z808 u78 78),(R (R (R Z4684 u56 56) u114 114) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5403 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2450 u127 127),(R (R Z6386 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3795,(R Z7404 u99 99),(R u7 Z304 7)⟩,⟨(R u84 Z1011 84),(R Z4853 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨Z2669,Z6710,Z2669,Z2669⟩⟩,⟨⟨Z459,(R Z4074 u78 78),(R (R Z7557 u44 44) u108 108),Z459⟩,⟨Z1182,(R Z5000 u78 78),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6870 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4454,(R (R Z7751 u28 28) u99 99),(R Z625 u29 29)⟩,⟨Z1386,(R (R Z5255 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2187,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2187,Z2187⟩,⟨Z3352,(R (R Z7031 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3633,(R (R Z7289 u44 44) u108 108),Z87⟩,⟨(R u65 Z856 65),(R (R Z4724 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,Z5462,Z1654,Z1654⟩,⟨(R Z2501 u108 108),(R Z6466 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R (R Z7440 u44 44) u108 108),(R u71 Z330 71)⟩,⟨Z1053,(R Z4882 u127 127),Z1053,Z1053⟩,⟨Z1863,(R (R Z5684 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2758,(R Z6754 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z496,Z4206,(R Z7605 u99 99),Z496⟩,⟨(R u57 Z1239 57),(R (R Z5023 u78 78) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R Z5796 u114 114),Z2041,Z2041⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4504 u56 56) u120 120),(R Z7768 u28 28),(R u7 Z710 7)⟩,⟨Z1430,(R (R Z5289 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨Z3413,Z7077,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R (R Z7168 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z758,(R (R Z4579 u56 56) u120 120),(R (R Z7812 u44 44) u108 108),Z758⟩,⟨(R (R u93 Z1499 93) u125 125),Z5341,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2380 126),Z6126,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u84 Z184 84),Z3712,Z7329,(R u84 Z184 84)⟩,⟨Z932,(R Z4783 u127 127),Z932,Z932⟩,⟨Z1724,(R (R Z5498 u114 114) u127 127),Z1724,Z1724⟩,⟨Z2576,(R Z6562 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z366 71),Z3939,(R Z7472 u99 99),(R u71 Z366 71)⟩,⟨Z1107,(R (R Z4931 u78 78) u114 114),Z1107,Z1107⟩,⟨Z1914,(R (R Z5722 u56 56) u120 120),Z1914,Z1914⟩,⟨Z2843,Z6798,Z2843,Z2843⟩⟩,⟨⟨Z546,(R Z4291 u114 114),(R Z7671 u99 99),Z546⟩,⟨Z1317,(R (R (R Z5046 u78 78) u114 114) u127 127),Z1317,Z1317⟩,⟨Z2083,(R Z5823 u114 114),Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z6958,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R (R Z7211 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z780,Z4642,(R (R Z7844 u44 44) u108 108),Z780⟩,⟨(R u93 Z1580 93),(R Z5384 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2418,(R Z6310 u28 28),Z2418,Z2418⟩⟩,⟨⟨Z268,Z3760,(R Z7378 u99 99),Z268⟩,⟨(R u84 Z999 84),(R (R Z4835 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1763 u114 114),Z5630,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2644,(R (R Z6658 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z427 65),Z4022,Z7520,(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z4960 u78 78) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1961,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1961,Z1961⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6850,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z584,(R Z4347 u114 114),(R (R Z7734 u28 28) u99 99),Z584⟩,⟨(R Z1364 u28 28),Z5213,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,(R Z5846 u127 127),Z2136,Z2136⟩,⟨Z3319,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R Z7265 u99 99),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),(R (R Z4698 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1634,(R (R Z5409 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2454,Z6402,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z317 7),Z3821,Z7408,(R u7 Z317 7)⟩,⟨(R u84 Z1015 84),Z4864,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1824,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1824,Z1824⟩,⟨(R (R Z2691 u20 20) u56 56),Z6725,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z476,(R Z4093 u78 78),(R Z7581 u99 99),Z476⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5006 u78 78) u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),(R (R Z5778 u114 114) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R (R Z6879 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4466 u127 127),(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z647 u78 78)⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨Z2204,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2204,Z2204⟩,⟨Z3359,(R (R Z7049 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,Z7295,(R u7 (R u1 Z100 1) 7)⟩,⟨Z881,(R Z4739 u78 78),Z881,Z881⟩,⟨Z1658,Z5471,Z1658,Z1658⟩,⟨(R Z2506 u108 108),Z6486,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z334,Z3863,(R (R Z7446 u28 28) u99 99),Z334⟩,⟨(R u93 Z1060 93),Z4887,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5692 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6762,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z514,Z4223,(R (R (R Z7614 u44 44) u99 99) u108 108),Z514⟩,⟨(R u121 Z1265 121),(R (R Z5028 u78 78) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2054 u56 56),(R Z5802 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3069 u127 127),Z6927,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4518,(R Z7777 u99 99),(R u7 Z719 7)⟩,⟨(R u84 Z1434 84),Z5296,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6010,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,Z7179,(R u1 Z15 1)⟩,⟨Z765,Z4590,(R Z7821 u99 99),Z765⟩,⟨(R u126 Z1539 126),(R (R Z5360 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2391 126),Z6150,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z194,Z3719,(R Z7343 u28 28),Z194⟩,⟨(R Z942 u20 20),(R Z4793 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1734,(R (R Z5506 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2619,Z6590,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z370 71),(R Z3974 u78 78),Z7481,(R u71 Z370 71)⟩,⟨(R Z1124 u118 118),(R (R Z4936 u78 78) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1923,(R Z5732 u114 114),Z1923,Z1923⟩,⟨Z2864,(R Z6808 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z557,(R (R Z4303 u56 56) u120 120),(R Z7694 u28 28),Z557⟩,⟨Z1331,(R Z5052 u78 78),Z1331,Z1331⟩,⟨(R u57 Z2095 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z6975 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7232,(R u65 Z32 65)⟩,⟨Z794,(R (R Z4662 u56 56) u120 120),(R (R Z7851 u44 44) u108 108),Z794⟩,⟨Z1585,Z5390,Z1585,Z1585⟩,⟨Z2429,Z6338,Z2429,Z2429⟩⟩,⟨⟨Z289,Z3775,(R Z7382 u99 99),Z289⟩,⟨(R u84 Z1003 84),Z4839,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1770,(R (R Z5635 u56 56) u120 120),Z1770,Z1770⟩,⟨(R Z2660 u99 99),Z6678,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z440,(R (R Z4037 u56 56) u120 120),(R Z7529 u28 28),Z440⟩,⟨(R u71 Z1163 71),(R Z4982 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u118 118),(R (R Z5758 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4362,(R Z7739 u28 28),(R Z594 u108 108)⟩,⟨Z1372,Z5220,Z1372,Z1372⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R Z7002 u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R (R (R Z7274 u44 44) u99 99) u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),(R Z4706 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1643,(R Z5417 u127 127),Z1643,Z1643⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6422 u99 99),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,Z7418,(R u71 Z321 71)⟩,⟨(R u84 Z1019 84),Z4869,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,(R (R Z5669 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u84 Z2702 84),(R Z6738 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z486,(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7592 u28 28),Z486⟩,⟨(R u84 Z1209 84),(R Z5013 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),(R (R Z6897 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,Z4478,(R Z7760 u28 28),Z663⟩,⟨(R u84 Z1422 84),(R Z5271 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2213 u44 44),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,(R Z7061 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,Z7301,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R Z4747 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z5478 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6514,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R Z7450 u28 28),(R u7 Z338 7)⟩,⟨Z1076,(R (R (R Z4891 u56 56) u114 114) u120 120),Z1076,Z1076⟩,⟨Z1879,(R (R Z5697 u114 114) u127 127),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6772 u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z522,(R (R Z4242 u56 56) u120 120),(R (R Z7623 u44 44) u108 108),Z522⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2058,Z5807,Z2058,Z2058⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6936 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4532 u114 114),(R (R Z7783 u44 44) u108 108),(R u7 Z725 7)⟩,⟨(R u84 Z1438 84),(R (R Z5302 u114 114) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2325,Z6046,Z2325,Z2325⟩,⟨Z3433,(R (R Z7130 u28 28) u99 99),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7185,(R u65 Z19 65)⟩,⟨Z772,(R (R Z4610 u56 56) u120 120),(R (R (R Z7827 u44 44) u99 99) u108 108),Z772⟩,⟨Z1558,(R (R Z5370 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2406,(R Z6194 u28 28),Z2406,Z2406⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R Z7353 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),Z4806,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨Z2629,(R (R Z6614 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z398 1),Z3998,Z7488,(R u1 Z398 1)⟩,⟨(R Z1128 u118 118),(R Z4944 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1928,(R Z5738 u114 114),Z1928,Z1928⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6835 u44 44) u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4311 u127 127),(R (R Z7708 u44 44) u108 108),(R (R Z572 u28 28) u44 44)⟩,⟨Z1339,(R (R Z5056 u78 78) u127 127),Z1339,Z1339⟩,⟨(R u121 Z2115 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6987,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R (R Z7250 u28 28) u99 99),(R u1 Z36 1)⟩,⟨Z804,(R Z4674 u114 114),Z804,Z804⟩,⟨Z1606,(R Z5396 u127 127),Z1606,Z1606⟩,⟨Z2438,(R Z6362 u28 28),Z2438,Z2438⟩⟩,⟨⟨Z296,Z3787,(R (R Z7392 u44 44) u108 108),Z296⟩,⟨(R u84 Z1007 84),(R Z4843 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,(R Z5639 u114 114),Z1787,Z1787⟩,⟨(R Z2664 u99 99),(R (R Z6694 u44 44) u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z450,(R Z4047 u127 127),(R Z7547 u99 99),Z450⟩,⟨(R u71 Z1171 71),(R Z4989 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u118 118),(R (R Z5765 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),(R Z6864 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4434,(R Z7746 u28 28),(R Z598 u108 108)⟩,⟨Z1376,(R Z5241 u114 114),Z1376,Z1376⟩,⟨Z2180,(R (R (R Z5857 u56 56) u114 114) u120 120),Z2180,Z2180⟩,⟨Z3337,(R (R (R Z7018 u44 44) u99 99) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7283 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z4714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨Z2489,Z6438,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z326 71),Z3839,(R Z7427 u99 99),(R u71 Z326 71)⟩,⟨(R Z1044 u29 29),(R Z4875 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1843 u44 44),(R (R Z5677 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u54 Z2722 54),Z6746,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z490,Z4190,(R Z7596 u28 28),Z490⟩,⟨Z1222,(R Z5019 u78 78),Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z5791,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z6913 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4498,(R (R (R Z7764 u28 28) u44 44) u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1426,(R (R Z5282 u56 56) u120 120),Z1426,Z1426⟩,⟨(R Z2238 u108 108),Z5974,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,Z7066,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3668,(R Z7313 u99 99),(R Z162 u20 20)⟩,⟨Z895,Z4768,Z895,Z895⟩,⟨(R u65 Z1695 65),(R Z5488 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6530,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3883,(R Z7461 u99 99),(R u7 Z342 7)⟩,⟨Z1082,(R (R Z4898 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1898,(R (R Z5705 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6783 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z529,Z4262,(R (R Z7639 u44 44) u108 108),Z529⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5038 u78 78),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2071,(R (R Z5811 u56 56) u120 120),Z2071,Z2071⟩,⟨Z3106,(R (R Z6942 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z740 71),Z4546,(R (R Z7792 u44 44) u108 108),(R u71 Z740 71)⟩,⟨(R u93 Z1475 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2336,(R Z6074 u99 99),Z2336,Z2336⟩,⟨Z3443,(R (R Z7148 u44 44) u108 108),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R (R Z7163 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4570,(R Z7801 u99 99),(R u71 Z749 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5319,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2346 u125 125),Z6110,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u84 Z179 84),Z3707,(R Z7325 u99 99),(R u84 Z179 84)⟩,⟨(R Z915 u114 114),Z4777,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1714,(R Z5495 u114 114),Z1714,Z1714⟩,⟨(R u54 Z2567 54),(R Z6550 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3907,(R Z7469 u99 99),(R u71 Z363 71)⟩,⟨Z1103,(R Z4927 u78 78),Z1103,Z1103⟩,⟨Z1905,(R (R Z5714 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2838,(R (R Z6789 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨Z543,Z4278,(R Z7667 u99 99),Z543⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5043 u78 78) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2080 u120 120),Z5818,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),Z6953,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R (R Z7198 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z777,(R Z4628 u114 114),(R (R Z7837 u44 44) u108 108),Z777⟩,⟨Z1572,(R Z5381 u127 127),Z1572,Z1572⟩,⟨Z2413,Z6226,Z2413,Z2413⟩⟩,⟨⟨Z247,Z3757,Z7367,Z247⟩,⟨Z969,Z4831,Z969,Z969⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨Z2637,(R Z6646 u99 99),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z421 65),Z4010,(R (R Z7508 u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,(R (R Z5747 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R Z6845 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z578,Z4334,(R (R Z7723 u44 44) u108 108),Z578⟩,⟨Z1361,Z5204,Z1361,Z1361⟩,⟨(R u121 Z2125 121),(R (R Z5842 u114 114) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6994 u28 28) u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7258 u99 99),(R u1 Z41 1)⟩,⟨Z809,(R Z4686 u114 114),Z809,Z809⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5404 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2451 u127 127),Z6390,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3799,Z7405,(R u7 Z308 7)⟩,⟨(R u84 Z1012 84),(R (R Z4856 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1819,(R (R Z5644 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2674,Z6713,Z2674,Z2674⟩⟩,⟨⟨Z462,(R Z4078 u78 78),(R (R Z7561 u44 44) u108 108),Z462⟩,⟨Z1184,(R Z5003 u78 78),Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R Z5773 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6874 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4458 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R u93 Z637 93)⟩,⟨Z1388,Z5256,Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R (R Z5862 u114 114) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,(R (R Z7032 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7290,Z88⟩,⟨Z859,(R (R (R Z4726 u56 56) u120 120) u127 127),Z859,Z859⟩,⟨Z1655,(R Z5467 u114 114),Z1655,Z1655⟩,⟨(R Z2502 u108 108),Z6474,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3860,Z7442,(R u71 Z331 71)⟩,⟨(R u93 Z1054 93),(R Z4883 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5686 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2761,(R Z6757 u99 99),Z2761,Z2761⟩⟩,⟨⟨Z499,Z4211,(R (R Z7608 u44 44) u108 108),Z499⟩,⟨(R u57 Z1244 57),(R Z5024 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2045,Z5797,Z2045,Z2045⟩,⟨(R u121 Z3058 121),Z6924,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4506,(R Z7769 u99 99),(R u7 Z713 7)⟩,⟨(R u84 Z1431 84),(R Z5291 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z5998,Z2310,Z2310⟩,⟨Z3415,(R (R Z7078 u44 44) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,Z7175,(R u1 Z10 1)⟩,⟨Z761,Z4582,(R (R Z7813 u44 44) u108 108),Z761⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5344,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2382 126),(R Z6130 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3713,Z7332,(R u84 Z186 84)⟩,⟨Z935,Z4784,Z935,Z935⟩,⟨Z1726,(R (R Z5500 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u54 Z2579 54),(R Z6566 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z367 71),Z3947,(R Z7473 u99 99),(R u71 Z367 71)⟩,⟨Z1108,(R Z4932 u78 78),Z1108,Z1108⟩,⟨Z1919,(R Z5724 u127 127),Z1919,Z1919⟩,⟨(R Z2848 u56 56),Z6800,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z547,Z4294,(R (R Z7690 u28 28) u99 99),Z547⟩,⟨Z1322,(R Z5047 u78 78),Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R Z6964 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7217 u28 28),(R u65 Z29 65)⟩,⟨Z783,(R Z4646 u127 127),(R (R Z7845 u44 44) u108 108),Z783⟩,⟨(R u93 Z1581 93),Z5385,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2423,Z6318,Z2423,Z2423⟩⟩,⟨⟨Z269,Z3762,(R (R (R Z7379 u44 44) u99 99) u108 108),Z269⟩,⟨(R u84 Z1000 84),Z4836,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1764 u114 114),(R Z5632 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2646,Z6662,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z428 65),(R Z4026 u114 114),(R (R Z7524 u28 28) u99 99),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R Z4962 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,(R Z5752 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R (R Z6852 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z586,Z4350,(R Z7735 u28 28),Z586⟩,⟨(R Z1365 u28 28),Z5214,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5847 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3321,(R Z6998 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z61,Z3610,(R (R Z7268 u44 44) u108 108),Z61⟩,⟨(R u1 Z823 1),(R (R Z4699 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,(R (R Z5412 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2463,Z6406,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z318 71),Z3823,Z7409,(R u71 Z318 71)⟩,⟨(R u84 Z1016 84),(R (R Z4865 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z6727 u44 44) u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z480,(R Z4094 u78 78),(R (R Z7584 u44 44) u108 108),Z480⟩,⟨(R Z1206 u56 56),(R Z5007 u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1995 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R Z6880 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R Z4467 u127 127),(R Z7756 u28 28),Z653⟩,⟨Z1392,(R (R Z5265 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2207,(R Z5868 u127 127),Z2207,Z2207⟩,⟨Z3372,Z7051,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R Z7297 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R Z4741 u78 78),Z882,Z882⟩,⟨Z1659,(R Z5475 u114 114),Z1659,Z1659⟩,⟨Z2507,(R Z6494 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R Z7447 u28 28),(R u7 Z335 7)⟩,⟨(R u93 Z1064 93),(R Z4888 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5693 u114 114),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6764,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z515,(R Z4231 u114 114),(R Z7615 u99 99),Z515⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5029 u78 78),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2055 u56 56),(R Z5803 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R (R Z6928 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4523,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u7 Z720 7)⟩,⟨(R u84 Z1435 84),(R Z5297 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6014 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7103 u44 44) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7181 u99 99),(R u1 Z16 1)⟩,⟨Z768,Z4594,(R Z7822 u99 99),Z768⟩,⟨(R u126 Z1541 126),Z5364,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R (R Z6154 u44 44) u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R Z7346 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4795,Z943,Z943⟩,⟨Z1739,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1739,Z1739⟩,⟨Z2620,Z6594,Z2620,Z2620⟩⟩,⟨⟨Z387,Z3982,(R (R Z7483 u44 44) u108 108),Z387⟩,⟨(R Z1125 u118 118),(R Z4939 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1924,(R (R Z5735 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2872 u120 120) u127 127),Z6812,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4304 u56 56) u120 120),(R Z7695 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1336,(R (R Z5053 u78 78) u127 127),Z1336,Z1336⟩,⟨(R u57 Z2097 57),(R Z5831 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z6978 u44 44) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R Z7241 u99 99),(R u65 Z33 65)⟩,⟨Z801,(R (R Z4663 u56 56) u120 120),Z801,Z801⟩,⟨(R u93 Z1590 93),(R Z5391 u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2431,Z6342,Z2431,Z2431⟩⟩,⟨⟨Z292,Z3776,(R (R Z7388 u44 44) u108 108),Z292⟩,⟨(R u84 Z1004 84),Z4840,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1771,Z5636,Z1771,Z1771⟩,⟨Z2661,Z6682,Z2661,Z2661⟩⟩,⟨⟨Z443,(R (R Z4038 u56 56) u120 120),(R Z7532 u99 99),Z443⟩,⟨(R u71 Z1165 71),(R (R Z4985 u78 78) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u118 118),Z5759,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2955 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4366 u127 127),(R Z7742 u28 28),(R Z595 u108 108)⟩,⟨Z1373,(R Z5221 u127 127),Z1373,Z1373⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5852 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3328,(R (R Z7005 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7275 u99 99),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),(R (R Z4710 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1644,(R Z5437 u114 114),Z1644,Z1644⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6426,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R (R Z7419 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u84 Z1020 84),(R Z4870 u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨(R u84 Z2712 84),(R Z6741 u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z487 u78 78)⟩,⟨(R u84 Z1213 84),(R (R Z5015 u78 78) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z6899,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4482,(R Z7761 u28 28),(R Z673 u30 30)⟩,⟨Z1423,Z5273,Z1423,Z1423⟩,⟨Z2234,Z5954,Z2234,Z2234⟩,⟨Z3378,Z7062,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z7302,Z141⟩,⟨(R Z888 u20 20),(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1680,(R Z5480 u127 127),Z1680,Z1680⟩,⟨(R u57 Z2524 57),(R (R Z6518 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3880,(R Z7451 u28 28),(R u7 Z339 7)⟩,⟨Z1077,(R (R Z4893 u114 114) u127 127),Z1077,Z1077⟩,⟨Z1883,(R (R Z5699 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6773,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z523,(R (R Z4243 u56 56) u120 120),(R (R Z7627 u44 44) u108 108),Z523⟩,⟨(R u121 Z1276 121),(R Z5034 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,(R (R Z5808 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6938,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4534,Z7785,(R u71 Z733 71)⟩,⟨Z1439,Z5303,Z1439,Z1439⟩,⟨Z2330,Z6050,Z2330,Z2330⟩,⟨Z3437,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7187,(R u65 Z20 65)⟩,⟨Z773,Z4614,(R (R (R Z7828 u44 44) u99 99) u108 108),Z773⟩,⟨Z1559,Z5374,Z1559,Z1559⟩,⟨Z2407,(R Z6206 u99 99),Z2407,Z2407⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,(R (R Z7355 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),Z4808,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1751,(R Z5602 u114 114),Z1751,Z1751⟩,⟨Z2632,Z6622,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z401 1),Z4002,(R Z7494 u99 99),(R u1 Z401 1)⟩,⟨(R u7 Z1132 7),(R Z4945 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R (R (R Z5740 u56 56) u114 114) u120 120),Z1931,Z1931⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6839 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z573,Z4318,(R Z7713 u99 99),Z573⟩,⟨Z1340,Z5198,Z1340,Z1340⟩,⟨(R u121 Z2117 121),(R Z5837 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6988 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z7252 u28 28),(R u1 Z37 1)⟩,⟨(R Z805 u78 78),(R (R (R Z4681 u56 56) u114 114) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1614,(R Z5397 u114 114),Z1614,Z1614⟩,⟨Z2440,Z6370,Z2440,Z2440⟩⟩,⟨⟨(R Z297 u78 78),Z3789,(R (R Z7393 u44 44) u108 108),(R Z297 u78 78)⟩,⟨(R u84 Z1008 84),(R (R Z4846 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1788,Z1788⟩,⟨(R Z2665 u99 99),(R (R Z6698 u44 44) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z452,(R Z4058 u78 78),(R (R (R Z7548 u44 44) u99 99) u108 108),Z452⟩,⟨(R u71 Z1172 71),(R (R Z4990 u78 78) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R (R (R Z6865 u44 44) u99 99) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4438,(R (R Z7748 u28 28) u99 99),Z599⟩,⟨Z1379,Z5243,Z1379,Z1379⟩,⟨(R Z2183 u108 108),(R Z5858 u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3339,(R Z7020 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7285,(R u65 Z69 65)⟩,⟨(R u65 Z851 65),(R (R Z4721 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1651,(R Z5453 u127 127),Z1651,Z1651⟩,⟨Z2490,Z6442,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z327 71),Z3840,Z7431,(R u71 Z327 71)⟩,⟨Z1046,Z4876,Z1046,Z1046⟩,⟨Z1856,Z5678,Z1856,Z1856⟩,⟨(R u54 Z2723 54),Z6750,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R Z491 u78 78),Z4191,(R Z7598 u99 99),(R Z491 u78 78)⟩,⟨(R u84 Z1225 84),(R (R Z5020 u78 78) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),(R (R Z5793 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z6918,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4501 u56 56) u120 120),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨Z1427,Z5283,Z1427,Z1427⟩,⟨(R (R Z2239 u99 99) u108 108),Z5982,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3386,(R Z7072 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z163,Z3670,Z7314,Z163⟩,⟨(R u84 Z901 84),Z4772,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z6534 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3885,(R (R Z7464 u44 44) u108 108),(R u7 Z343 7)⟩,⟨Z1088,(R (R Z4901 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1899,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1899,Z1899⟩,⟨(R (R u54 Z2795 54) u56 56),Z6785,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨Z535,Z4266,Z7641,Z535⟩,⟨Z1288,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1288,Z1288⟩,⟨Z2074,(R (R Z5814 u56 56) u120 120),Z2074,Z2074⟩,⟨Z3115,Z6943,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z742 71),(R Z4551 u127 127),(R (R Z7793 u44 44) u108 108),(R u71 Z742 71)⟩,⟨(R u93 Z1476 93),(R (R Z5310 u56 56) u120 120),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2339,(R (R Z6086 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3445,(R Z7153 u99 99),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7165,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z4577 u56 56) u120 120),(R (R Z7808 u44 44) u108 108),(R u71 Z751 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5321 u114 114),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2347 u125 125),Z6114,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u84 Z181 84),Z3708,Z7327,(R u84 Z181 84)⟩,⟨Z917,(R Z4778 u114 114),Z917,Z917⟩,⟨Z1715,(R (R (R Z5496 u56 56) u114 114) u120 120),Z1715,Z1715⟩,⟨(R u54 Z2572 54),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z364 71),Z3915,(R (R (R Z7470 u44 44) u99 99) u108 108),(R u71 Z364 71)⟩,⟨Z1104,(R Z4928 u78 78),Z1104,Z1104⟩,⟨Z1909,(R Z5716 u127 127),Z1909,Z1909⟩,⟨Z2840,Z6790,Z2840,Z2840⟩⟩,⟨⟨Z544,Z4282,(R Z7668 u99 99),Z544⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5044 u56 56) u78 78) u114 114) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R (R Z5820 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3123 u108 108),(R (R Z6955 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z7200,(R u65 Z26 65)⟩,⟨Z778,(R (R Z4639 u56 56) u120 120),(R (R Z7838 u44 44) u108 108),Z778⟩,⟨(R Z1574 u29 29),Z5382,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2415,Z6282,Z2415,Z2415⟩⟩,⟨⟨Z261,Z3758,(R Z7370 u99 99),Z261⟩,⟨(R u84 Z997 84),(R Z4832 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1761 u114 114),(R (R Z5622 u56 56) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2640,(R Z6650 u99 99),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z422 65),Z4014,Z7510,(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R (R Z4951 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1955,Z5748,Z1955,Z1955⟩,⟨(R u57 Z2946 57),(R Z6846 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z580,Z4338,(R (R Z7727 u44 44) u108 108),Z580⟩,⟨(R Z1362 u28 28),(R (R Z5205 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R (R Z7261 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z810 u78 78),(R (R Z4691 u114 114) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5405 u56 56) u114 114) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),Z6394,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3800,Z7406,(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),Z4860,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,(R (R Z5647 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2680,Z6715,Z2680,Z2680⟩⟩,⟨⟨Z469,(R Z4082 u78 78),(R (R Z7562 u44 44) u108 108),Z469⟩,⟨Z1196,(R Z5004 u78 78),Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z5775 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6876,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4459 u56 56) u120 120),(R (R Z7753 u28 28) u99 99),(R u93 Z641 93)⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨Z2189,(R (R Z5863 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3355,(R (R Z7033 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,Z7293,(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,(R Z4730 u127 127),Z864,Z864⟩,⟨Z1656,Z5469,Z1656,Z1656⟩,⟨(R Z2503 u108 108),(R (R Z6478 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R Z7444 u28 28),(R u71 Z332 71)⟩,⟨Z1056,Z4885,Z1056,Z1056⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5690 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2764,Z6758,Z2764,Z2764⟩⟩,⟨⟨Z503,Z4212,(R Z7612 u99 99),Z503⟩,⟨(R u57 Z1245 57),(R Z5025 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,(R (R Z5799 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u121 Z3059 121),(R Z6925 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4510 u127 127),(R (R Z7772 u44 44) u108 108),(R u7 Z714 7)⟩,⟨Z1432,(R Z5292 u114 114),Z1432,Z1432⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6002 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z7080,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z7176,(R u1 Z12 1)⟩,⟨Z762,(R Z4586 u127 127),(R (R (R Z7819 u44 44) u99 99) u108 108),Z762⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5346 u114 114),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2386 126),Z6134,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3715,(R Z7333 u28 28),(R u84 Z187 84)⟩,⟨(R Z938 u20 20),Z4787,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,(R Z5502 u127 127),Z1729,Z1729⟩,⟨(R Z2584 u58 58),Z6582,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3963 u56 56) u120 120),Z7477,(R u71 Z368 71)⟩,⟨Z1114,(R Z4933 u78 78),Z1114,Z1114⟩,⟨Z1920,(R Z5726 u114 114),Z1920,Z1920⟩,⟨(R Z2849 u56 56),(R (R Z6802 u44 44) u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z548,(R (R Z4301 u56 56) u120 120),(R Z7691 u28 28),Z548⟩,⟨Z1326,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1326,Z1326⟩,⟨(R u57 Z2089 57),(R Z5826 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R (R Z6967 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7220 u99 99),(R u65 Z30 65)⟩,⟨Z790,(R Z4647 u127 127),(R (R Z7849 u44 44) u108 108),Z790⟩,⟨(R u93 Z1582 93),(R (R Z5387 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2426,Z6330,Z2426,Z2426⟩⟩,⟨⟨Z270,Z3763,(R Z7380 u99 99),Z270⟩,⟨(R u84 Z1001 84),(R Z4837 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1767,Z5633,Z1767,Z1767⟩,⟨Z2652,Z6666,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z431 65),(R Z4027 u114 114),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,Z5753,Z1965,Z1965⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z589,(R (R Z4358 u56 56) u120 120),(R (R (R Z7737 u28 28) u44 44) u108 108),Z589⟩,⟨(R Z1366 u28 28),(R Z5216 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5848,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3323,(R Z6999 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3611,(R Z7272 u99 99),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R (R Z4700 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1640,(R (R Z5415 u56 56) u120 120),Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6414,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3824,(R Z7413 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),(R Z4867 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R (R Z5660 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2700,Z6732,Z2700,Z2700⟩⟩,⟨⟨Z481,(R (R Z4098 u78 78) u114 114),(R Z7588 u28 28),Z481⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5009 u56 56) u78 78) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),(R Z5782 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,Z4470,(R Z7757 u28 28),Z654⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨(R Z2210 u44 44),(R (R Z5869 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R Z7058 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,Z7299,(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R Z4742 u78 78),Z884,Z884⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6502,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R Z7448 u28 28),(R u7 Z336 7)⟩,⟨(R u93 Z1067 93),(R Z4889 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1870 u108 108),(R (R (R Z5695 u56 56) u114 114) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6766,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z518,(R Z4232 u114 114),(R Z7616 u99 99),Z518⟩,⟨(R u121 Z1270 121),(R (R Z5030 u78 78) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u56 56),(R (R (R Z5804 u56 56) u114 114) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6930,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4530 u114 114),(R Z7779 u99 99),(R u7 Z722 7)⟩,⟨Z1436,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1436,Z1436⟩,⟨(R Z2321 u61 61),Z6018,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,Z7112,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7182,(R u1 Z17 1)⟩,⟨Z770,(R Z4598 u114 114),(R (R (R Z7823 u44 44) u99 99) u108 108),Z770⟩,⟨(R u126 Z1544 126),Z5365,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,Z6162,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,Z7347,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z4796 u56 56) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1740,(R Z5592 u114 114),Z1740,Z1740⟩,⟨Z2623,(R Z6602 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3986,(R (R Z7484 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R Z1126 u118 118),(R Z4942 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z6814 u44 44) u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4306,(R Z7698 u99 99),(R (R Z570 u28 28) u44 44)⟩,⟨Z1337,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1337,Z1337⟩,⟨(R u57 Z2100 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z6980,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7244 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z802,Z4666,Z802,Z802⟩,⟨(R u93 Z1591 93),(R (R Z5394 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2432,Z6350,Z2432,Z2432⟩⟩,⟨⟨(R Z294 u78 78),Z3780,Z7390,(R Z294 u78 78)⟩,⟨(R u84 Z1005 84),Z4841,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1773,(R Z5637 u127 127),Z1773,Z1773⟩,⟨(R Z2662 u99 99),Z6686,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z446,Z4042,(R (R Z7542 u44 44) u108 108),Z446⟩,⟨(R u71 Z1167 71),(R Z4987 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u118 118),(R Z5760 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),Z6861,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4426,(R Z7743 u28 28),(R Z596 u108 108)⟩,⟨Z1374,Z5236,Z1374,Z1374⟩,⟨Z2167,(R Z5853 u114 114),Z2167,Z2167⟩,⟨Z3333,(R (R Z7012 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7276 u99 99),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R (R Z4711 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1646,(R (R Z5440 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2482,Z6430,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z324 71),Z3835,Z7420,(R u71 Z324 71)⟩,⟨(R u84 Z1021 84),Z4871,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1837,Z5672,Z1837,Z1837⟩,⟨(R (R Z2713 u114 114) u120 120),Z6743,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4114 u78 78),(R Z7594 u28 28),(R Z488 u78 78)⟩,⟨(R u84 Z1219 84),(R Z5017 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),(R Z5788 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6902,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4490 u114 114),(R Z7762 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1424,(R (R Z5274 u56 56) u120 120),Z1424,Z1424⟩,⟨(R (R Z2236 u99 99) u108 108),Z5958,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3382,Z7063,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z156,Z3661,(R (R Z7303 u44 44) u108 108),Z156⟩,⟨(R u84 Z891 84),(R Z4749 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),(R (R Z5485 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6522,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3881,(R Z7452 u28 28),(R u7 Z340 7)⟩,⟨Z1079,Z4894,Z1079,Z1079⟩,⟨Z1893,(R (R Z5702 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6775 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z525,Z4246,(R (R Z7628 u44 44) u108 108),Z525⟩,⟨(R u121 Z1277 121),(R (R Z5035 u78 78) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,Z5809,Z2067,Z2067⟩,⟨Z3102,(R Z6939 u99 99),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4542 u56 56) u120 120),(R (R Z7787 u44 44) u108 108),(R u71 Z736 71)⟩,⟨(R u84 Z1440 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2332,Z6058,Z2332,Z2332⟩,⟨Z3439,(R Z7135 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7190,(R u65 Z21 65)⟩,⟨Z774,(R Z4618 u127 127),(R (R (R Z7829 u44 44) u99 99) u108 108),Z774⟩,⟨Z1560,(R Z5376 u114 114),Z1560,Z1560⟩,⟨Z2408,Z6214,Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3741,(R Z7356 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z4809,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1753,(R (R Z5605 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2633,(R Z6634 u99 99),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z402 1),Z4003,(R (R Z7497 u44 44) u108 108),(R u1 Z402 1)⟩,⟨(R u7 Z1135 7),(R (R Z4946 u78 78) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,(R Z5741 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z574,Z4322,(R (R (R Z7714 u44 44) u99 99) u108 108),Z574⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨(R u121 Z2119 121),(R Z5838 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),Z6990,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R (R (R Z7253 u28 28) u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z806 u78 78),(R (R (R Z4682 u56 56) u114 114) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5400 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),(R Z6374 u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R Z298 u78 78),Z3792,(R (R Z7394 u44 44) u108 108),(R Z298 u78 78)⟩,⟨(R u84 Z1009 84),Z4847,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1790,(R Z5641 u114 114),Z1790,Z1790⟩,⟨Z2666,Z6702,Z2666,Z2666⟩⟩,⟨⟨Z453,(R Z4062 u78 78),(R Z7549 u99 99),Z453⟩,⟨(R u71 Z1174 71),(R (R Z4996 u78 78) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R Z5767 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z6866 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4447 u114 114),(R (R Z7749 u28 28) u99 99),(R Z620 u29 29)⟩,⟨Z1384,(R (R Z5244 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2185 u108 108),(R (R Z5859 u114 114) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3341,(R (R Z7023 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R Z7287 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),(R (R Z4722 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1652,(R Z5458 u114 114),Z1652,Z1652⟩,⟨Z2495,Z6446,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R Z7437 u99 99),(R u71 Z328 71)⟩,⟨(R Z1049 u29 29),(R Z4877 u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1857,(R Z5679 u127 127),Z1857,Z1857⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨(R Z492 u78 78),Z4194,(R (R Z7601 u44 44) u108 108),(R Z492 u78 78)⟩,⟨(R Z1232 u120 120),(R Z5021 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R (R Z4502 u56 56) u120 120),(R Z7766 u28 28),Z705⟩,⟨(R u84 Z1428 84),(R Z5284 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5986,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3388,Z7074,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3689,(R (R Z7316 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),Z4773,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),(R (R Z5491 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),(R Z6538 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3886,Z7465,(R u7 Z344 7)⟩,⟨(R u54 Z1089 54),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1900,(R Z5707 u127 127),Z1900,Z1900⟩,⟨Z2825,(R Z6786 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z538,Z4270,(R Z7646 u28 28),Z538⟩,⟨Z1296,(R Z5040 u78 78),Z1296,Z1296⟩,⟨(R Z2077 u120 120),(R (R (R Z5815 u56 56) u120 120) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),Z6944,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z745 71),Z4554,(R Z7798 u99 99),(R u71 Z745 71)⟩,⟨(R u93 Z1481 93),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2342 u125 125),Z6090,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R (R (R Z7154 u44 44) u99 99) u108 108),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R (R Z7167 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z754,(R (R Z4578 u56 56) u120 120),Z7810,Z754⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5324 u56 56) u120 120),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6118,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,(R (R Z7328 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z928,(R (R Z4781 u56 56) u120 120),Z928,Z928⟩,⟨Z1723,(R Z5497 u114 114),Z1723,Z1723⟩,⟨(R u54 Z2573 54),(R Z6558 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3923,(R Z7471 u99 99),(R u71 Z365 71)⟩,⟨Z1105,(R Z4930 u78 78),Z1105,Z1105⟩,⟨Z1911,Z5718,Z1911,Z1911⟩,⟨Z2842,Z6791,Z2842,Z2842⟩⟩,⟨⟨Z545,(R Z4290 u114 114),(R (R (R Z7669 u44 44) u99 99) u108 108),Z545⟩,⟨Z1316,(R (R Z5045 u78 78) u114 114),Z1316,Z1316⟩,⟨(R Z2082 u120 120),Z5821,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),Z6957,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7208 u99 99),(R u65 Z27 65)⟩,⟨Z779,(R (R Z4640 u56 56) u120 120),(R (R Z7843 u44 44) u108 108),Z779⟩,⟨(R Z1579 u29 29),Z5383,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2417,Z6294,Z2417,Z2417⟩⟩,⟨⟨Z267,Z3759,(R Z7377 u99 99),Z267⟩,⟨(R u84 Z998 84),Z4834,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1762 u114 114),(R (R Z5629 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2643,Z6654,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z424 65),Z4018,(R (R Z7518 u44 44) u108 108),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z4956 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R (R Z5750 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6847 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z583,(R Z4346 u114 114),(R (R Z7728 u44 44) u108 108),Z583⟩,⟨(R Z1363 u28 28),Z5212,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z6996 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7262,(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R (R Z4697 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1633,(R (R Z5407 u114 114) u127 127),Z1633,Z1633⟩,⟨(R Z2453 u127 127),Z6398,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3810,(R (R Z7407 u44 44) u108 108),(R u7 Z316 7)⟩,⟨(R u84 Z1014 84),(R Z4862 u114 114),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1822,(R (R Z5650 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R Z2689 u20 20) u56 56),Z6716,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z470,(R Z4086 u78 78),(R (R Z7563 u44 44) u108 108),Z470⟩,⟨(R Z1203 u20 20),(R Z5005 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R (R Z6878 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z644 93),Z4462,(R Z7754 u28 28),(R u93 Z644 93)⟩,⟨Z1390,Z5260,Z1390,Z1390⟩,⟨Z2202,(R (R Z5866 u56 56) u120 120),Z2202,Z2202⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,Z7294,(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R Z4734 u78 78),Z873,Z873⟩,⟨Z1657,(R (R Z5470 u56 56) u120 120),Z1657,Z1657⟩,⟨(R Z2505 u108 108),Z6482,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z333 71),Z3862,(R Z7445 u28 28),(R u71 Z333 71)⟩,⟨(R u93 Z1058 93),(R (R Z4886 u56 56) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1867 u99 99),Z5691,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6760 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z512,Z4214,(R Z7613 u99 99),Z512⟩,⟨(R u57 Z1250 57),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2053 u56 56),Z5800,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3060 121),Z6926,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4515,(R Z7776 u99 99),(R u7 Z716 7)⟩,⟨Z1433,(R (R Z5295 u56 56) u120 120),Z1433,Z1433⟩,⟨(R (R Z2318 u46 46) u61 61),Z6006,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R (R Z7091 u44 44) u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R Z7178 u28 28),(R u1 Z14 1)⟩,⟨Z764,(R Z4587 u127 127),(R Z7820 u99 99),Z764⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5349 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2388 126),(R Z6142 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z189,Z3716,Z7337,Z189⟩,⟨(R Z940 u20 20),Z4791,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1733,(R (R Z5503 u56 56) u120 120),Z1733,Z1733⟩,⟨Z2613,(R (R Z6586 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),Z3967,(R (R Z7479 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1119,(R (R (R Z4934 u56 56) u78 78) u120 120),Z1119,Z1119⟩,⟨Z1921,(R (R Z5729 u56 56) u120 120),Z1921,Z1921⟩,⟨Z2863,Z6803,Z2863,Z2863⟩⟩,⟨⟨Z551,(R (R Z4302 u56 56) u120 120),(R (R (R Z7693 u28 28) u44 44) u108 108),Z551⟩,⟨Z1328,(R (R (R Z5051 u56 56) u78 78) u120 120),Z1328,Z1328⟩,⟨(R u57 Z2091 57),(R (R Z5827 u114 114) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3206 126),(R Z6972 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R (R Z7223 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z791,(R Z4651 u114 114),(R (R Z7850 u44 44) u108 108),Z791⟩,⟨Z1584,(R Z5389 u127 127),Z1584,Z1584⟩,⟨Z2428,(R (R Z6334 u44 44) u108 108),Z2428,Z2428⟩⟩,⟨⟨Z285,Z3764,(R Z7381 u99 99),Z285⟩,⟨(R u84 Z1002 84),Z4838,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1768,Z5634,Z1768,Z1768⟩,⟨Z2657,(R (R Z6674 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z436,Z4030,(R Z7528 u28 28),Z436⟩,⟨(R u71 Z1161 71),(R Z4980 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1968,Z5754,Z1968,Z1968⟩,⟨(R u121 Z2952 121),(R Z6856 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z593,(R (R Z4360 u56 56) u120 120),(R Z7738 u28 28),Z593⟩,⟨Z1370,(R (R Z5219 u56 56) u120 120),Z1370,Z1370⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5850 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3325,(R Z7000 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3612,(R Z7273 u99 99),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z4702,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1641,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1641,Z1641⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6418,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3825,(R Z7416 u99 99),(R u71 Z320 71)⟩,⟨(R u84 Z1018 84),Z4868,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,Z5661,Z1830,Z1830⟩,⟨(R u84 Z2701 84),Z6733,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z482,(R (R Z4099 u78 78) u114 114),(R (R Z7590 u28 28) u99 99),Z482⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5010 u78 78),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),(R (R Z5783 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6894 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,Z4474,(R (R (R Z7759 u28 28) u44 44) u108 108),Z657⟩,⟨Z1421,(R Z5267 u127 127),Z1421,Z1421⟩,⟨(R Z2212 u44 44),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,Z7060,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R Z7300 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z4745 u78 78) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z5477,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6506 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1072,(R Z4890 u114 114),Z1072,Z1072⟩,⟨Z1871,(R Z5696 u114 114),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6767,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z519,(R (R Z4241 u56 56) u120 120),(R (R Z7619 u44 44) u108 108),Z519⟩,⟨(R u121 Z1271 121),(R Z5032 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2057,(R (R Z5806 u114 114) u127 127),Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6931,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4531 u114 114),(R Z7781 u99 99),(R u7 Z723 7)⟩,⟨(R u84 Z1437 84),(R Z5301 u114 114),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2323,Z6022,Z2323,Z2323⟩,⟨Z3430,(R (R Z7124 u44 44) u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R Z7184 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z771,Z4602,(R Z7825 u99 99),Z771⟩,⟨Z1553,(R Z5367 u114 114),Z1553,Z1553⟩,⟨Z2404,Z6190,Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R (R Z7349 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z4798 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,(R (R Z5595 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2626,Z6610,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z392 1),Z3990,(R (R Z7485 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R Z1127 u118 118),(R Z4943 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1927 54),(R Z5737 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2874 u120 120),Z6833,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4310 u127 127),(R Z7705 u99 99),(R (R Z571 u28 28) u44 44)⟩,⟨Z1338,(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z1338,Z1338⟩,⟨(R u121 Z2112 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6985 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7248 u28 28),Z35⟩,⟨Z803,(R Z4670 u127 127),Z803,Z803⟩,⟨(R Z1604 u127 127),Z5395,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,Z6358,Z2434,Z2434⟩⟩,⟨⟨(R Z295 u78 78),Z3784,Z7391,(R Z295 u78 78)⟩,⟨(R u84 Z1006 84),Z4842,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1782,(R Z5638 u114 114),Z1782,Z1782⟩,⟨(R Z2663 u99 99),(R (R Z6690 u44 44) u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z447,(R Z4046 u127 127),Z7543,Z447⟩,⟨(R u71 Z1169 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u118 118),Z5761,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),(R Z6863 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4427,(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z597 u108 108)⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨Z2171,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2171,Z2171⟩,⟨Z3334,(R Z7017 u99 99),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R (R Z7279 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),(R (R Z4712 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1649,(R (R Z5451 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2488,(R (R Z6434 u44 44) u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z325 71),Z3837,Z7421,(R u71 Z325 71)⟩,⟨(R u84 Z1022 84),(R (R Z4873 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1839 u44 44),Z5673,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2719,(R (R Z6744 u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4118 u78 78) u127 127),(R Z7595 u28 28),(R Z489 u78 78)⟩,⟨(R u84 Z1220 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R Z5790 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R Z6910 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4494,(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5276 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5962,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3384,(R (R Z7064 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3663,Z7305,Z159⟩,⟨(R u84 Z892 84),(R (R Z4750 u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6526,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3882,(R (R Z7457 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u54 Z1080 54),(R (R Z4895 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1894,(R Z5704 u127 127),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6778,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z526,Z4254,(R Z7636 u99 99),Z526⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5036 u78 78) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2069,(R Z5810 u127 127),Z2069,Z2069⟩,⟨Z3104,Z6941,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4543 u56 56) u120 120),(R (R Z7791 u44 44) u108 108),(R u71 Z739 71)⟩,⟨Z1443,(R Z5306 u127 127),Z1443,Z1443⟩,⟨Z2334,(R Z6062 u28 28),Z2334,Z2334⟩,⟨Z3441,(R (R Z7141 u44 44) u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7192 u28 28),(R u65 Z22 65)⟩,⟨Z775,(R Z4619 u127 127),(R Z7831 u99 99),Z775⟩,⟨Z1562,Z5378,Z1562,Z1562⟩,⟨Z2409,(R (R Z6218 u44 44) u108 108),Z2409,Z2409⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4810 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨Z2634,(R (R (R Z6638 u44 44) u99 99) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z4006,(R Z7505 u99 99),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z4947 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1940 54),(R (R Z5742 u114 114) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2940 57),(R Z6843 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z575,Z4326,(R (R Z7719 u44 44) u108 108),Z575⟩,⟨Z1355,Z5200,Z1355,Z1355⟩,⟨(R u121 Z2121 121),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3303 126),(R Z6992 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7254 u28 28),(R u1 Z39 1)⟩,⟨(R Z807 u78 78),(R (R (R Z4683 u56 56) u114 114) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5402 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2449,Z6382,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z303 7),Z3793,Z7396,(R u7 Z303 7)⟩,⟨(R u84 Z1010 84),(R Z4848 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R (R Z5642 u114 114) u127 127),Z1791,Z1791⟩,⟨Z2668,Z6706,Z2668,Z2668⟩⟩,⟨⟨Z456,(R Z4070 u78 78),(R Z7550 u99 99),Z456⟩,⟨(R u71 Z1175 71),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6867 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z621,Z4450,(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),Z621⟩,⟨Z1385,(R Z5246 u127 127),Z1385,Z1385⟩,⟨(R Z2186 u108 108),(R (R (R Z5860 u56 56) u114 114) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,(R (R Z7027 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3627,(R (R Z7288 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),(R (R Z4723 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1653,(R (R Z5461 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2500,(R Z6454 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z329 71),Z3858,Z7439,(R u71 Z329 71)⟩,⟨(R u93 Z1051 93),(R (R Z4880 u56 56) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1860,Z5680,Z1860,Z1860⟩,⟨Z2735,Z6753,Z2735,Z2735⟩⟩,⟨⟨Z493,Z4195,Z7602,Z493⟩,⟨Z1235,(R Z5022 u78 78),Z1235,Z1235⟩,⟨Z2035,(R Z5795 u127 127),Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z6920,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4503 u56 56) u120 120),(R Z7767 u28 28),(R u7 Z707 7)⟩,⟨(R u84 Z1429 84),(R Z5286 u114 114),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2241 u99 99),(R Z5990 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3390,(R Z7075 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3691,Z7320,(R Z165 u20 20)⟩,⟨(R u84 Z904 84),Z4774,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1706 u99 99),Z5492,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2556 u114 114),(R (R Z6542 u28 28) u99 99),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z361 71),Z3895,Z7466,(R u71 Z361 71)⟩,⟨(R u54 Z1092 54),(R Z4921 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1902,(R Z5711 u114 114),Z1902,Z1902⟩,⟨Z2836,Z6787,Z2836,Z2836⟩⟩,⟨⟨Z540,Z4271,(R (R (R Z7648 u28 28) u44 44) u108 108),Z540⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5041 u78 78) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2078,(R Z5816 u127 127),Z2078,Z2078⟩,⟨Z3119,Z6947,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z746 71),(R Z4566 u114 114),(R (R (R Z7799 u44 44) u99 99) u108 108),(R u71 Z746 71)⟩,⟨(R u93 Z1487 93),(R Z5312 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2344 u125 125),Z6094,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R Z7156 u99 99),Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38766 ok38766)
