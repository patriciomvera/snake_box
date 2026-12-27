import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 8191327237512327004198) (lf 90117)) (node (lf 53330676293663) (lf 1008926172627337306) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953452704) (lf 8486511179185817124916) (lf 12953452704) (lf 12953452704)) (node (lf 53332689952801) (lf 1103512761730449446) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 127005875298467) (lf 123155772080156) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 1117009263874179130) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1908841) (lf 7969741112153366380552) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1116998268757737512) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 16107044964) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587504) (lf 8560289126291302236172) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118757994446996) (lf 12214919222) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362526773) (lf 123156845821996) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043093) (lf 1103463281961631756) (lf 136903762043093) (lf 136903762043093)) (node (lf 210014640521278) (lf 8191102050933888303130) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597573) (lf 3408183) (lf 8560226095687728234544) (lf 1597573)) (node (lf 123708011454621) (lf 954848888546983964) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021443) (lf 7896071254737473241142) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013430876934635680) (lf 1103500669249847366) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 9150620974244193681436) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 136352327729216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355549880550) (lf 8781623031379431981064) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1220629) (lf 1116978478823964700) (lf 1220629) (lf 1220629)) (node (lf 131954281685164) (lf 981901273039798312) (lf 131954281685164) (lf 131954281685164)) (node (lf 12544308436063486623812) (lf 9150566961834990714964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023635) (lf 8560036929110215540756) (lf 2023635) (lf 2023635))) (node (node (lf 981871590655615114) (lf 123154631229498) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11584834534455804051498) (lf 7822239241346715402292) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350171) (lf 1103512759985618956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 8560027928508030550048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8781695132953935151192) (lf 1409392645)) (node (lf 11476983971) (lf 7527082315773431414812) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 8855392018564662329398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604255219358924836) (lf 7969624018563054534664) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 647215) (lf 3408241) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 12080021544) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 9150666030031676768320) (lf 14966989007) (lf 14966989007)) (node (lf 1941677) (lf 8559955859918876213260) (lf 1941677) (lf 1941677))) (node (node (lf 14295670933) (lf 131948911853579) (lf 14295670933) (lf 14295670933)) (node (lf 3557187605) (lf 1035951066443415592) (lf 3557187605) (lf 3557187605)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 13691347020) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 7896071253637961613364) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1103490770423824406) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7010510435711887654948) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 10469457948) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256455500821782538) (lf 963875879145439290) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805324288199) (lf 6125039683181291503624) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 475176) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771728) (lf 119861129461846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856913489) (lf 8560009903114404757516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 819754097556504628) (lf 100615985488019) (lf 100615985488019)) (node (lf 7986405415) (lf 810742497637990444) (lf 7986405415) (lf 7986405415)) (node (lf 135804116066455) (lf 1103466580228128776) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147481) (lf 8560172038198548529174) (lf 8121147481) (lf 8121147481))) (node (node (lf 4228112407) (lf 1117004867103031372) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550622) (lf 7896161325630509187124) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195735) (lf 1103486373316771876) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 8781623046772594769956) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 8560081977201117233194) (lf 548871)) (node (lf 10625756967207516225564) (lf 136348770959460) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033746499) (lf 1080962874132430900) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 1103500667773452336) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 3440987) (lf 614411) (lf 614411)) (node (lf 126456052375686) (lf 136349911810076) (lf 126456052375686) (lf 126456052375686)) (node (lf 121510062301387) (lf 1117015860944044090) (lf 121510062301387) (lf 121510062301387)) (node (lf 66528037642343) (lf 7231916385199915925512) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 85771235426332) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 14630469672) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 136355548954736) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 6125012668180596998164) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 954863185621057590) (lf 1269787) (lf 1269787)) (node (lf 8120705079) (lf 136350985551916) (lf 8120705079) (lf 8120705079)) (node (lf 16711885015) (lf 1103472078054785036) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 7453340374375221149722) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3227961) (lf 7969876249829001691198) (lf 1204363)) (node (lf 8265006124671624773776) (lf 1035913683047612444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940561512599404548) (lf 117659958689846) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778806307) (lf 1103500669518282826) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552835717) (lf 3359079) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046766629) (lf 864785690750451752) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 8265096213702441074752) (lf 5436465227) (lf 5436465227)) (node (lf 16644964585) (lf 5903624713299868942348) (lf 16644964585) (lf 16644964585))) (node (node (lf 46731190509573) (lf 105557411561483) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 1080980466318344232) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1080980466318475348) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 7969849205141493235732) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 12886040640) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834533905444192282) (lf 918833285130829876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 1103472078591655956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8191147090228696973344) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 810733701544968220) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 8486466144289054965814) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029942616103) (lf 6051207670890045292552) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (node (lf 33538393350187) (lf 1008905279020367912) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 123158993305676) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 8559964867118130970636) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 136348770959400) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 131948912345128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 9150666044325327929434) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974935) (lf 8560027923010472411158) (lf 974935) (lf 974935))) (node (node (lf 990879889489084564) (lf 14362435670) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592311) (lf 116560312827956) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1103469879971020826) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 8560036937906308562980) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 98967120789636) (lf 85768618328092) (lf 98967120789636) (lf 98967120789636)) (node (lf 120410282221763) (lf 14227767354) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 123151745237032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353743) (lf 131955757547606) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662138960) (lf 8191102043237306908684) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805764245) (lf 12080734260) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 11543199788) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 1103475376321282056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708437736) (lf 8560262110191096102934) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10805829783) (lf 1008922873824018516) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 8855392017465150701620) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162911) (lf 1103496268921569316) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178789) (lf 7969786164642314584102) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 7969849220534656024624) (lf 286739)) (node (lf 106113677910173) (lf 1117024658312331376) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 9150666023434607001652) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 1103496270666399806) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1663115) (lf 3244383) (lf 1663115) (lf 1663115)) (node (lf 22542605918217) (lf 9150539909450900865052) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 112163071557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227497) (lf 7969849198544423469064) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 864776899690758172) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191848) (lf 16107044904) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134467) (lf 9150593979034708475980) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8559982885914686996500) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 1008906381418037302) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120606761) (lf 9150566939844758159404) (lf 8120606761) (lf 8120606761)) (node (lf 16711950553) (lf 1103486371706159116) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 7969885237237047148570) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8191327254005001420868) (lf 1597587)) (node (lf 3422855203) (lf 6715389547731715719196) (lf 3422855203) (lf 3422855203)) (node (lf 954875284410613892) (lf 126456051843126) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859779) (lf 1103512764549021776) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727649128457) (lf 963864884028997672) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 963875880085143616) (lf 5302214727) (lf 5302214727)) (node (lf 15235375275) (lf 6493920523659648335884) (lf 15235375275) (lf 15235375275))) (node (node (lf 10537312403) (lf 327691) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 1035945568885194792) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 9150666041026793046100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958565) (lf 8560226080294565445652) (lf 958565) (lf 958565))) (node (node (lf 33537319477269) (lf 1008911876090232839) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 1008905279020417076) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253801626) (lf 1103509461987557396) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 819740897981153308) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 8855419040162426601526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302663) (lf 3473779) (lf 1302663) (lf 1302663)) (node (lf 11068316686594672508964) (lf 1116991671687872552) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8781650092566125297862) (lf 136353133035596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 6272586616372495335436) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044239291965446) (lf 11543863340) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098977826827436180) (lf 1117024657037197352) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415303) (lf 9150621011627589025888) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8560036930209727168534) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 15033524320) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 12080414772) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 1103472079396962336) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 7674701308757696561188) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 7822284264148849655836) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698537163) (lf 15435874362) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 7969732104954111623176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 136347495383080) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 126458467762266) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 8560081960708442816524) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942551) (lf 981883684142137396) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 1116987273641410604) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1103490769484300296) (lf 53332287348821) (lf 53332287348821)) (node (lf 25502318652) (lf 6125039693076896153626) (lf 25502318652) (lf 25502318652))) (node (node (lf 12819095707) (lf 1117009263874179079) (lf 12819095707) (lf 12819095707)) (node (lf 4362575905) (lf 963869283015376948) (lf 4362575905) (lf 4362575905)) (node (lf 8265145767599913156766) (lf 1103512761596231716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211559) (lf 8191210143922015158310) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 7969885249331675054128) (lf 1106053)) (node (lf 12953329821) (lf 85765799608348) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1080963973643714614) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764496) (lf 1103496271069052996) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 9150566931048665137180) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510062301325) (lf 123158187999296) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282196222757368004648) (lf 8560181037701221892104) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14161207443) (lf 963856091224653852) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 1035940071326973992) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 1116992772206690358) (lf 120407194837147) (lf 120407194837147)) (node (lf 1405189058061565992) (lf 9150666019036560490540) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1558297154224275530) (lf 1103496267310956556) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 8781623041275036631066) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3244351) (lf 8191327255104513048646) (lf 872488965)) (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 8486421108292781178934) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134604255219359170628) (lf 1103512766159634536) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1008911876358930496) (lf 7449731143) (lf 7449731143)) (node (lf 129757540335786) (lf 7453151215494289850380) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12147990677) (lf 123154631229480) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 119853479051304) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 2007253) (lf 8781695095570539806740) (lf 2007253) (lf 2007253))) (node (node (lf 10478020867438799912972) (lf 1116998269764829248) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094074925) (lf 1116991671687921716) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 1103473178237517846) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 8560262115688654241824) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 7896026204447548293148) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466157489704943750) (lf 1035927976699265078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 6125012661583527231496) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 954863182198259752) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 14227898452) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058063) (lf 6051252709085342334988) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429642899) (lf 1008900883859898412) (lf 14429642899) (lf 14429642899)) (node (lf 3691405335) (lf 7822230229749414133804) (lf 3691405335) (lf 3691405335)) (node (lf 118211661586583) (lf 1117024657037197412) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 8560081966206000955414) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 16107266160) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 918833286741590068) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338079) (lf 1103503965234642976) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 8560199067492894195748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188972292462395396) (lf 3359063) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1080976068271767610) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 7010510420318724866056) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 963875879145439272) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 126458870415456) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 8191210129628363997196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563844233) (lf 864791188308672519) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974220161190) (lf 112161729380396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054346977364) (lf 1103503963624030216) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16376496348) (lf 7969714100451206758426) (lf 16376496348) (lf 16376496348))) (node (node (lf 14966841503) (lf 981902375571374166) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 8265123228703135580212) (lf 106115624206496) (lf 106115624206496)) (node (lf 1004422578034032798) (lf 1103492970520854566) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326247) (lf 8560181054193896308774) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 8560262118987189125158) (lf 155653)) (node (lf 53330676293661) (lf 1117012563684425818) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1103486373719425066) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 106507) (lf 3342681) (lf 106507) (lf 106507)) (node (lf 100066766635142) (lf 10469802012) (lf 100066766635142) (lf 100066766635142)) (node (lf 1495237412451287052) (lf 1117010363385823290) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454243941) (lf 8191102041038283653128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7674638256168252833928) (lf 100064886702087) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 13690830888) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 16643981412) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919390896) (lf 8559964871516177481748) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118757323341960) (lf 12214255627) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691421737) (lf 11543543852) (lf 3691421737) (lf 3691421737)) (node (lf 14564384981) (lf 1103464381473275916) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 8560036932408750424090) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3424567) (lf 8560262124484747264048) (lf 1204359)) (node (lf 12953329809) (lf 963856087935942684) (lf 12953329809) (lf 12953329809)) (node (lf 55531042086981) (lf 9150449851752004452406) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1103509465343000646) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 9150666010240467468316) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 8855355995265201438784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108036326) (lf 8560289124092278980616) (lf 16108036326) (lf 16108036326))) (node (node (lf 29139004465171) (lf 94567328481320) (lf 29139004465171) (lf 29139004465171)) (node (lf 131953275011216) (lf 1008922871206674472) (lf 131953275011216) (lf 131953275011216)) (node (lf 12544308436063486623764) (lf 1008922871475208276) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023603) (lf 8560054943508725055508) (lf 2023603) (lf 2023603))) (node (node (lf 981870491076804746) (lf 12885426183) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11584834534455804051482) (lf 7896026217641687826484) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439179) (lf 1103464382010146836) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 7969741125347505913888) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 7822230220953321111580) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504384708614) (lf 9150539923744552026166) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 3441009) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 918833285130780712) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 116561923440716) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 8781316788803793485836) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626117) (lf 131950724382760) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074917) (lf 1080987063388209192) (lf 4094074917) (lf 4094074917)) (node (lf 65427317907527) (lf 1008926170010091610) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147479) (lf 6125057705276382412822) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 14228185172) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244527) (lf 8265006135112823734324) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 1103496267982045206) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 7231871364596804927524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 954848888547131420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175256455500754599946) (lf 105559827677242) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805324288167) (lf 7969714090555602108424) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 112155286781992) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078755344) (lf 123159664394326) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856913457) (lf 7010501415318493364236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 98965375107124) (lf 118209782145171) (lf 118209782145171)) (node (lf 7986405399) (lf 8486313016404165951532) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571270) (lf 1103469878763061256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121032793) (lf 8560199059796312801302) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375596055) (lf 963886877550231636) (lf 6375596055) (lf 6375596055)) (node (lf 12819284126) (lf 8265096207105371308084) (lf 12819284126) (lf 12819284126)) (node (lf 123710025195727) (lf 1103489671851704356) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 8560289139485441769508) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 7969849217236121141290) (lf 155659)) (node (lf 10625756967207516225552) (lf 1080990363735162982) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570617411) (lf 1116991671688265780) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401054597152) (lf 1103509463866605616) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155211) (lf 3490139) (lf 1155211) (lf 1155211)) (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 131948912345146) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243881) (lf 7969786148149640167432) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 15033172008) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 7010456383720266088468) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 954863185889493046) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623145) (lf 9150503889449974857772) (lf 8120623145) (lf 8120623145)) (node (lf 136904298930389) (lf 1103473177566429196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 7969849208440028119066) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3277113) (lf 8560172060188781084734) (lf 1335435)) (node (lf 1335331) (lf 1080949679992406044) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 119858981978166) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 1103500669920936016) (lf 1892579) (lf 1892579))) (node (node (lf 112711552966797) (lf 3424615) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 11543085096) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 954868680830386240) (lf 5436465223) (lf 5436465223)) (node (lf 16040878283) (lf 6051198665889813790732) (lf 16040878283) (lf 16040878283))) (node (node (lf 46732801187861) (lf 105562444922920) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1117009263874179112) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 1117009263874310228) (lf 121510599237829) (lf 121510599237829)) (node (lf 1108019663920054450) (lf 8191210134026410508308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236557) (lf 918839886428602432) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575931) (lf 954862082686664756) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 855765300913094676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 8560081971703559094304) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 8486313007608072929308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 8855401025763917086774) (lf 127007486173379) (lf 127007486173379)) (node (lf 65427989127239) (lf 6124994647185017716744) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 98962757812264) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 13691027532) (lf 14966972615) (lf 14966972615)) (node (lf 7584211047) (lf 5903651734897633214476) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632915856606773254) (lf 810742500255236140) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 136347495727144) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1080987063388242016) (lf 119311441748167) (lf 119311441748167)) (node (lf 974903) (lf 6494001593950499291158) (lf 974903) (lf 974903))) (node (node (lf 990879889489084556) (lf 14630871130) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592287) (lf 117659824472116) (lf 4362592287) (lf 4362592287)) (node (lf 8265136760400524181660) (lf 1103472078994309146) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162395) (lf 8560054952304818077732) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 810742502000967812) (lf 1080949679992553500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980291) (lf 14362001466) (lf 13758980291) (lf 13758980291)) (node (lf 127008828350631) (lf 7231862342004387381256) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 6711361576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 136353804124246) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138928) (lf 8560036924712169029644) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659209) (lf 954862086377865268) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 954857684640153644) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 1103478674856214536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905708437720) (lf 8560289131788860375062) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12819112095) (lf 1008922874092453972) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 9150539922645040398388) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099727) (lf 1103500666968145956) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 8191147093527231856678) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 8191210149419573297200) (lf 548883)) (node (lf 12953329823) (lf 774704900767809564) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 864791188308705334) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 1103500668712976446) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 57727112241189) (lf 8043744272225569259548) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301381) (lf 116561118134336) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500738601) (lf 8560145008904202862600) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161191059) (lf 10470088732) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 16643981352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1117004865827799116) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 100064887078966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705065) (lf 1008900881242652716) (lf 8120705065) (lf 8120705065)) (node (lf 1117015867454570708) (lf 1103489670241091596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3514795) (lf 7969903251635556663322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3440955) (lf 8560262135479863541828) (lf 1597603)) (node (lf 2886000675) (lf 7084324429206577840156) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 131953610063926) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859747) (lf 1103503968992739416) (lf 1859747) (lf 1859747))) (node (node (lf 7527046286980976582794) (lf 3342697) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7046766601) (lf 1008900880973791272) (lf 7046766601) (lf 7046766601)) (node (lf 6375989323) (lf 9150548936441364922432) (lf 6375989323) (lf 6375989323)) (node (lf 130857723248842) (lf 7010429357724455305228) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 12147925139) (lf 1138728) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 1080981565829988392) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 981902373222563926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958549) (lf 8191327227616722354196) (lf 958549) (lf 958549))) (node (node (lf 10478020867438799962132) (lf 1008911876090232843) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575925) (lf 98962757861428) (lf 4362575925) (lf 4362575925)) (node (lf 990912328639266970) (lf 1103466581167652886) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 8560145022098342395936) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 7084369465202851627036) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 9150566945342316298294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 8559964864919107715080) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 3539315) (lf 1695879) (lf 1695879)) (node (lf 11068316686594672508940) (lf 100059450884136) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 13503521126143398363182) (lf 7010456379322219577356) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517546408279781031942) (lf 918828891312324652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134152566636692) (lf 7084360466799689891884) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441649815) (lf 9150666047623862812768) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 8191120063133374562326) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 1138788) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 126455917625396) (lf 4228341807) (lf 4228341807)) (node (lf 6510338135) (lf 1103489671583268896) (lf 6510338135) (lf 6510338135)) (node (lf 3326235) (lf 7969849213937586257956) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 7896071240443822080028) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 16107044922) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 8191093033839028895752) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 12885426216) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 131956025983066) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192074417) (lf 7231979437793722482700) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563860617) (lf 1008905281906409524) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 105564659515436) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1103492968507588616) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 7010483408616565243930) (lf 2007277) (lf 2007277))) (node (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 4362477601) (lf 8486466143189543338036) (lf 4362477601) (lf 4362477601)) (node (lf 1008928926708973726) (lf 1103486373450989606) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 8560145025396877279270) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 7674755358550294872112) (lf 1138821)) (node (lf 15100813469) (lf 864776894657396764) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 1116992771199549494) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 1103500669115629636) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782921) (lf 1008892085149630492) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 12885721152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860044840) (lf 7969930263337716285448) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 12013756563) (lf 981870490002604060) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1080976068271767592) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 8560009907512451268628) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 1116992772475125814) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732671016) (lf 819754092120686644) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1558297154224275482) (lf 1103500665357533196) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 8560289133987883630618) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 8560262138778398425162) (lf 1409359877)) (node (lf 11476967587) (lf 6715425576528734748700) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7896161326730020814902) (lf 1630279) (lf 1630279)) (node (lf 13134604255219359170596) (lf 5460866824533992112136) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 385035) (lf 3309935) (lf 385035) (lf 385035)) (node (lf 10994466657705893576714) (lf 819754091852234792) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 9150593972437638709312) (lf 7449862223) (lf 7449862223)) (node (lf 130857051963562) (lf 7674512144379207122956) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14295474325) (lf 9328951336) (lf 14295474325) (lf 14295474325)) (node (lf 819754100241744018) (lf 1035947767908483112) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775721031) (lf 1080981565830103126) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 7010456384819777716246) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397525) (lf 1116998268757737483) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074909) (lf 105565196386356) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 1103478675795738646) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 8560289137286418513952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 8486322014807327686684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 7010456377123196321800) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 1008906378532012072) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 126458065109076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 6125039685380314759180) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 94567328940076) (lf 12282224791) (lf 12282224791)) (node (lf 4228309031) (lf 7896017206044386557996) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 1103458883646619656) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 7969849206241004863510) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 105565935550622) (lf 8486421107193269551156) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087639) (lf 1103509462792863776) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 8560226089090658467876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972292932182022) (lf 3408215) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 88859811120682653817520134) (lf 116558702215196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1117004865827602490) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 7231871349203642138632) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940553) (lf 3441023) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 1008911876090232872) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 131956428636256) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057660081) (lf 8560172032700990390284) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942537) (lf 864791188308672523) (lf 14563942537) (lf 14563942537)) (node (lf 1107989974220161174) (lf 116559775957036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549304248486510676) (lf 1103509461182251016) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 7449862207) (lf 8191075029336124031002) (lf 7449862207) (lf 7449862207))) (node (node (lf 8191210140627843104918) (lf 1008923973335646294) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953567408) (lf 8486484157588052852788) (lf 12953567408) (lf 12953567408)) (node (lf 1843297) (lf 1103496269055787046) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 7969903258232626429990) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 8781623047872106397734) (lf 286725)) (node (lf 10625612834976808796176) (lf 1035951068926492768) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 9150593965840568942644) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 1103496269324222506) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 126455045701766) (lf 126454307012636) (lf 126455045701766) (lf 126455045701766)) (node (lf 1495239061920055308) (lf 1035951066443415610) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 66527500755045) (lf 8560036922513145774088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 105562444922887) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 14227767336) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 131956831289446) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367650955440) (lf 5903651739295679725588) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118757994446984) (lf 12214951990) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120623157) (lf 126455380754476) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930391) (lf 1103466580496564236) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 7010528444612839030810) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3178809) (lf 8781623053369664536624) (lf 1335431)) (node (lf 15100813457) (lf 1008892084880736284) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021381) (lf 112162400469046) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 1103512763877933126) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128485) (lf 810742494416699432) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 9150503900445091135552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16644907238) (lf 5534689831825006821388) (lf 16644907238) (lf 16644907238))) (node (node (lf 46732801122323) (lf 98965375057960) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080969475564863632) (lf 116554944118824) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544308434414017740820) (lf 9150593983432754987092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 8560081965106489327636) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 12886007872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11584834534455803985946) (lf 9150404814656219037748) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 121510733373595) (lf 1103466581033435156) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 8560036935707285307424) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 7896017197248293535772) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511622) (lf 8043744286519220420662) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273482311) (lf 6051198663690790535176) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1187979) (lf 3457393) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 954862082686615592) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 117661435084876) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 5682272791614206427148) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136348821) (lf 136347495235591) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074901) (lf 1117015860944044072) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 9150593986731289870426) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 7010501420816051503126) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 14228217940) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244511) (lf 9150449850652492824628) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 1103509462121775126) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7674593222366639472676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 98967590576290) (lf 963856087936090140) (lf 98967590576290) (lf 98967590576290)) (node (lf 120410416455883) (lf 1116998268757737530) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608413863) (lf 8560009900915381501960) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 116553870164008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 14362116182) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 7231862344203410636812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782210711) (lf 864790093830291508) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 9150395803058917769260) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 1103472077786349576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 8560226081394077073430) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858207) (lf 963886877818667092) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 954862083760619572) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 1103490771363348516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 8560054953404329705510) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 8560262121186212380714) (lf 286731)) (node (lf 10625756967207516209168) (lf 1117019160485757030) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13356277955) (lf 8855473082258443518004) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 1103512762401538096) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1269899) (lf 3539291) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 8265096193911231774748) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 136347495727162) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 8191147077034557440008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10134659219) (lf 810733704162213916) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 819240) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 9150548943038434689100) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 7231817312605183361044) (lf 974899) (lf 974899))) (node (node (lf 32437539397651) (lf 963870384875814966) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362510377) (lf 9150539918246993887276) (lf 4362510377) (lf 4362510377)) (node (lf 15101272277) (lf 1103475376589717516) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3309881) (lf 8560226103384309628990) (lf 1597579)) (node (lf 2617548835) (lf 1116978477548240924) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1103503968455868496) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670217) (lf 918828887084204072) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 9150539929242110165056) (lf 6376005711) (lf 6376005711)) (node (lf 16040878251) (lf 6124985642184786214924) (lf 16040878251) (lf 16040878251))) (node (node (lf 10182836931262867980292) (lf 327687) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1008923970718318632) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 8855473099850629562452) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 8560172037099036901396) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 963869282075623476) (lf 4094124085) (lf 4094124085)) (node (lf 999920078253867210) (lf 1103489670777962516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7231979448788838760480) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 8855247889082935050268) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 9150548930943806783542) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 6493929528659879837704) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 3391859) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1035926877187244072) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 126457528238156) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897071) (lf 6051225687487578062860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777031044682629126) (lf 819749699509993516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134152566751396) (lf 1080990361923141672) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610110881991) (lf 1117015860944076896) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7969741119849947774998) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 15033491552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576148527) (lf 119858847760436) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 855768599447978010) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 8191147092427720228900) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 98967590576260) (lf 1116978477548388380) (lf 98967590576260) (lf 98967590576260)) (node (lf 14698520779) (lf 15033172026) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941383) (lf 7453223270889304653832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 126450682773544) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 123159932829786) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792259289136) (lf 8560054939110678544396) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14563860629) (lf 963869285364187188) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 1008900880973905964) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1103486371437723656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933528) (lf 8781695096670051434518) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966595743) (lf 116557561495636) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 8043744285419708792884) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 1103503965503078436) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 8560081975002093977638) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3326257) (lf 8560145030894435418160) (lf 548899)) (node (lf 15100813471) (lf 810733698323644444) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 12214288438) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1103512763341062206) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217805837) (lf 3375457) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 8265105201110486532124) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 117660629778496) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642281) (lf 8560172030501967134728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403111059) (lf 10470121500) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 963882476215304232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 9150621000632472748108) (lf 14698569923) (lf 14698569923)) (node (lf 13651122103079349665842) (lf 6125039689778361270292) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590831888008332066826) (lf 1035927979182309430) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405158271735988264) (lf 9150593961442522431532) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1794139) (lf 1103490769752735756) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 8191327230915257237530) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8781623064364780814404) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 94568469331996) (lf 3422871587) (lf 3422871587)) (node (lf 116561454579844) (lf 136351656640566) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139264581) (lf 1103509466550960216) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (node (lf 89464347790445215167578120) (lf 94564711235624) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7449731147) (lf 981890278594658368) (lf 7449731147) (lf 7449731147)) (node (lf 130857723248810) (lf 7231790286609372577804) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14295408787) (lf 116557561364520) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 1117010363385823272) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 9150566962934502342742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958517) (lf 8560262109091584475156) (lf 958517) (lf 958517))) (node (node (lf 10478020867438799962124) (lf 1008911878976176192) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362575917) (lf 1035926877187293236) (lf 4362575917) (lf 4362575917)) (node (lf 999919527894007962) (lf 1103469879702585366) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 8560172043696106668064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 55528894308389) (lf 100066027552796) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 8486511180285328752694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777123) (lf 5903651732698609958920) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 11068316684945203691532) (lf 864791188308672552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192783) (lf 119860995244116) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7231817308207136849932) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 954857688331354156) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 1080990361923141732) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 7969786155846221561878) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 131953475846196) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 1103496268653133856) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 8560172045895129923620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540203047) (lf 864776897073512476) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 16643981370) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 8560027915313891016712) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 918839882200645672) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 136354072559706) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507191877809) (lf 7453340366678639755276) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805747849) (lf 98965375451188) (lf 10805747849) (lf 10805747849)) (node (lf 135801968320663) (lf 864785693166534700) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1103496267042521096) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007261) (lf 7231844337501482516506) (lf 2007261) (lf 2007261))) (node (node (lf 12819095703) (lf 1117009263874179083) (lf 12819095703) (lf 12819095703)) (node (lf 11806208975238779502624) (lf 8855401024664405458996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1008928926708908190) (lf 1103489671985922086) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 7969885243834116915238) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 7969903263730184568880) (lf 1204357)) (node (lf 106113677893777) (lf 10469310492) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 105565330604086) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714698912) (lf 1103509465208782916) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7046766631) (lf 9150593952646429409308) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 126456722931776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 8191327221019652587528) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 1008892087766876188) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1117004865827602472) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 9150548947436481200212) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 711654513434574986) (lf 1105978) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1405189058732654632) (lf 7084369478396991160372) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1558297154224209946) (lf 1103503963892465676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 8560262142076933308496) (lf 2483101701)) (node (lf 12013838499) (lf 7084360458003596869660) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 954863183272247350) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678058756990325784612) (lf 6051162634893771505672) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 10994520702001000833034) (lf 98959939239976) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448523) (lf 1116998268758032448) (lf 14027448523) (lf 14027448523)) (node (lf 1974509) (lf 7969660049559096819724) (lf 1974509) (lf 1974509))) (node (node (lf 12147925125) (lf 126453166161960) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 1117012562409111592) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1117010363385938006) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 8191048005539336503318) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 1116998270033264704) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 7527136372163099492404) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1103486372377247766) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 8781695102167609573408) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 8855256896282189807644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 12885426234) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 7969687068957837836296) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577771) (lf 1116992771199516712) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716465226540220432) (lf 131955623329876) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131957436235982) (lf 7010483400919983849484) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14429708439) (lf 1116987274916986924) (lf 14429708439) (lf 14429708439)) (node (lf 4228309015) (lf 8043591158634331406380) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 1103463281693196296) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 8191210135125922136086) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112411) (lf 16644137080) (lf 4228112411) (lf 4228112411)) (node (lf 12886466742) (lf 8855355988668131672116) (lf 12886466742) (lf 12886466742)) (node (lf 6376087583) (lf 1103473179177041956) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 8191327236412815376420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907717) (lf 3424599) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952419553286) (lf 117658213859356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 963886874261880890) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 105559827677224) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 8191327223218675843084) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87970997764232) (lf 864791193341919286) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107986125593821334) (lf 117659287601196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549304248956297302) (lf 1103512759717183496) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 210014640652382) (lf 7010510430214329516058) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1318945) (lf 1035945571368353878) (lf 1318945) (lf 1318945)) (node (lf 12953567392) (lf 9150566944242804670516) (lf 12953567392) (lf 12953567392)) (node (lf 53332690018385) (lf 1103503965637296166) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 7969930279830390702118) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 8560289140584953397286) (lf 548869)) (node (lf 10625756950164884652048) (lf 1117015861950873696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 1035926877187637300) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 1103509463463952426) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 352267) (lf 3391835) (lf 352267) (lf 352267)) (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 1080987063388209210) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498665) (lf 8560054936911655288840) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1543675923) (lf 1105931) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 14362001448) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 136354877866086) (lf 14430150867) (lf 14430150867)) (node (lf 1085497268139327664) (lf 6051225691885624573972) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118757994430600) (lf 918834388870463542) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362526761) (lf 131952938975276) (lf 4362526761) (lf 4362526761)) (node (lf 15101272279) (lf 1103469879031496716) (lf 15101272279) (lf 15101272279)) (node (lf 3252619) (lf 8560081968405024210970) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3211577) (lf 8560289146082511536176) (lf 1597575)) (node (lf 15101075617) (lf 85768618180636) (lf 15101075617) (lf 15101075617)) (node (lf 11953868503918561476612) (lf 116560447045686) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806339) (lf 1103496271471706186) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751766537) (lf 94561892663336) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 7896161332227578953792) (lf 1695823) (lf 1695823)) (node (lf 136355549880550) (lf 5682263784414951669772) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 29139004465157) (lf 100064886702120) (lf 29139004465157) (lf 29139004465157)) (node (lf 131954281685136) (lf 1035944469373550632) (lf 131954281685136) (lf 131954281685136)) (node (lf 12544308436063486509076) (lf 1035944469373681748) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 7453340371076686266388) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 12885426187) (lf 1286173) (lf 1286173)) (node (lf 11584825526706189451290) (lf 12080070708) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245066907) (lf 1103469879568367636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7969786161343779700768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 8264952078723155656732) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8265105215404137693238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 6493920521460625080328) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 963869282075574312) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 119860458373196) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 8191029985643268849676) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957683957892) (lf 136347495235595) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 126450683117608) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 1117012562409193562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 7231862349700968775702) (lf 974951) (lf 974951))) (node (node (lf 720662262378037388) (lf 14362402902) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592315) (lf 112162266251316) (lf 4362592315) (lf 4362592315)) (node (lf 14832803997) (lf 1103512760656707606) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 8191102056431446442020) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 1008892084880883740) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 13690830906) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526599) (lf 6125057697579801018376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 117653516009512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595533) (lf 126458199326806) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 8560027917512914272268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 12080701492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730988573316399126) (lf 100067101294636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1103473177297993736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 8191327228716233981974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829787) (lf 981901276328181844) (lf 10805829787) (lf 10805829787)) (node (lf 4362592317) (lf 8486457135990288580660) (lf 4362592317) (lf 4362592317)) (node (lf 123710025162959) (lf 1103492970386636836) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293473) (lf 7231916401692590342182) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 7674701315354766327856) (lf 548875)) (node (lf 10805829789) (lf 1117019160754192486) (lf 10805829789) (lf 10805829789)) (node (lf 13624713411) (lf 9150620987438333214772) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 1103492972131467326) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 3162463) (lf 1400971) (lf 1400971)) (node (lf 2751782949) (lf 8486457122796149047324) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871749) (lf 1117024657037197370) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 8560081958509419560968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 819740903416971292) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 15435874344) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 9150566957436944203852) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 981884783653765174) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120705077) (lf 9150548925446248644652) (lf 8120705077) (lf 8120705077)) (node (lf 16711885013) (lf 855760902866583564) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3359035) (lf 8560262132181328658494) (lf 1335443)) (node (lf 2885984291) (lf 6641602571436743295004) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 12214632502) (lf 116561924366530) (lf 116561924366530)) (node (lf 15504007331) (lf 1103509466014089296) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 3228009) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7046832169) (lf 954857684640038952) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 16040681643) (lf 6272559594774731063308) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182981046450943836164) (lf 1105960) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 117654455762984) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 9150621005030519259220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991349) (lf 7674755343157132083220) (lf 991349) (lf 991349))) (node (node (lf 18143888187405) (lf 981890281211904064) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 981883680853540916) (lf 4094124077) (lf 4094124077)) (node (lf 999920078253867162) (lf 1103496267847827476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 9150395794262824747036) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 8486484158687564480566) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 3424627) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 1080962874132037672) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 131955086458956) (lf 16040845519) (lf 16040845519)) (node (lf 7584211023) (lf 6125012663782550487052) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777044238822162438) (lf 94567328596012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566751380) (lf 1117019159478976552) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881943) (lf 8855473106447699329120) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 8191102048734865047574) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489035404) (lf 15033171979) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576148511) (lf 123157382692916) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 1103486372645683226) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 8560081973902582349860) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 819258) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941351) (lf 7674584199774221926408) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 131948912001064) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 14630551642) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 7010555458514021908492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805764233) (lf 963869285632622644) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 94564711350316) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1103489669972656136) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 6051252716781923729434) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10671579287) (lf 1035944471588290644) (lf 10671579287) (lf 10671579287)) (node (lf 4362575921) (lf 8265105214304626065460) (lf 4362575921) (lf 4362575921)) (node (lf 1008928926708973774) (lf 1103509463061299236) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 7969849215037097885734) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 819740897712603164) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 1035927976698921014) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 1103490773510832196) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 9150548916650155622428) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 119859653066816) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040680) (lf 8191246156226359771144) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013723795) (lf 954848892238331932) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 1008918473160097832) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 9150666036628746534988) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 1080963975456096310) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1405189058732671028) (lf 1116987273641754668) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 52232909840411) (lf 1103492968776024076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 8560262112390119358490) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3522875) (lf 8560226107782356140102) (lf 1089541)) (node (lf 6644097059) (lf 774704904525938716) (lf 6644097059) (lf 6644097059)) (node (lf 954875284410613892) (lf 7896125297933001785398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139018789) (lf 1103512765085892696) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3244399) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 1080958476085461032) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 9150566950839874437184) (lf 6375989319) (lf 6375989319)) (node (lf 130857723052202) (lf 7305577262904345001996) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10537312389) (lf 117657073008680) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 1008926169741606952) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 1008923970986836054) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040053) (lf 8560289130689348747284) (lf 2040053) (lf 2040053))) (node (node (lf 10478020865789331144716) (lf 1116998268757737479) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1080962874132086836) (lf 4362575901) (lf 4362575901)) (node (lf 15101305051) (lf 1103472078725873686) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8560226086891635212320) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 7822239228152575868956) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865442438) (lf 9150593966940080570422) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608643271) (lf 6051225685288554807304) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 927828394321723526) (lf 3375481) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11068316686594672459788) (lf 12214255656) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192781) (lf 123159530176596) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 7969687071156861091852) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 981879286095626284) (lf 12282159251) (lf 12282159251)) (node (lf 3691405351) (lf 7527082324569524437036) (lf 3691405351) (lf 3691405351)) (node (lf 122609976631447) (lf 1117019159478976612) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 8191147084731138834454) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 15436177510) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 136351522422836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338127) (lf 1103500666699710496) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 8560181053094384680996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 9150449837458353291292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 963882476215304250) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 6494001586253917896712) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 954868679756480552) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 15033204832) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057856721) (lf 7969849200743446724620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942549) (lf 1116991672963498036) (lf 14563942549) (lf 14563942549)) (node (lf 855784546461073558) (lf 9150449846254446313516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769429) (lf 1103500665089097736) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 7453205266386399789082) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 1117009265149542484) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 9150548929844295155764) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926440472734) (lf 1103490771497566246) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 8191246172719034187814) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 7969930285327948841008) (lf 1335429)) (node (lf 123705863938193) (lf 918820090991149084) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1103496271203270726) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 1116978477548732444) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 131954281152576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355549880550) (lf 8560262102494514708488) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7748434236364146507923) (lf 1116978478555529244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 963886874261880872) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 8265123246295321624660) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 8560027921910960783380) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 1138746) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 100067638165556) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1103509461450686476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7010501426313609642016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 15235063971) (lf 98966515908636) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 8486457137089800208438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13134604253569890156580) (lf 6124949611188743929864) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647199) (lf 3375473) (lf 647199) (lf 647199)) (node (lf 10994520702000933650442) (lf 864790088797028392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448519) (lf 9150620994035402981440) (lf 14027448519) (lf 14027448519)) (node (lf 1941709) (lf 8191020978444014092300) (lf 1941709) (lf 1941709))) (node (node (lf 14295408773) (lf 131948911853575) (lf 14295408773) (lf 14295408773)) (node (lf 3557187621) (lf 123152013983784) (lf 3557187621) (lf 3557187621)) (node (lf 48934106488855) (lf 8855473100950141190230) (lf 48934106488855) (lf 48934106488855)) (node (lf 991351) (lf 8559982887014198624278) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 13690830855) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1103489670912180246) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 6494001601647080685604) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499043) (lf 9150404801462079504412) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175202411205714526218) (lf 954868679756480570) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777063) (lf 6051252706886319079432) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 105557411708968) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 136353669906516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 7231844329804901122060) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 819754097288069172) (lf 14429905047) (lf 14429905047)) (node (lf 3691307031) (lf 8264952087519248678956) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 1103464381204840456) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 8560145016600784257046) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 954875280517398604) (lf 6375596059) (lf 6375596059)) (node (lf 12886466718) (lf 9150503893848021368884) (lf 12886466718) (lf 12886466718)) (node (lf 105784551419033653416149022) (lf 1103475378200330276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 8560262117887677497380) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79174032212100) (lf 3490135) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 119857237147676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1080980466318344250) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 7674593206973476683784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 1035933474257109032) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 15435874404) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 8560262104693537964044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972865490509791368) (lf 12214255623) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107989974220062870) (lf 119858310889516) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 666609718516678668) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014640652350) (lf 7969741122048971030554) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 53328528793629) (lf 1117010364392734806) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624206496) (lf 1008905279289163828) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690018337) (lf 1103509463195516966) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 8560226090190170095654) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p38621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18403d51b990160fcc18a426d84da09e2466c8eb119a1c528dbc0e50fed2b4e1e38ad2a36b1bf419351b380c20a4401e8072a3631e6c40751afa1e601ea8d6c0e3052e0bc43fb51ab80c201d28d4c061007e01d28d3c3ed0629441630084e08fef018489d88930fee09dc0088005220944ee030879f0f8e44ea895d12b04f920ee45c883aa34b1bf41915111802e030c88887849007224c4014855907e21528d1c6f3064d449e89380c28f5f1ebc0615113873e030c8898192a0ef030c27090770f5945b68b68204a33f018406d919ea343032418f519f812e01d48cec79b0f4d466e085814a85730e7c15c51998a06173c2cd483191d620c28cbd1310fc546560f883dea0fb01a4027907c8f5721b441f87aaa32703cc16f831ea2ab022c07982df22a9464611386208f131e24436518f83fa0ff28c6c56d02e2158a8c5c3bf07f946260b483fc8f271e4c43a51878b3623e4443c8eb110d46168988800a30707ac1ef48db91ba236a3dac7b5018521fe43f889d11fd21c64758870a1430eb419683a28ffb1ff4850830ea3031d242e98780a2ff07c41f1517d8432073a8bdc32f07a20e8a8bcc837108a22342cd482f87461e563ca882e91eb23dc47a90d8a1d7032407b90eaa2ef130c06b5175899e17d23f7c0ef0fdd43c606480cd21e11ffe06191110ffd45ce47187fca2e31aa433b516f8466193c13f47f391aa1fca8b6c7e30f3723543cd516b80c6030c8968152a2d3202c18a516781da030a8b2c8f7105d458e06a83e2a26f1ffc89b83128f4b23943d25161a1ea0c4a831c7150ee2418c465515fa2b61e028aec72f21b2456e3b8906311e94566827889ea1ff18ec38a90ff113d455e84a863a91db23b43b8515580ae02b28a1c08700ca08cc8a182bb0fe2454e47287fea2a312fc06b512ba2561fca8a7c221080145360329142a24f1eb447187a28fdf022c02680ac8f1b21543c4c0c30f1a1eda3c1c7ef0fee1e0c3c4879710a6449a8a5c7b101851e1e06187ad0f621e0c3c38797109e449e8938076a293101406184410f62451e46a884ea28b1fdc4498852a28708cc13c51418812110289fc4090a8a111a89ec0db224144a60319128a27701cc001814aa273014483d513791ca203289ac091097a035a899d12d018544a689480c2a26323543e1512f81d20fcc87b512d8f8644ae46a87b0a2531ecc84d814a90271e244095127800e1102892c063068e0e540a588250f7f238c3df512380c600f4071912180e643ce06190f30f2d1f4645c87d0a23f0864200511d87c607ac200511b85060d540a55101a2021fba88cc1db0295445e1f9830ea22b238c3f747cd91ca1f32425c8e31095444e3e6911191ca1eba887c1eb07ee0f7a886c35507c5442e3c187df040d44261029107818643cc3ef41a1811a06823e2c7c511721fd2882c14b00e6440e3df910191c61e5a3ddc205025a1f8447287baa1ff23dc46550fd80c6052a3f4c7e9045e0d1c023825aa1f71e243fb426d8fee030c3c487b484cb099400f826c834b02340d250f9846609da0d2c115034943de18790f58186202c879c8e30f5943c602a80aca1df01b411c8282a1db01b411c8284918b1bac3c8c791118943ae07c840107bd414639f877f20a21d92874c05320d5439e04681a4a1cb132c30c50e3844e10023b5c75d02be0cdc1bd45818e7216043b550e18486091439550af8b9242ba86fc58f217d1e4e3c988e0a1bb1ce43bc50db82be0df286cc73f0f01435e3b2872f0f1e236286ac13921871cec86147958f2a239e4738770a1a7433430250c386620d3a474c1f907bd18263b88609218623a2868c757217d433e30390cd912e1e3e3c788e90ee143168628606a19708f401a50c980ae099a863c74b0f01431643890c391d6225a849c7390a0e160c2e3813b0a6120663b89093103143063aa8589217f1cdc3b548cf919e1c5285ec4ef0e051f663ec887391ba21ca85dc11b0e5542e639b869d0ea61da285bc86f110b23dc44250b581fa0c7a43cc8f710f142ce46e8818a1630c7406b50af843a02840e550ad8d7e16ec236849aa1571df437488f511ee22fa854c60509f7236c46e889889e713cc06584faa14f00740188430a14b15742aa811ea0e71054839434d8e760d32851c7ef2143238c405509f80de114c3ac8450a13b214484dc8b90f89198622986570cc21caa84cc0cf01a600d284bc7310c8242563b888a321272374476423d847a08fc39545658eb2159403784c508a5424603784c508a1423e3aa85eea11b1bfc845c4cf01ad422638f87250acd421e3a9876c911f238c44750858b821292841c6c70ef11dbe39b876ea1031aa435187530ed541fe034907d81f201fa83dc06900fd41e6425907791c6219283ac13304be00d2839c091098a11d22b5c56b0e42159230ac6150ef141c62b385650eb241ba834c091081e41a2837c4bf0be701bc20684528bdf17cc06a85eea0db12fc27c506b80d203ec03f5069890e12f423a5067897e1142832c5c90ef1418e47b88e6a0c30904161505f91b2228647588a0a0bb0b4482dc771100e231c47750598d8e415e2e08778a0ab1ca439081ef03e20dea829c6710515414646b904f91ee23d2826c11d033d412e285850d006941261d583a08517090414550478b9e140c2cc5045985215d4616504386160b423b2c72f0ec9) (ReplayFast.packedGroup 6 0x499636e92638c561ae2930c405087d497e36b80d6a4bb20fc3fc525b821a059a92cc05f0861495e01d8072a4ab190c22952538f4a1f82096c047068e04b2928c039035645b2927c279002a1102926c4cf0db9492e2068450a493451422252478c5619ea922c7c504f9490e35e86b8a37f46fc26d521fa43e43e2920c35f223148fe19683a0a47b11fc04c523b8b8a14c291cc55d08a148de3018206893312fc27a41c581ea071424c80aea46b03648dd5233881a15342285231806610ca917c7370ef11ee63df87b8a45b15140a9522b88ee1372914c233222a489e13b835507b5489611e826aa44713342f95221880a1102421c8430ee1487e3fa882b0729487626680d6a26f0bbc89b82baa437425431f51f986be475e87c87c5223103be077907aa3ab1e6c8dd51d381ea125c05851cf881a10d23fec6c105d1104e04382c7045e1ff2208c41308221caa8e1c073220644628dec79b00e546b68ad877ca34f226c302519fa1f61e7c039516f81fe13d28a1d0fb0f3e46ea1bfc16f06ef0ddc391837ea27f4514220512b8ec60e6a3d8c06d0f611ff617787fc81bf020c06f51278106449a136c06504d9448e032912a8cc301bc330478d89621e32851c2f121451e0e0338782a20b075489145658aca159a83ac13d20e90ae604382b8a08712b488248f785e6469a479c08923a923c617e91d691df019c8b748eb896644fa472c083233d238e07e8326829707540a5407f80de01fa46ec06f23f123560ea91c2919f07548d648c78956473a45ec08323a522ee17b914280e70184039407980c201e231ec7310c7918fe398863e832702140c9427780ca09da04dc08301350276041809c8577021c15d4195810a06520cbc085032d110e03384428883019c22040978106025a22fc08908bd10fe033843e888f019c223444580ce111213dc06504f509fe032827e84f3019413c427d80ca09f20a9c06302a50536031814c829f018c0a7415180c6054222ec08908b9118604484608133020c04c43498e6a0d22293c7330a4d149639985248a471ccc29142bf810e0afa231c08908c514863998520857b021c15e48b9876a410a320c7310c8118e639886388c771cc431d48b591ba233a455c8dd115521f646e887c9047237441148a391ba228a3ebc8eb0fad22be46a88ae9053235441447bd91aa1ef244ec8e32379215e47188b4908b238c42b4843908a210a41bc845106d207e422881e9013211440447dd908a1f7244dc89d1135222e44e888a90eb227443a4863913a218a3edc89d0fb522b646388ac90c3231c43048a5918e22923c5c8f70f1522a647b88a8907f20fc45e48b3907e22ca441c83f110521b641f886c9127224c45d48b1912622c2416c89310591fb644987ec910322e4440482b917220aa3f2c8b90fc91e164728784908f239442347eb91ca1faa3b8c8f30ee1234e478877091a323bc3b8471591a61c52465c8d10e291e2e4658714802f1e2c00b47858f0a005a8b6c0e300c245b290cc39f03ba0be41eb50f980ca43e288cc10b00c6446290ac1d3242916063aa8580a10f1cdc843506780de419a836c0fb20d911d604884748163022c05843518e760d42829c06d20a50a0e0368282850f01b4143428580da0a12144c06d05110b0e04782c2a0c3023c83045318e7214c2229c06f08a5059e0358166815f022c05740ad811602b2059c08b016514de39c85368a671ce4299452f8e7214ba29ac7390a690d3e39d834e86a71cec1a947698e6e1da23b6c7370ed94136046904c833f02340cf419d811a06720d1c08d03451156037845488af01bc22b445180de1142848c4152121485e07d9138851701b414547fd8ffa0aea8b6d16d00e5485604281090352064a909c6310069484635f8778900f231c403520f85e603a41f6830ea33707740328365233511660378458a36f0a5c8db520d8bea17dc905c50f0b6520f6449883ca2cf076c3fbc35f0fed217e41f885ea2171e8c3e5c8e30f951eb6074808922ce180c88587ac8297041c0a55209811a07cc8fb5125820e4492903c05120fd48160f480d6a407133c8f052018472099a8ffc6fd01f20ff419347ff8ffe0afa06fc2cf01be43da8f6c5fb04151ece03291ec81871ecc06151678952459a569cad315a947f607c91fb804a007c03f51f9820245428fbc10123eb130406b5127a24e026a88dc6fd0d451ec603087b101851f0e37284dc8f6301843d888d50f86446a8f9c84b0f2d1e3603080890f1a4502851c0612145465e8cb820aa3ab1024231484f81861ec446a884f0f5a238c3cb91d480f701843cb807aa25744ac06150f985ee43e28f8c10123dd21664728858a3df023c06b51ed86b609fa8f5c29b00ef018406187ad11c61e5c03b800504d947a618d80d680eb018403a512d818644b40a651e781861eb43d888e311aa1e5c427807580ea001c21f51e58b0e18828f1d07909c1478603680d6a3af077404291d6a3bf17ec26d51c580c247128eec5fb09c1476e26085f8a3b30d943fb51d782160d948b551d5a38a11028e9c039013547463cd8800a1470a5c18a90a321f1450625480612281473e0308440a39b00fc89051cb81861eb4471886509b9472604880d6a38f03c406b51c5800e01d23dbc7b70185470e030814ca383180483b51bf8f3621a23c3c0610f0d46f63d680c2a377)) (q (ReplayFast.packedGroup 6 0x482a4dec0392356467445e486f937a4f849ef93e1137a1cbc01480cd02ce424c4cf808b011a0f6c10c93d9038e072c09081390b7a21bc4c589611322263c28083ad0aee4c12437c72f0122023c1978745070a25ac4b989710a0215dc291886f0f164f9e31186b8a7cb279c2bb8a00a7bf4f7c9f1c21907f94f86045808d0eee072c0b481cca7bf024404793d502724f5a9eec98b0aee26429edc9ad0aee26d29ecc08b011a170c10d81caa7ab4f544be838f12c14f561c4838512c94f4e4da83c1132126f601480cd27a6059c045808d27aa08640b481cd0eee4ca44cd89bd0122023c1c0897727af0d3c39386b8a7ab00a406693d302ce022c04681c702724ca44cd8977070625223c9c7930a454f4e045808d02da05c40e353d1916a23ea9e7c79111a14f362bb8501260b4c1447653cba65614829e4cf0b035e3b4a9e3c1a903563aca9e2c24105094f0e155863716194f068d493bfa20643f29dec05901614eee0af85070a5e159c2b484cb0be5091e12382490e554ee644388970c0d4ede04382ef0f694ed630885f6a76712d4204864f088d4ec63278444a75f042c89653ad811212cc44e53ab85fa07948a553a9852208b412d53a783e206729d2c7470efd4e8e07e93a183d6035a9cfc0fd273b07b406b539b899a115a9ccc6fd097e13da9cbc2d904760b0a9cad3951d1e0a6c7f65395855e0a541568e849a0b1a3c68253938d121a1468048f591ea235a975c5c30afe141c975539188f611e475a4f279e4e10fa9c7c6bb0d7e11d29c6c0ff01e23aea960c4ab25821112402c83f10091e8e3388286801312d417d80e108f602643d19173108a117c2308009002a4b8c0c882be812f467404b538b8d7e1ad29c4c10702163a9a896c06322594e1e02f8034a70b18b43ad872aa7070bbc11782c705754e0625c864708814dfe065937da3f60a129bdc6e506294de60f7811502cd4dde2a684cb08ad4cde2629336a26707548998150a6eb07c41ed53738b9202ac0e7536fa6de4dc4568869118154dc634a868f15954dbe608936d959e1a4c604536b83ea0f8a9b0d36108014da61f89352a6cf413c3be5365877629829b1c5910edd463e1df918ea66b089c2df9334a6c349a43104c5f809e41ea531ca63076e317a9afd34d0ae2174c978d357077e21c4978535d84260f8a9adc35d1e994d66312863aa6af13fc2b88522a6ab1894365863b0ca622a444f534d89fe4d32862c4ff0ae2174c8628522a1ff189487f53538ae2174c8c093518c0e4d3e44d88fea69b15c48c0852310e623ea9a5c5910b86186a9a4c139069d4bee2e392faa68f1c8c9a153458d261d929a1c141069d4d062df852ea67f143c2d7533d821e067299dc5090a5d4ce635e8778a66f105422953358c42186c2009333a4d20ff2998c7332656149a21cc05d086510be217802108714cbe46887910dd94cb607a80b0892312442078430a65721d446953298eaa42fa993c5b90a1214c2992c24d06a54c8e43888a10c721c3c29053218a1214d298fc15f263b1d742b6531b86624c3a98cc75d06f54c5e2838532a62b416c16a53138a0e14c2988c33106a14c3e3ae815f06f54c3639d8778a61708841fe53098b7611b42d653078eba057c2c185668b3b17442ce530590e6148a981c73b25d14c063ee8770a5ff14242d652fd828a0d4297dc13b0a614be618c8400a5ef45943ea43a791ce0cb48b283a6a5eb0cb41d352f383fa0ffa978c89725df463c30352ed898213c406b52eb828a14c2974c6c10ef14b9e280859ea5cb0194429914721f6452c0068278a5c7022425a889ca38f022c8e350af8b9242bc06b808b03954b862dd85b29197194c45688caa4a708149298096a5bf016405752dda5be076c96e52dfa5be3cec0f18f8ca5bf07840ee81e51e7949ce07f9272a5bb077c0ee8f5ca5b7102496cc441258347cc039421f8996079c2aa92c10b4e087c2f852d783da03fc8fa52d580c61514475909d02a54b4e020806301ba4b3c0a592d18f7e1e8a967c1af012d4b3639d8268a59718ac35952c98b86073a963c03f08823c9e8f991aa9deb3e2479381ad1de917ae2f5850f0b594b160f7811503394b0e36384a2a583169c82652bf8dc2191c36952bd86ba43f295dc09724a6081a95cc11b03394ade07c92b580a641ea959c1e106ca43f2958c50f0b6e17842d652af82ce153c0c341bb821e079c0dd819ca55b09941338333069d4aae070804508fe026a954c7630d3544de163822f226d4a9e3cb8072a493492487c52a58a7a054a951c7770c35484e31992128ccf199c336872aa543171486e529f8b8e1de220cc419082e1caa889c08705f2444a3ffc08705f20e7c3ff529d8b82126a880c64d00f2440413c529b86ca466c3e28276a5330a6c87c5297897e114a94ac22d2366440413b5293899a114a948c331069904b6084812ca36b04048da528f8996116240cc81906914a3603581f501ad4a2e14d91baa51300e423f91ab233a0262943c7a110da1382942c6bf0d714a0e1af90fca503006c83d522785ee08cc043806522961fcc913527f8de60c8a93ec4af239548160359204a4f708143f192798f3646aa37dc6fb0ef149de1708778a4eb036c01c91aaa4e7184c11452718b8a1de2937c2e30ef149b636282eaa4d70b8435c8727047e0d3c134526983f247da933c1f92115) (q (ReplayFast.packedGroup 6 0x27946d593e5031e45ea6d5c091011a143c9f485b49397254439783af0ee220dc197839d07a20e8c0c789ca94171d141c58a0a93db1ae435d86bd0db925d61c28091005a006c04789ed12ea4d0c0a087290e4e1ae43bb86bf086614d26c7c6c90efd249e4a889270e8a2612493c577075e1cbc6c789930f1e23649a289269b1f0e2c49d838b0aee0ebc39788e70f1e413c46c8a0b8eca1a3c3428091011e282c35e86b90c5624f2505c091011e282c31586bb0d920f443bf495b8846256a4dac0cd044e26be1f183fc935b063c417c82f0ee124e63618938935710d42514991914a206a486c08b011e0c6448648778116023443b498f8b7e15fc98949879e2606ac755497d8ee21f740db497192e2094412b893a92e3249412989749273024404584eb094121de2e18221039521be1d7872f12e625ac9e6897090471a4431d457b8a02148a1e7c5230a02263a1cec091011a16e41ce43c3903e21da1cec5090b6502061e780cd133e21bc04083c307c60e721e2c03900e50e7601480cd02ce4304490899b07620cbc49c83a31066208c8c4808d13360f9401480cd02ce14e40a483c51e1605c40b78f8b1cb60e743a58366873b022c0468ed301b6010414d80730f3a20ac440839d025615ea49cc029019a24e41d8899b12fa059a1e7c3c3010221bc4cf8029019a059c1ed8987079d195632a872a930f4304490893912420ec41978987106e0e8c4bec18f1406456c4be498787621dc24bec091011a143c2da85cd218d24e6045808d0e661cd46c78dcd13ee25dc0d681411b550f3e01480cd02ce43044cd43c38102267c01480cd02ce0f3c2c483c2879f267c066802902ce02041e7491b91a21e44374490d8d8a0ba2482c8c511a10f3e99483c387a2266a094c8d1114a18e2040c3cf133e21bc040812907860ec43bb83d10e5e0244047894d124e234445286b90c56264c4ca868504a64d621e7c1290102267c48283cf07a20f1c4be490581021ddc482490389624b6a1e1c3d1121d04a6040886f133e04a41e1890f0e8a1ddc3978903120b033c048808f24ca1ada481c7770122023c1e7890b075e1adc36485dda2b61dfa1e7c7770116023c18c82e8878704a4040899f019a0f8c8c4877707860ec43978029019a059c048808d078a07f41138ed711a61e3c3b8889b11f220dc1d1818f079e0e144b8850f0b6a173486c43cf812202344c8898f0a1e16d42dc85cd27ba181a1e1c091011e0ff40b493d68253267c06683db025221bc48793d507621cbc0148167018a02444698771106e0f0c1e2834f04520ca495883a3031e26ba1e1c88b10ea267c04080cd07b604a4437890f12fa4f5401481670122022c046812102d205b40a0898b079e4ac42e089af130e063c28092e707863b4a1e7d3dd1322080c7d7412990de4f8406683db010221bc4cf802902ce024404683b1025226bc28785b50b9a45721e2c08b011a243449c412987620cbc048808b011a063c7698f89074620cc439838927aa04a42df85c10bba26b44d581210a020f0e23e85248253022c0468ed3019a031411489b51ee606bc785816d02824fc44d6408190de267c01480cd02ce022c04683cf0b0e05b40b8890512360f6c040812927c2063c49c4129811a243c4be8991031e080c7b940819236241401480cd079e05c40b9816d02ce160c2c3854f10de267c048808b010202349e98edd121e240c4c5897d031e080c1e183c51e0a3b2c7bb8f7b1caa0e4c09484b322793b761e8899e923721bc8c5899f079e05b476b890502e20ec40c783fd077e246a76bc329065e0cb41a7896092370e8c41b872f0ee1241601480cd02ce46744e543cf819a00a40b3919d10de267c9ed83cf123626bc1f180cd0052059c8ce898f26260f440458905121a089c9f28f29035a3bda486d3c71e2e06b476e4905811602347c58f0b1da64f940d782271ee50f3e066802902ce4f6c989886f133e0f3c1ed89850bbb0f440a493e1031e0ec43a2832f0122022c040808f011a3bd41d18f0b1f0a3b4c4198835008206bc411888b07123dcc1b389ad120a05bc17b85011cb6166c06d91ab0966177487943cf819a4f6c437899f079e089c1f189851dae24340c34ed7811602340c783d112734f247b9482f906e45ea1e7c3e5019a00a40b393db262621bc4cf808b011a3de40b7918b031e0f3c4c593dd1e1e3b5c72e812b0252036c417839500e620b43cf482f8056023414d82831efd0f3e8c583cf071624e21e7c32f031e0ec4397882f005205bc066816726260f341e78f910aee0e2c49a4f918122022c040802b011a3c3c7c98ed71cba0e2c1ad804100c2036c0398f7f0f2e0a1c971889d1f3212c43388f90a317243c484c38b12113de6066802902ce4f6c989886f133e462c48793dd031e022c0468f791e1d462e8c5818727da24361c2890d06a64fce9038400a7db0cbc9f653f18116023428085770a463de67bc81af1dad4f6e06683e327b54fbe41b83a2a7db1cbc1d893eb831e20ba9edc16907fa4f6c0a093d4a7b703340148167233a26bc0b481210e5e21bc4cf93db121e262c4be83b1031e140446987db111606cc2cd82030b9a186c4c853dba7c21cbc1d88389135a14049f593db26094fae30d93e98b9a0f448ae49af931e0e244d753e1871224429efc5d10b354f667c58faf03563bda8cec091011a) (ReplayFast.packedGroup 6 0xd9446744df8f12137a9eec22d04ed4f6e3658650a7af1b2c1e493a4a7ab039414b82f1113a44b43cb800300e54f4e77f81ab1f2d4f36119826ca29b0bdc8a6529585224a529ddc75d277520363f5880ca793004c2234237851a3e1211ac237046a1e2a9e3c851228e426c8a5800b02993a3e7478e84a75f1cec832467d85fa476233cc67d0e3e19e2971c5c526254b6e75492d983aa3a92963c73f0ef9499623686b2a4c70d9417e9132a4a31b1c05584a4a33b076c9d74f4f828e05f2728c2570c81244e4898e51134b26044d28387125d39467288f4f122615bc4d289cd12ce163c2c487350766270c4e3919d11a5469e00a800525b14676035806910ea462e44d93570c0e04840fe817c922739442c78912a2b711dc21b499d8c4a18e2489ce511226273409089c30b124d7c4e349139ca215bc035806902fa07f410c89cd1386244c399899d0762433a89ec5bb2619442e3a4915ea2131d543b44e519ca201b403591091ece40041af90d113013fde27f85209ca339444974f4f8eae3f02728c06f00da01ac884856b1ca23fdc8858f4e9ca301ac037856b053639444e34e9d880a4b1a74bc06f00d6141c2b44e5180de01ac0348e9d1ca214fc74b510b8a7e271a884c0d301a24ca42fb415384fe1f140a950dd8f023fc68d388fe9fcb1d5c3b44e8f851a3a3a7e1c5bd0ef13f06036806b06620df27ccd2cd05d53e4e00f828280eb1e7442880749f231abc35886749f130fa414a83149f0b0bc41364f838f0609e27c0c0e103be06b42cb923d22163c3a7bdc5bd039d3de61168f7785fe09e27b9d1bd10d13d7684c84529eaf18ac35d4f538cca43b27a3c6db0c5619d279ec2dd0d7a0c8a794c40f08e93c5e0eb83eb22113c3e08481ad0329169e2d390e69e174384141485d88be1b4c449885c9e0b165c0cb4ef583b6042c0a94ef380c6078c3da4ee983c2041c95e4edd85ee09fa76bc1190ab2059a769c5bb08ca17aa765c73b21053b1e0e592c9021e439a762c2b708b61aea72dc06d050a00ac06b4e558e821d926e6c75d0e5536ae28584329417170c30e49eb83d647ba4f3c63b0e1e148a31fc73f0ec91476387851d0c7d266e0e581c900aa02c24cbc46d094512164688861090926562e885988fb306e43ec85249327163499349438122023c931493b87f60c0c375490f879e243c48689210d461da2487c3cf121a1a841e7890d1286265c1e780910116023c4cd890f0d821ae449d82e905d61adc3118303049a1b2437589610c75243e487838b1329243e4cb899f13d60e2c487899292c3228c461490f94160ec41d6890f13ce2582505c72f051e282684a935893d700ac1418997133e0334047808d13d5266e4cb802b0506267c066808f011a283c4cd894904e627ae7f28f83073e0f8c7f949e7827227924cbc3cf121a27644cb89330d16275a4cbc3cf121a265c3a989431406279a4cbc681079e24343b489eb128728444cb838b128527ae4f58a038d1e1a5449d49eb8d021da44f3c9490d2228224f2c08b011a08640e349e1877a1e3a485c35d1f810f3e1e7899e90f321e42a343cf92160f3c4da8921819e0244047871f0ea627b21e7c90b10ee26141e7895d124227842e086bf21ba25d24f0c081019a022c04689e1012a279c4f28a0293cf28244f080cd011600b400d839d13ee10dc1f1842307a23bca4f2c18f1d8a0d741f18ed292ef25dc095892092170f3c48589dc93bf094c7a3835f1f85256e12986409217242c86089c892af189439890629217255c485495983a649424abc0cd07c64f8a4a9c7530ed1242e29c89850102033c066802b12a617c44858753050e0f8c4ac83d1122f3d741af8ff0921742fc2c789550a72033c06689530be22614040808d1216245c4f589e70b9e063c79e835f1f01242e040898512a6242c3b48955217e15bc29c80cf019a17c44ab89598ba6176c50049578ea20cbc04080cd0116255c4ac835f06ba0f8c7f8495989fe1ccc0628091011e151c7a9887b059623347ab862324fe1aea4abcec706be3ba24aac02b0505242e29c80cf019a17c4197808d12b2242c4aa89570762063c28085cf0b363cf41ae93ef1119254e048808d073a254c2d9872912a227141d789e513a1254e4e885bb0a7236ac85f856f073a26144ef890b12aa254c1d8873309fe234c43a895b0a41277e3bb85391b561d441978091011e277c50587250d712796399932b13c9277e2dd83af0eee0e74048808f13be1ccc27f93e720c5282e1d7839d138a42fc2b78737005200ac39984ff20c6234c31188750e564d5c290833b0242282a6d5c0cf019a024404687210bee16d2505c8d3113623444038091011a0d3c1a98729049a16d42e690cf0c0a07f423f840106060b5a4f2d35702420d3c4b4812b122926d62c890be8b0b161499449398b8224e21e7c3cf136a27424e5c22707f926ae827877e92eb0244045802d00361afc4d54927884618e2484c24d212d21be43a8520879f2544045808d124e0f3c4ba892712290f3e1e789090bf621ba4c5c5c90941242648483ce90df022c04682190396071c2de812102720e1443743cf8bf60ebc397808b011a243c4e593dd1316234c43a82190396071c2de8121079d272e045808d12eb171c10c81ca924f261449385fb12a20ebc39789750ee2239c3c78837209e23644e58a0b0aea)))) (q (q (ReplayFast.packedGroup 6 0x548e2118bc6aa4314049e5551f88464c8aa8ec34120c5546e45888528a4f149c45355038ae6540aa8cc32b0e9e1e2aa8bc75b06f94f2e39993caaa2b0efc8af55138eba057c2b3551189d61872a87d0b1080154361de8b54aa0f1d6ca83550b89a61b2437f55098e461da2a83c69d0ed153d63408d8f0dfd2d4e1de83b716a54c5604a93148907025446988630905534602b80aea997532c5f594f51959532ea6894ca95f70e4457d54f3871e53caa82c30307e9540e31c905f0c7d149e43a8526aa030e2c55f54ff871a2c7257ac39115e92b0e1c98ac2a93312f4a4c54fd89fe4c12a7dc4231fed53e63ac8674a9ef174c86754f58702310aa79c38d16892e965688387174934ce28084ff1a6553c61c68a2ca9df17448af43ff82020ffaa76c7530cfd53ae1d88a3ea9d3063c54154e78d1e2f52a72c7490bb6457a27dc60709f61d92a6fd4df174e0eac5dd54e38b1e14baa70c72f0e62302aa6fc3b3075a3172a6ecc9b071230ba763c2211d8d536e1d983ad18c95366660838d16a1535e1c98ac4a9ab008413454d384320ffaa68c38f070a307aa67c511006953360909372a9972efc1c48ba0a993083c06b54c783120732a62c28f0ca5530e29294c190ea229aa5fc75b06f152f63448e54a97715dc67d54b98d961a2482854b783de04540cf54b587760ecc53b54b38d1e1baaa58ca4f076e2f12980d301037152be312868302514cae9958524a95b1d1c365877ca95751d4375828d0ca552a610983fca94f0bf43fb4d198ba2174c68c54a58aea334aa51c50113295286289872aa16f265485b8520a93f017c21a549d8406433a51dca15071628ea44ac8851129526e273949989921c0a1d3c735074d5136a26818497372ee455e838b17354bd61d692f4990b321ca3a8c84a92f0ecc421c84307e952561e38c8ca92751ec5f7549190ea238431f548f8292151aa46c73502564c129d2caa3025634c2899c6cb2749299e1d683bb14cd2ede0319132949b29341d88bb6a91715dc54454898aee340aa43c8d90ec952162b88c94a90715c45e5548186320feaa3fc5770ae233aa719c1e70451376671985fd0c0637621d3c3ad074d51f65d983b1149138ce6eb86011c6551ee2bb8bd6a8f32e7c1c48bd690bb12d442e4ec78b863b1a95dc0dd25754abe0fb92aea2030a7c880511383ba444a3ffc1dd0ffd459e14d9166a6ab1a0c9aa4f998ee63e629edc74727b501d607380749f130bcc7c447f785361fda9bdc0ed26f54eae03293aaa583039c96053bb8b064eea88bc0e9222d4b560f192d4a57f12e495f529b85fa4a6a8dbc2f1236d1e36073878ca1470394851412f821204ba782c1df1e09265e2dd8996a54b078c952534b84364d2a9d4c03d27514ec625c93b09a0b1a14682523d81c248f29ccc10127314ed60f693b4a34b04048d252cf80824b3a95ec1e125794a26070928885730be415c504381d6410a47bc0e911ed51de25888f291df0bec47748eb80ce23aa472c03911c9509e02f9426a83312a4a0c540d83e650329fbc1f327ed4fc64c793f0a7cf01049f352518b9249424bac5c112e951d63419358a8e70f24863547183f20f82939c1ed24e5052e031814a80ff03e403f48bd81b622f22d3c1f30b4d4ffe32c93fe81df013407741c580aa0712a37c05f086551b63278f82a467132c919546b89ae1812a34c2270c35519e1dc825705a951961108a0a904709544115463805e007413451e7a3ce00040078f26a8c310d49718432a8bf0d7ca23545da34e09eaa2dc7270cf54e3e9c786b4a8b303947c15457880a00fc14d835f00f21e5c42591150882030413e519fa33e09f2a2ac35f1301514e88191aaa8a31ca41be544f880a110aa26d25b030d512e07a80b2a8930b1c9074f83a34e3e0aa23c22d051e09daa22c4cf288707e42fa4edd84663b72538c05b028d298e53183ab076229c2a20c3ab076229caa1fc3bb077a2d92a1ec5bf0a6150ee08080fd0c3d50e63ae875b08a91a2e34586890d2a2c3a345cb130d16341aa1bc0f9064d50d65e88cd902562a0aa19c12b269950c66818695161950be2118b029a2b34bc2118d14812f00e404b45a7823a169aa16c0c1017e09dca15c7c502a150a611682fd04ed509e16c94258476099aa11c5090b5d50860f9933ca83f03842579126a83b18bc01a541b8aee435aa0cc40708f21172929c0bd016e06ac166804324a5505e32e9292a82b0bf41ad9122812f036c04b8072a82704742d590e6a823038c039540f8cbe0a22214c04b0c6e10a2a06c4c70b5217d2a05c6bf0c6211ac3595409a812502c5178255146d502e1288253149150265098a2704ae2852a03c31f0d8a0c9aa02c0e500e51076048806b06ea0db4870872b083a00d2a01c6790cea0dd43ac8166a80308e414353ff8e3e1c6439293fda1c20a1283bc2f301da1b9c83b53fb80b202b24fdc02108a127a64fd89e90aea278a4fdc5770ae627ea7bbc64f1eed4fe62e481cea19b171429a4237845a08da247c0270032123c219460ba19a182a9fbc5a9033d4fd60d780dd24a5427684e8446a7e301ac037856b01a6034499385f4a7df078c9f6c545029910c62439069264e10c29f4c06f003200949668de4a7cf06bc06e8098825f01040d6812e8f9f1ef43e74f8180923e029f2c06f00da1d6433d53e1804600642c681468f13) (ReplayFast.packedGroup 6 0xc793519d810a4672b2bc7310f1d595618b80d6aca7059c19a834eaca303fc8bb564f849a1902a1ec58d287959361d8878eac971634a3456498406181a47ac8f50c7d591e2e890c6ac8b1ad4830867eac87023404885b2ac83055c1be563f82be544c3949318a093412480883f31f5d17ae2de85eaac7b1c9c38f837a8f9b1f343cc563b82b60f7aae9c73f2ba558e6337872aa30708849644cbba30605f22f5ccbb0b6617ac0f980d6ac6f12f427a4fe18eb619ea7eecfd31fba3f82b1ac5090a1a439aa9bc3df03d607c40e54d19aa6e34646a2560583d6071aac1c75d2b0553fea7f83932c0953fe5dd839115e52ef6a7f8bde95eb2bd45de5633847256a2b18c331270958be6498573192958b62f0933ea0631b5435a470d8e1a1e02814d0312051588e0489622ac570f1c1d14fdd8ef63f72aafc4c10bed40d6062831ea06340c43bd90348337066caaf4dcd8a1e3732ab7d5d72add58a690685b091930324464562781960c7a91ec045247958960f890e6ac47103c01a562198da15dc6344b6d87720eb45b6561f829a002c44e561d820e0532b0dc31905d95866266856ca47f0eb491f56178e7e435ab0ac729069d56ee06495baaba71d24ae95613850a56a2ab8d5710b6558462658452ab7315148ce4b53ab722d4c690560f833216bab06cb05269a2c2ab05cc27185a15dc61a4c238eb657d43954c1b9836308ab04c3c71829581e5799605871e2b02af8c40d2bf12b4eaf88ad299672cd41c68cb2ac070e4457c54d7aae6535c5df560186fa57fe08c872aabfb03241ef54a18eba5282afdc2c30d7157e61998335006957d619b95f4abb301b4aec51d380b2474aafbc1f7030957d619c8034abe7130427a4e999ca6151474c55f187920f4456f5535837a07040c353d580ca4f527d8c38f2a69308e63283d1184534662e98d34978734647d84afb95f62f0aaf7c1bd022a05f2af6c199041e0722a41d483179157ae0e781cd041e439aaf4d5df1959262e055898aabcf057c1bb55e582720d4aaf1d31f0b2557866508c930aee3262824c3e907d63e9a809c3c720913ec668d85db1a3d3ea67d483e907e63ec27d4d01307d63ea28f3c06723cd577e595838d17d5306e1e483c718354e569ca82b3055e0a7473b55dd8b8648ba088c11102261caaadec73f2b79532610b94c8abb7172496154f39d3e239477f4cbb8b7a16b257dd4f315f632ea5e1cc0515920e4c5e147ff84661ffaaecc06b01a20f7c1bb555f8a2e16ba55dcabb174b557c5d24abbaaea2aeaaebc7590ced57562e18778aba71d1c6a055d181920f82ae7c25704aa2ae2ae6c21b0c41572e39190be88ab103422a55c98d021a143499555161d571e349868f162153d639f88d911f253d43b255c58eb619daae1c74321ad57062118cd0aafb55f447355bf8e9221fc3be55bd8e921d2c62651878e92176c28191870ef956ee06585f8ab7314042818d1c89db13b427280d6ab6f171c29855818ba25602ad2d5a50c7d56d63739160ab671d64395941d8c5a5072ad8d53b006956be019826690ff21fc2a347138e26166aad6c8712a1556ae17980ed21ed21e643c88d6ab531d7486d55a78a224e12ad2d51f11b1333e2118cce9993108c66449ab935622faad1c7490a06176c8c38780ab43176ca39559f814e4fe2acec32b0ea222d2acdc5cd22bd56660c481c8a6a34d443c055978ae253eaaa3c5c92a8d56561dc8b72ab271c2c2cd559189ae182aac7c06f243956360198518ab17106422c55898ace15a426585f4ab0f032c2fb48c981aa13d2302c8c90c09328eabc8ca2aa17225c47c950aab0b0c2437555838a221caaac0c73f076a433cabfc3eb22bd55f6442859aaa171d242e9950aaaf7174ca5648c991362322abcc4d7193d551620c867aaa7b1d1c673550183d655129efc50127bd2e76a9e8bc5076a2d9255dcabb0712540255dcabb07262e72168c30905a1310e6218383165555de1c8838515b141c60b49070a8f72f3ca3d8bc8aabf557c1c08383160155d61c78391070a2b52ab9c38f07222bdaab8c4c70bed5296034806b030951feab8947f294a337aab8ccd719fa15cc671556f88a219e2ab6c06b00d2060aaa4c5c70276163caa48530aad7135c5e355698aea2f2aab3cb55076a2eeaab2c74521ad2fb62e985d117d92e965d28bc4aac72afc1da8aa4a6e303cc191536da6e24db2ab0c08d01160732aafcadd071a308aaaec58f0edd3fc62e985751fe24b1aaadc13b22f9556636586890dd1555e14095558cf619dcaa9c4cd08a155460c4859eaa9f095c1dc9096a16f140485b448189ae0254240554d84ae425aa5ec62528ea227c452904f1152237ca5693db0a7652f2aa5c17707f9552639090dea6cf239c3a386cb0ba64d9aaa3c6c3245d551683d8184aa87095c12a8ab2aa8342cc3888348aa7f0ee451c553d87660ee45bb553b8eb618bc395553980aa03cc05655378bb6174469c552f8e4a1c84a97553587262b1aa99c3bb077228daa98c5c7027614d2a97c2810cfd54b62ed8d36887316e42848438a66b163499a44398a5e4c9c2078438aa5716e4284805f00b614d2854d0a90c7d21be43788a696a713fc69a4a3d84ae09545544a2f96a628bc1da8a3c94670ecc1dd83b9146554a6141867eaa171df4a8586048c6b18d483155278e7e506aa92c4232795)) (q (ReplayFast.packedGroup 6 0x1c6438b87370e76276c5eb89dd1a0e34240958a892e2e083c10b97192ca253e433b844f23c15c663b986ff0db25322b8bc7752e2b073cb89c0ef030d255639b8d030ade5c3c09087750e721cec2bb868d12aa5c4c2ae8cf7286a086c0e780ef02fd5c4e2b787750e721cec67b94352e23086c30d49558d0215bc09087750e321c5c39c873b0e3615a42b1806b03ee33dc67f943502be179c33d821b039e255407a8620ae1f1ce4b878cd90e6e1ce43498cdeae1f1ce458249e38e721cec54a8bef0256346a48cc7390e76278c48c812b12d929ce39c873b194e2f040958a72ae1b113c2b550f581da43d2b85c74b07a20ec42ee57098d8218ac35a570788b64b2ab82d09129d94a7e39c929eae0719fc78583690e555c06877828304860d32b7fc54d212104460888034adfb50842d656fba646521a918c01f24613fb6267939e9d1f133c26392ca901b20347478e74901b203414b82911f9d20367e482a31fd9096e07282ef045e00f416382a3061e203412d56f98eee072ab67d6cb05465b3ab7bc5072deb1d740af8568ace71ce4b39487f8ba24b1a3c0c74910fe1e02b79c4ff0e9246042e9857110fd4c1e2839306ade3263c2df857f00ba14bab77c3d1065e0e82818c62b20615bb62e38534add71a0c365874721554a76275929cadd31b5496556e786b65b82b72c08f2ca15b8e3ba81c89d9f06bc0d48eceadc30bf413e56df84fa4514a27546d897251b2b6ec0db00e55b6e0eb80eb0f6d5b6625f8456adaf5b5c15782a9053a3efab6bd6d7051e0a847f656d79f9e0a547e455938ba2413c44295930ef959762e28536a667186407f861a9eeb1ccc3c74edf9dbe37240d78d849dbf06b40d48d869dab3b540d681a91dbd3b5676a81af1ee935566aa8eaca48f491c36e4f1980d6188430d84012666188407d92809e2b03ec8338f0d805a035a784cf0d03563c6234ac4b90d29355678481ab1e292d1e75a8ead1d6e12e41168695880a5972345c68b0d2a35545a48689168d3556342868f16991a5634686930d2a3552345c68b1a1125564aa80d6ad9700f4b6556d5856246eab59c03d235514b63f28810892b07f4b5985bf0a5a188430d84c10e721252794c4c71e515b4e32f8284ada3091c16156cfa3620c3a24ac49508015b2e1518072892b1de424a96caad9b1f9410556cb8df6040427b56c5877e4bcab59c1fd2d665b12b64c7450e8630a2b63c0c901aa13dab62c58d030d5b0e08c8166ad830674b5bc01d2d6d5afe19783a2ad7b07cc0ce56bb86de0fe2768c087010a3b42b5cc7f31ef143d617a90f526f5104e7588eab08263abab5bc03108655ad607c8400a32f07548cb90fca1ef021c17782c721ed5ace0fe85bf0b1a43a43104f4386b63d0ab58c6c12bb929fe54085d114fd48de0759236ad5f090414156ad898a105422c56ab84ca4804b54c33100b60d3ab53c10120f55a9697284412d47003c00a826cad431b14173569f88da4b82367c6cf0bae1df2b4ec15f030914162828784ad2f5a5cafa95a8ad3712a426e5509aa120d32b4cd5f9006a04cc1a756978c5a113433d569589fe15cca48d4910a455a4e1989633ac66584ab48c68f2d1f1cc486b870922ad4f469e88780ad1b16f4917568b8e521c8c2b35689828a4c9ab18c73b2c615a1e35f922e92771b2c9ac967b11420efc460893a92c31b2ca3a896129655a163158676a97b1a24a5e5683a9321b5c35955ab895a0794ad5568184260f641fc567f915a23f2b3ec4730b5959ee899915928e959e602f9622a8b30bc4a2c5677a5ae12fc2b1567583ce06723e1c0ed0f8559c60309120acdf023c04582e51245508e33285f28f9b00ec08481a901c606543e691aa885311e4214529986be4a629f3c4ab0a7e49828fac0fb00d207e48fa52d18962102421f424985860924359522d822a4fda8ccc1e32459052e9f392d10295400607d860f2be526661be899893f316e4a114913922646644b34913939a40044ff89f91225400680096749ecf3d9c4e649e98ade4bec4f454e38d6a0adc97a527b88b61aca247c967091e46661c8892ea31701b40358376a073063c8cc50018ba627327b3c5d312252836071927a891f273424794e32cde59dc06980d10bee27cc4ff8a0700de01b4035967120023d9c81c918b0e7a1e043be83650c9e26643ad8a0cace3123ca71966f0b25462e035806911f223fc438918aa9c759bc48989cd13f3174c4e3448facde1c844e680d301a217dcb3887772cea59dc2e985d113f216b424794e2acef174c4ff56759226276ab38d67113b559ce2dc8778ace3273448985d30ba227e42dc922eacdf1d544ed89670eba0e144c0566d8b9a23d2b35c6c920a159a6036806b2ccf1c9c38f837c8f271e4c3b256658a8a3c9ab31c6c506321c027e0c75b1f8152ae31288f911f623f445088ab0f2252aa503c53913d227cc2b88a06acc307e41f155db8ce20a12a5ad0c304d152c6a5a94b0a6ab1d1c9aa4075895601d29bdc2f526f546de1af91b6a0631af48184a338156576a517ca33145d265e35f8996a59f0374967562d8b6e58b20cdc5bd03354cee2dc933aa9c31cd4a7053c78eae26d2931c06524c549ae16c926aa4530bdc914449f80c64f1a24ec49f0eee1272b2fc35b28515976327913f1eed596e3fa879d2cb301cc00282789e4f01d484d88d50026) (q (ReplayFast.packedGroup 6 0x29ce113859294b329644ffc73b17e21a3c5fa49e9a0be51d21f0c9190012366c4ff89e9068e37cc0b8835507c229cc8778db706ba37826f9cdf312ee24640048d9b13fe27a41a387170e3a05c40bd8e0f1f62385c1be8ee89c2f03f438c87170e3a1c6c03690ef1c2e43b4987931f26df499c33a4fb19aca37a46db82b301ce495c0839103029d3ba639b8c349c2f01bc87690ef089e4e8c9874e0f9c5e37bc6e28d7b020e053c073909b0f3a01d48d4973f1c4537ce4ff8391071e1ce439d8b0515e60864b8c49e9868e048471a970f1bd6481c6bb82b313d25c6a6e7c73b17a21a145e949ff801224644ff8d9a9b831cdc39d8bd693ff1cdc39d8bd701fa048438e87370e7627fc71a8d2713c64dbc1fb9723261e590a4ffc0fd02421dd438b871d0e6e1dcc39d871b0b0e27fc55d930f21b607ac11490b5064e1bfc036956123d24234266931e93ff1c7439d83f704324c3c4ff8dbd87162b024ffcba10e7627fa6cdca5919671cec5e54c218e6e1ce42c94a598e6e532c61d812b14b20e4410c8a2294b308646e740098e6e002452c83f7184230ee659838f2c05308639b873b17ee3ec45e04a59801203f448c873b14b205c40b781e91c5635dc0738c21068e37aca65826502560b1416f88e51b35308638b871d0e7625bc6108ba306f2478456384a7054e37ac8768f53047209a43218e2100be3a7470d4c218e6e1cec6108bf694b31c5c38e87370e760dec52c8bf7174630861c58ac694b31c7438b837b0e6e1ce452c8b9b989a0e0c59a4a59870a0e3c61d8c210256086452c4a739dd237cc1af8dbc93ff2e7c396c12b14a90f860f583f707c10026340830303fa246438b871d0e6e1cb439d871b00122aec98790db077e1a94332931f0b9a23d4650949717ad278e38b87370e761c7455d90db00da4c3cb9689e913fd002639b80090de61aa2004c3f70e3a4c3c48c964313c600ec0048e2b1a4e5c3c39b873b0d4a1aa43218319216209942278deb1c420a9c96040099232278c01d964307ee03f418187190e2e1cdc39c871b173605c410c82130d4a1aa45398643063219fc2b695292d5e4784263801f0066129c0568435001236ec70787c9213621543ce84451c3e380c70b4dbb9b7637046df80e71d392e6eb2187190e2e1cdc0f38b9b14e6310a774c35d06b636e2539c7372aed278eb2183f707ca1cdc4f1817b14e6079c5cd8ee92aef01bc35286a9089e42c2774c7190e2e1cdc621c67f0d492e6e0f38283005e08640ce4a739ada1cdc39d8d6114e65abc8778d691aca0e7c1a38b9a94e735f41808d6714e61f1c7748d5f0a9e1dec6bc4a7386b620f487d9219288e35a49cb8d6493c7590c38b87370e3635dcb878d2702de15a42b384cb21621aa248cc1210ade083c539891913c627a4ba3815f2e4d2e8639b87390e762e846218bea97431ce4abb87390e762e841c58ac4ae8f04842b789e913fe088c6939512ae4f1cdc39c873b28f65c9cba356438056023c00d808b1f320f3aa89c7170e36159c2b484cb0eea035cb21958893ff349c39b873b157608a40af80f7030527a63ba87170e6e1cec38d95610432085c55d815f2a2615a4265971c93c729cc10787370e76532ca4989e304322bec2bb8cb293c7532c53989e2923329cc2b787370e365c3c48c89e913fd524e39b87390e76524c5f049e393c615dc6e75751820e053a6ddcdc30dfa36eaba7c22d052209ea539c20f044e15bc38e87370e7629cc55d972d261d5d366958255165529ce107821b044e1cec6e78fb114e55d2e39b873b1575083e2b78121041e061aaa1cac917fe094c5af4251aa862e4c1288b3e9e330b7c132420f8242083c78c54cb8e6e1ce439d8b1f1a3a0e445f04f198ade06043ba87370e721ceca658f1928fe51ec0af9747ac160e0c1c28b2a841f083c2b781210eea147c07781cf2e4e18848748dd31c3a147c2b781210eea1cdc3b9873b01de5d1435481cf2e4e188487486fd1bc65d1c6c95749835e5022ba3c1af05da5022ba2c73b00a209a411d82650ee603bc90382e8ae871ce439d8d23164609545f1448b891603d425e84f694130d141a38a08ae83088430d573f9c3a017cb90573d909a5cee42c845eae73048c3c25737825629f2b9ac44f01ad532e39b87390e76532c0af972f1a395cae8f98078a5bf125c96f4e118f4a0262707c1e12c3904a631281289c07039c8d44dcf8e6e1cecb9540099b9e380c6c88e151c22383c0d68008ae671cdc39c873b19be2f5cb98c12b15115cb6b9683deae5f1ce439d8fb12c5d5cb63ba821503f2186ab95cbf70e6e1ce468e812b152d5ca61c2947aae4f1cec39b873928f604aca458a80acef349cb8787170e3659dc06b548999ee522466c57258e321dcc04780910d715c8e3b986ff2e1e1c5c38d908d01ae158e2668562ae431ce48e7571f81aa1dcc260908cae3b532406b81f32dc55c5e1dc8b889a5b1cdc39c8cde9a5333643478cdc9a4f1c5c38d81ed03d2159a4fbc73913ee1a243478d2693ef1ce469486851a5925de09087750e6e1ce439d956112ee27dab87c7170e3601ac037856892ab1cdc675420f841e2c1c39b8ceb0d263392107c56f2e1e083cb8b857712aa5c6eb87873b2e332b040958a1c92ab04844aa8b0aae2f083ca7cc7371625255610d9716841f15bcb87868112aa1a1c34986910242) (ReplayFast.packedGroup 6 0x1486b468a7c86531cc443888cd0a420ca42118cc514f230949a4959d178d3ec66648cf69e330ed41db8a3495f31af437f86d71e3207cc57c86bd0c193dbe67c8ce719b613fcad685209e333c64789460d8c1a48ba78cc7690ede1c842c7969f085d3c4e2c885890bdd2be688485f693b3183c3b749d7871e24924b1c9d9011e40c44eb494f929e258c1d7894a93af275c4e94a038122023c92149d995f2280c4ec4f0789fe15cc291494f875a0ee44a74ee98116023c9364edb803600ac13448438756210a4ebcaf90d0a275a76cc08b011e1ff270bc0cf019a024404696289c1f0f1c88549438d82250a706c6c720c9382639187270ce9261e4c38f06940b3b647b781ad1e2527f64fe85d3140937ce14f82b105563efa6e0c08b0036023c015826905c936f60c5818d222135ae0d68eda9a5b1c8ca2d4cb39d5618dc75a4c578bee16dc2d94bf582f20d3a5e0c0c525012e8e38294070dfd27b60678091011e27b25d0c64308812e6e8a3844095f3277434089210ed12b9e018851525c25af42d64ac7843204ec9b94a5985d628ee07980ae93e71cbc344890492ab4f149ff86b4922318643bb86fe841f15d4107426b84d624441a389f312aa2e6ca6549b98cfe25b684886b292ab27cc488895507220e141a3826b12321cdc095896d187609ac1fe83bf123224441a38955070a0e444f9812b12da04843ba87731446073cb718ae714b20624850873f1bd220cc41b883111b62404a7a87650efe1b84599496d82421dd44b68a3b142e26e456d49f3922225541c8838f04d604843ba8739080255cc57c812b158e073c50d495584d61cdc4f9895508023282563c7370e762b1c55d495592aa34b25cdca3b17412556488812b068e09ac48c81210eea1cdc4aa8b9b12da2e8c1c18a5f1372315a5d1c96d0eea1cdc5168b451373073c52c8dd11bd637a43008ded01de26e252cc73b1e312556488834704d6255451dc3550242057c0be80f92e8a41ec0778dd11bd236dc0298d891bc611fc0a549f3922209ac09087750e6e0e344f98a59025628ec0e78b35158f057c077817c94b31cdc39c873b2bbd28ee39b8a2c93e735ac48849afa0b60b5a488c9111b8125b63ba91e492232444659491facda1872488c73b17a209ac48f87730e762444340868f0e0e2f52488c40102421dd439b87730e762aec0af817d2e8a03bc4888def039e0bb46cf97491bb5247e48f839314b1247e1358919123e25b44f989af0e762eea4d7c3fd02421dd439d89af07b207c40e480ef1dbe28ea4d7c0f9135e01a438e871b263e41ec00f801b2e6a584a4f9c0f900d21dd430e873b0e3625bc5e08bef07fa27cc1df8ac707162e8c1ec80d711ea2fb44ffc4710b5925b63ba826b123e187409087370e72061c0be896d0b2527ce39d8bf10d262b1a4b6c15f0e762e7c39d8dbc923f09ac090891f12da061c4dcc54f02f925b639d896d07fa2eea4b6c1f901f204843ba873b01de41ec0e7801d033a25b24bbc35f232d25b676f8a3e8fdf0b6c3f7491f84d62464090873b17820ff448f896d02f9247e0fc83bf0e76173448c81210eea25dc0e48a45123e3b7a4bbc1f9077e173448c81210eea4b140e7891f91ea03cc48f496d83f20efc2e680f911ea247e39d896d12de1dcc340908d13fd158e30e95e287c318040ec820a84d7158c5fa826b1b8209ac39c8737123e27cc1f087730e0625dc4dc826b13331cdc39c873b2bd1247e09583e10ee61c0c13589770e6e266448f89b91b9f53c453b49b98446084c92f49998ee61c0c38c8737043226641c089b91b9d266610b87170e3a1cdc36b94c9240a01b44cc4dcfad065322682d09528e9158e1f0826b12321cdc6e083470ac638d40bd81711c1e0e04b9982191941158e3b987070e6e34140bd8e2b0ac63822682c7730e0e341415994f89ad70e047744d058e6e35d46b585638dce3422135c73b04d6158c5dd83930ac6296639d8ac092231c5c38e87370ee61cec55d86a50d52436c32f87028ac729641c7826b07c21dcc2b186810e0e327a2b1c391071e09ac39c8af704d61cdcaba8c3b024209ac1c7812b12221c749878d050ac524463ba95611221341610b8a6e94b30e3c1358c9b12320d141a3969093ef119c359426b94b20f841fd81eb07ca1c5c38e8773044e088c10c8d0521b6057c036951302f637cc3408707272609ac82f8dcf13ee04ac542426b8ee61a0438383550e7600ac047801b01160ba4135936d068e3ec26f9c7170e3a436c0f583e112321dd439b87390e36158c046802b003600a40168091019e4834af18f5d0ce219948c68e388ac71c5c38e90db00da057c0f583e112321dcc06b8df30ac61c0c5fa918c9a0b0f843b983fb14b2088c70b8d051c1a1b24381873712320f94354918d9c6a382c717817b01da35ec156925723624dea682c7730d021c1c82f8dcf070a341282fc1eb0e321c5c9f280d7089e4dbc82f4d05a726341462c505f8e2e1c6c8c64e178ee6023c04582e9079d38361f083fb077e2464828456392321c5c38d80d31c1a38dc93385629c1b0f8439b877302e205ec6f98d7d0e0638e47188e0d00760ab434f8643089e4b047124df381a61c5c38d92672c3129661f083fb077e24643b98a590d022fd4b3587029b3724341e74bf58e6e1aa252ccbf507c224643b9870714b238d25fac7370e72))))) (q (q (q (ReplayFast.packedGroup 6 0x47a48f7808b1db60baa24bc6c5058a11dc24b908f05b226f46c44db9a4f21e9a6b9cb050aee2c2a0aacdb9005e1c5c38e8155021a0c6439d873715760df4142864306aa043c6b994630d8a1b7c6e387e91b861ce46db8dcb1bd2379488c84ab1d3a1f246f1886d2456429a6e3cdb9005e1c5c38e8155021a0c6439d873715760df414283551ae6518c0828031003a00a438c87390dfa1bd433a88dd03a210d46e18db72782378a6e1c73b054e581c6e34db98e2e1c740aa810d06321cec39b8abb06f60d54098810f1ae6518c018801d004600a418d86c501ce038c06d8db91b6a37246e89119007a0a9c84d8dbb8f3a01e26dcc7750e724e8c0f58177045213a430c8d99086a131c24d80ae82b308b494d41559ae601c438e871b02b2055408f81e702f91fa6aed86650dfd056639d87370632389418c81050e76518c6b991b1004600a48f481590fd200c400e86df1b7237a425387170e6e1ce438d84351bc646a43d0886d09ba138423c85fb1bce164c26384c50ad936e638e871b023e0c64082873b28c635cc8d88023005247a40ac87e9094e4794018801d005e1c5c39b873906361b1436f803d1b8610d46dc908d0dfe46ac26687a10ada21b48ee85929b73129c39b83030de61a946dc8dbb0f2e5aca6ddc7370d4a190c34087750f7e21146dd8e15098a132c2278665093637e46fe8df508f250642ed8cc49c2b1c6438b952906aa43f40f181e111ea371e39b873b1a062c4c12a8bd69b7744543df829125665d3c7bc835526ea38526dcc6431b8e36fc6dd91a90cca1e5c6dc911505223de26e1cd730632041439d94632362008c01491e902b21fa4018801d1b8649b43cb84a700c21cdc39c84351c324f0c71786f30d4a38c43218e9d1c3e131426586651c4e38b46fd81e305fe4eb2936d6b31ae51fa639b873b058a02d407380e301b636bc6ea8d9902e20b6c6e18e0515760d5487e87bf1bd20a9c3f44159804600a438b87370e721c6c46e91f709d2164c0ac856ca36335cc0388319236147966b9831923c9483639b873909d251fa8f2c56f00e246c639d87371c4a060a8c6c60315f535ce00e831b20f635ca5f5c7370e721cec8d8918d0ae215d45f5518da3621cdc39d918d2e8546c639b91b12e8615cc6a68255168946c639b87390ae215d4ba647bd8e2e1c7439b873b0f79376639b873b1c56376457d510b8e2e1c741be4e2582ae2aea700cd410d262cc26fbcdf70c9219347124df79c02191c6fb4d73863235cc8858d749b4b36946ad510b8dfa35ec39d94631aca007401887370e7210d46b786371936340c1c98b0c9c674e8c1bd4d73803a00c439c84351ae6134c18c831b2e96055c6af806306aa1ceca318d65020a008c014802f0d8a0b146b7804b1c6635ec37f86371fda35e40f190fd0f821e943f592ab1ab60b6c6b48087045e1e1412e8405052635c4aed8d669c6735bc3798d7d095e5d2c0ab8d5f06aa041439b86a50c86442c6b884050882213442887a521364aac88c814f27de356c6b0853f1af206f471986111aed442e0ab87170e3a19941be4d739ac603ac18c974b06aa0c6c08286df1ae6043408781311abe35840ed90fd0f9221b48858d79026246c408680eb004600a438b871d0e6e1cec26e84a701ae07e41bd8abaa36300c400e873908ee10dc0578d6f08fe356a6b9cd6301d6134c18c831b003a00c401180290e721b1436f91b1211a1bcc6be84af23ca219c26e8477086e35bc23c847f1ae6356c263971d015d47966ae8719058a1e949678d5b05b61ad28d8cd6309a61dd430e8d790c021cdc39d8afaa31b15cc602510b895a00c400e87392086137423b80af086e361c23f8dd2a11b008c014871d0e3642340fb81f3023d1eae3d584dca1b71b1437f8739085e436c21a840f0e321b143ba84a105b64a12884d7191609436e39c842f0eea1b1402f80a905d61abc250508f8e720bac7cc949ea0cb4f1487682eaa0bf1c7439b87390e36164caf1972524d24c3a82dc4bf0aa6056c228802d11b93e6601980211f3136ce1aa8aba9b4b1f1c44987c10f4a1dd436282c50dbe11dc25284a3013622f437a9337016e02e46be86430da51ef61be8aba813b41ec01090670a7200dc00e804f01de5d143ba87170e3a05ec2c3837b039e12649d38477013a36a46c08da71b4a0aa431b81ab144d027639d8edf0f7a1e9c04e8d8905520d1c50a47bd8f7a44c4b0e8db7025a36ca6d8c0ef0e321c5c7178d9f1b621bd446e929720ce057433b85391b8a5abc48c83551c6a4b4c0bd8dda9fef1b54b424f6fa25a127c009843e9be70a24b57903095f32be47e482b31ccd2be615382a91d09276610a861e901b07cc2d081a086530ca43b446d7901a3dbc6f98af9101a3dbc6f98e6886530ca44ec86d69f630f24b044a3d957e28f457e4f6f901a0a9415582931ced2be614c8e668daf1d5439084c1211e17dc46481f32d3d0ca6194876e8c1b0edc1d58a6086531af430686bd15f21bfc36a86d70d92173488485f70bde07e48569673065114863a4953c865315bc35e8fe50a421d1c3be88f910e20ca466b8ce31f623fda194c7470efa23e44388329295232546488c9b29f6324a194c7470efa23fc44d88f92c920ca2290ccdb1ede33342118cfe86531d1c3be88fb0e8e0ca4b468a828653189429083292d1a29ea194c4ff0651) (ReplayFast.packedGroup 6 0x5d2c0ad8dc702be07f439b873b1aee2394906918d1ae923be0fe8497063205cc47281490e2e1c7439b873b15762bec0af8379077e23bc61d8bca91df1ce439d88ef2de6535a477d6f31331083e39b87390e76246410785712bd1239603587750c42186c27481f71b8d1f360ea87cb8a7e05423dec4ab0c0613823d5c02108a5129623f941e892f0c643de41c38386051a248c15f0b2510de39b8beb1876524a0c9c4bb113900ee01d83191b8502be88a8797236500ee0c980e7007602bc16c8f990e763b6c25286c50dbe124424b84371b2646a43d0886d09ba129c25684ab1b3a4fa49cf44378d8a00ec05782d91f32064c248849701ce1ce439d86df00be09a411c8d8b086e368425791cf09ba3654434864f228e1e6c271d1c5118d10de01d80af0e76017c13482391b161b140c984d30eea1ce416c8f99086e128401280e71db6129418d86f30992367c9028dc727460a7c6c181d10cfa364224bc73908ee49646c68d93007e37d43798d9f206243b49498d8b1b2a08cc17b91008923064c01d80af05b23e6439d81550e321ce436282c50922125c23f88e5034e29c46d686b50de6365c70e449781ce26f2248c0e70e72017c3e643cd81b626f20c9c03b015e0b6438c86c5032625b46cc4193815e00e416c87190d8a0b1481886b521da1bcc37a8dfb1c5e381411982f7053e0aec8e896dc815f00ec252806106360c6436282c505d63624047808301b600e48d589bd11ca1e5c0d380af1bd21bd424b92731be2378c6f6847d0976379c25e92051b6e078c44e830105fe37846ee81eb021301b48f740af8076362406d82c5137a11fc6f184d30076362406d8739058a1b7c86d842f0de611dc6f888bd095e1eaa01dc4911b0a361c16f82db1bbe021c252831b0d8a02bc0d381bd0386372c6d4803b0de637d201dc03b021201bc269808b00c21bfc2668fed2356471c90293a31bda1e5c0e88db71bc212b43df87cb113a064c1e690fc815f12440378d851b0e0b7c16d8ddf010e022c252806102aa1ce439d86c5028e36a401d80af003e37d42668fed2bb6471c6f68ddd2356074425682f721e502be248806f1b0a134c6c382df05b6377c04384a500c21dd439c831b0d8a1b7c057847709c637bc37991cf1be2126c25782fb098a472c0e891c689c712440378d8509a6361c16f808b094a055436286df0d0223bc37f84ad1fda37b2248c2df02aa1ce439d84910de637bc2718d971b52051e02a81469b2f1ce439d9733286a1a4c88444e385be37942528d871b0a12ac16d8ddf00c2069c0de81c31b9636a4084911309c523be39c873b08ee02ac26e814710d236a43cd803b235512466c282df1bca12ac6c386df11de12446f384091b4611dc6cb84dc9b471ce4217449180b21ce424848ef85be37c46c28de50956361c04584a50dbe378c2028da31bce23bc0368ddd0c9e3a72477c8ef098e4e7a6d1c4791b5e365eb9d886691df23bc6f84d8585be0b6c38c86c51b09361e16f82db0e321b140738d859bd225b637a86b491df37b43bd84e3a21e3782252c319094a038c06d8dd12326361a252c4a511de1ce418c82c509c637a470c919305b2017c6cc8f990f9b456c4de44e3894a055439c873b058a138c3e6896d1ba6364c47281a7035e29c46d6496d85b23e6439c82c500be10dc23b896d137a361a4b6c73b00be09a411c822b004a1ce416c8f99086e11dc0aa82c512da29c44de8d8d1b16360417b803b23561e5c8b982ba92db1ce47cc843708ee1dd416281a7039623946c5896d10d21e6c945496d8dbe410c26e8d9d094e07cc6e347cd8e721cec6e88de31b1223940d381af1b5201740a344e3894a1ce416f8de300b2124425282df1bc601640aa87390e761b7c6f384e3235600ec6d48147015610ba271c4a90e721e8443684dd08ee10ba252c8ef06320b1436f841f007e368c25282df1bd246ac3cd87a110d2138c6d78de689c70b7c8d587970f9637a416d8ddf02aa1ce439d86c50dbe215443690431bda131c3e6896d08ee494405484e309ba051c9fb85fb095e36a46e58df1242a51141cf8de092db1c644b686b50de637ba3e6c5950b521f346e5496d88ea41cc01984031bca40c414284ab088219346ee47cd83a61ce439d91ab0f9a1e5c3ce8da90f961f9402a8147034e48dc0ca8deb021605b46db44a5858a0c644778da3007e107c0aa87750e721cec36286df094a25b46cc8d8905b23e648d587a110da410c6ce8df5099e36bc6cb84750b2a16a46c281cb03a61f345388d809b5f11e4b4d496d82aa0b1401f8daf12da37a26d7c03f0e721cec8d588e50f32069c0d787a514e24aac6d74da3807e37446ea91931b0e25b66dc92aa91df1c6436286f511de374416c86b491df125c37e86f50e321c5c18c86c511de19dc33a806d097e371c38c896d03a20b1429c8df7232608e487792cd06aa059401b805b23561e5c3df81511b7e46a43cb87990f7e1e940a88da3259e360a6fbc53903a2378c6fa96af06aa05946db8151220646a26fac7190d6923be37e86f50e6e23bc87682851bde37c401992971bca191c6fc48ef892e1bf437a83191bea464c16c8f99252e37dc70e974b1c7237fc7038e2306aa101425c88ef0c9e44fa6fbc7371bee37e66838b0f0d2633fa6facdef1be23774324829f161d125e39c8497085d371e39d831b0d8a)) (q (ReplayFast.packedGroup 6 0x3ae475d809123e9359636187009ac705bc7524c218dc6192414c82f11ac200346104d6185e201941369161045608cc16282c31d5d357e2ec84e09ab7190c0f684cb00de19c432e8ead1d820bc414c896325ae035c75d80f71c7635746ad8eb89abb022425480769ab7132c0f6806f0cba3b044b180d701ee38ec3388ead21221574693d1b71d492efe8ec8ea4916f36043bc48578956349c45b8857228e219422087c3080600542028477177e3ad2693c2f50dca12ac3694bbf898e024417a86e509563ca42d48ea728de07740e981db1d563acc7548ea5177e3ab4327828d18431b4c92e8278977f01ac0e886e501da0dbc06b80f71c760ab489b96af1d5d2bfe2028eb5001e100c17a86e501da12ac03387b70f6a472c41f880308ee1b4c321864f1d5a51bc7559383115f4f14757420195fe0804157937a84030abc32382f509560804220885311264afa100c6e505ea03b457f8313076a191c2558067001e08042228853228e22c4434914b0d3613841e585d922b9080600786e505ea03b457f8313076a12ac0338d7f040221a48a584e10baa1d241e5915e8403003c37282f501da2bfc18983b50c8e12ac0338d7f115e1a6c95f883f10ae1edc43284e1040217542ba90ce95ff0bd44058857257d278e16282c720c23aba4ccc31507e63aa248cd20711cb0a3c75548798aba1ee63bd8ebe8e2f1dec759465b8da60a3cb5c88b68cab258c37086e31d76237475846118c9e101425c84468ad312bc07382ad0dca4a1c8dd45638cb6195204fc09f039d010e0d580430c024aea2a8d4951979125e2a8854b0e5511e62aa855b21c110de071820486370ae48c28ef484d732b453b812b1789081e2b0872a838705943ae856682ab16f4b07414787665652096c04d1e5e11f475d404d88fe11e475c403b81ce3dcc6d74009863200ec096974b009a358c38b871d028e35dc004837d2b5201ac0f48dc7241a055437987750e321c5c39b87390d4a51fc872867e82ab00ec09680091ace051c6bb87371af61d8c14e8b12801304b401d81471aee01346b183192e961c5c38e831b00da002437e8d7b12c659dc90692051c6500260368147009a00ec0968d6306325d2c0aa831b0d8a070c14087e90011070e6bb87750e321ce439d9065278a43b404581c31aca060c4f18437240a186426786b4801304b401d81471aee35c40268d630e6e0c6436280090dfe35ec36c8763040e371c6938cea801335dc6b887170e6e1c6c10380091aba05a42b4972f19d5081e39b87390e7614e429f947f1abe086c0b48d5d2e6615cca6b4147825a00ec18c804d1ac65d2c38b871d0e6e1b140bb81711aba0df41bd806d03d6371c103826b0a72125c0a38d70892f158c477820f8d4a1bfa0a3c5391abe1cdc39c8146840f1c5c38e817106fa01b430b84bf20bd051e2a285930c2235e2096c7370e760c6455d8147009a1cdc39d8319025a081c0b788e51b4e083c6eb4207825a051c38b871d0302443c1bd412d86aa051c02681550e2e1c740bd81731b6a0df41bd899901de37446d38775039e4e9c6e48edf22321ee409641478636317a026c7370e760c646d981fd10f22bfc0be831900762bfc43c8d5f009a35d4ba5849700da055438b871d06361b141bd82070ac6419414281470066129c229456385021fa2103c7170e3a21e418c803b15fe5d2c1bd8d5f009a35d424b806d02aa0c6c6b884ab028e125c18c974b0d8a4194026891900da07f42b1414783aa03ac39c873b01160b6c0a381c11ad2069c6b0808702164464894913105f61f8c6be820724ce18046bc4aff86321cdc39d8abb092e246443c804d00da07f438b871d06361b141bd907b003e0a143f485638ac607e47478dc68ac71dd439b87390e36158a4ccc051133121e60268919092e00ec18c82c502e605242b7974b02da0dbc6ae8d6d07d609ac0eb88791aca464c4cc8d5b006e4fd243ccd6d0e6e1ce439d8347177e2f1455f84ff0e860aa46bd86f31afa1dec04ec8790c7d013648c849700761c6438b83190dfa1bd4026809d0cea43b4144817306de35ec6be8d711aca35b432382a907d62bfa04ed05b2e95013648c849703fa308403684bf1b8e0c6c02691391b0a2662026c06d097e371c0e880cd0dfa134c01d877506361b141628d6f003e00841418d8521d201340bc81cf05d636c404e8d971b59361601090670a7200dc0e8803b0636357c0be858702a2015402e8da5093135beb5397211af635946b78d838c6e310e1548b0c98431bf437a849700da00ec38c87170e3a1c6c18d86c50cea419414282890116007c1bd92690ada41ec6bd8d7d1abe35c46bc86470a8a339a48cc49703fa0c6c48c8c2117d623946c186f50dfa01b40aa871906325d2c71a815b12c6371c46e940326fd30860fe87750c42125c03683191842360cba5836f1885360e39b87392c16057ca3f4c4383fa1dd4310891906321b7cba58e131c5637640ad81d701d6371c25384cb099e131c71092b71c6e38a40338e1b0602022423c91ca9843246418d81fd17d7317c0c0491983fa24640c249bda0ce0084b5348ef899a23ba4ccc73b12db08e413448efabb619c40198458841f083c57d449783fa1dd438c87170e3a1cdc18d8319092e01ac477974b02b6057c6e380cf12320de461084e90c3a5c7c26592671885246603583190076) (q (ReplayFast.packedGroup 6 0x3ac475b8eb91d7e3b0c6ad96ac9bb337646f0c0fb030d37666ec81869bbb450c13b4dd982be056c03584a71e2a375e75b84b123923ae26ead3f71d4d104620893869ba701b46c096cb00e63aac01b8239007e00d42088eb49b9707540b98ea48f5f03ac0fe840900ce12a40448dcb1d6237243d7885b10d2452c0eb81d903aa074c7598ebf1d4a3a9c6e987bd1b71374e25486e51d86118c2ca94b7259251126e8c36f1d59372e95b9391081212a46e5973d0881372e269845b256e12749c880f90c8644e483d8b031d56007c14782851d591ebe8a392d10f5e36fe6df8ebe8f5f37242548409228e110432192d10a721fcc0fe80690f5e075c0ea81d31d663a94753808d26f20d541b78ead0c9e0a5413b90f91d8608ac757924d24ce0b0c97c95fc8f5f37242548409228e110432192d10a7203ac0338089113a1ebc3ef880b10b2372c75591391b86032406585fb07e643b42f88ead0b2a0a5422e84d70629372e6e48067011212a4075889d101610248a384410c860fcc15090f5062a3b0c36f924c9b930bbc17882f51d5e3ab476182412da5363617884ab00ce03b426784c91d7e3ae40448d8d1d520764300889d1b8f1f7c6e1c3f3041536fe2a2853b1d4a36e60b98ebc9b1b022425580671b1a451c8a581e31ac536c60338eb101da0a8c01e80730f2e212c88a8db11d5a0bc41168d6904ee3b0c1aa84cf09923afc75c93ad25a2078c0ef85391d4a4de47534db19d6203b4151803d00e61e84436879f10261e5c4258db10c8636cc76184cf09923afc75c92d10a8a36de29d8ea51b6b05c475e4db39d620a8c07682f50dca4f1418982c71d5d36c625380ed22823ae42648ec30dca17562ea84e09b5b059c7524da984723aac8fd82439b02007c0198245048636a4120824d019603dc07d80f91d620b941208eaf058e3af475d8ea90c0600cc6c0845108a611e4332861f1d820a945594da9892e11446d3c0cb20f5369675280631d5e359c83d80d901ee03e47548eb107e6075415090f69acf12dc6b38ebe9b431abc75c44318ade498475a805325a210fc75c840308611f0e3e18ead01ee05ec95a8ebd1d6a0bc414a835f1b423aac90b8ebb27ce2144429909b21f6053c6d1c01104ed36861af822d288e50b43fc885524c11f0e181804d1d8603dc034843b0cbe4f14142828921da05ec757802b066e3aac1728ebd02de0b1c75282a10a7e2ac42b59267261d01366c5816f1d4a36847588da51d5a12e407b92b51d6a49844289147213621a46d18069029e05449c481d103c2078c0468eb31d7e47d406b8ebb098e01343e14da585ea12e46b7864f06be09f43fa87f9213621549e4814e9b43362c25c92b71d6a49844288853228e426c87d88691b423ab417f864f06be09fc008814e9b434adc75a80f71b42368e1aa88049b4303dc77a81511d4e074405a81e103c602348f08eb31d7e0fdc26384c1286e3ae475d86df1b5d365e9c18eae9b2b47846c9cead12322d1a6c6d2d11b17358c29f885695ff039c039484790ae10a607b80691b1a3ad42028aff1b2e3ac40288eab08523b0c37082a91b1510a66598eab1d6a101421d856f12c612ac7f68ebf0a7610fc426884708523ae426492050ad633926c6c96301ee01a4255806700a6365c00784091d7236846c684c91b2610f406b81d103da07ac75f8eb30bfa41dc7588d950f921d8c441857c9b2712ac6c94da180a612ac76186471b42364e6c984449b431b843238d9700262144429909b11624aa414e82a902de3ab47558ea521de14fc6cfc355029d365e6cb8ec30c8e4e04370885311624aa414e82a91b3b3ab475590ef1b3308e4a5a4d978956363421f8d938a7e358a6c6c96301ee01a42558851228e426c4348d931b2a3ac46c68d909b2b03dc0348fed2746035c9028ebf1d66079c752938906ba46626c9c8511102133c75f853b0bfa1d8c2be4d9181da1b9c2704aff84023b0c37380ed15fe133c2648ebf1d7214ec6d7907925a12bfe373896301ee01a407684ab15fe451c43484e11b1b17f49ce8ebe95ff4f9c6b1485782f63af22eac4b9118e45042228aff1d72175442b8ebe9b17191c65993812a361a5a402cf9320f51fa615980788df705cc71d465b85f60aec40286d28b471abc7618ebf09760c9c18f82d90b463aac75682ff0dbe196a2d1d3c504820c9ca0387250e42360436a86fb1d761fa419393c50daa3b0c25786430dbe501c20d8d811d6e1de42d18d8b01aa11d423b848d1d6a10142208853228e224c43486d3016e13726c5c327278a1b54761806d280e47bc1ef8e8f1b131ee475946fb8dfa1bec33a84890b4641ca6c3c35507b20fdc754941303aa4e2487e4d85a2323a9a6bec0650f6e09b442f801508c535d66bc8eaf011e35d471d83e507e63ac407c91951d4e0214891826d06be08b47528eab251a0b64b134d79810e4f326bac0651aea35dc6b8808507ca0d549ba8ea69aef596c3f287f7040a3a940d38d7106b63acc6ba80851d4e04549d34d75913a09b43cb8005282135c613e9123222a00049534d6f851a0a5c7558e3b0796485c75d43cb852a1b94076824d05fe193c25c8d7f2d4a35b4407886926f60c4c27083b5079617643b8915f10121d243a5924905a935b632784b9228e1fcc22080151eed35a607682ff052e51b2610c0e903b230826b3c4b10956) (ReplayFast.packedGroup 6 0x3acc06b920505fa07b40f38ea51d7e0d949c488570f8e204c87d94471d5608ec7798eb1052a0fa413e86430dba0b0c36f82c506213bce16c82132169215e95288569dbf01a407b89eb1d5e44e4755907b00364e8c1478eb105ca0b1c5554e1b9c363ab4332937e9c37131475c84bf1d76132c253806901ee07ac77a8ec31dbe3ac403f92b71c0e386a76fc2ff01ee44e475c80891d7e3aec14a80ed1d5608b4137816f1dbe3a9413b90fb1de53bd6a0b84cd1e193b7e756835f1ac5054e0f0806306ca00348a5916b0fe6004413f400d801600340a94237810e08cc11b8f851d560a5c71cd1391c7538de0ea81d71c433a941b78eb28d2f021c3388eb700ce197c76080d90196032406286971c7603ec07b87d91d763aa475884ab0dce0bbc16382a522c20c4c40a886d1b961ef475e46978cbe3b0406c803d055601cc3cb91730d2e4e0c758469782023aec34b84ab095e3adc3388ec28d2f03f475481011d76036406580c90f7e212c01e8643010e360434b8eb72582231c57f853900261e743f28e21017a0be417d8eb31d8619a43378e331d4a151487e8ebf06aa51c42fb83e523d938ce1b78167022e57fa710c061220a227475281d303ae3a9c759836f26f11a5e07e8ea902023aec06c80cb007a018404386711d860bec882889d15fe3a940ec8e210c8609343cb879f222a22c41178ead0ce219947618ec105561b8434b924b196508be11782f7052209e2718c1011d7612a425584ad095e3ae475b8ebf1d8610542ae95529c5b03e471d80fd1d52040475d80d91c5a3ab47188e2f050938c606c80f91c7603f47548e2d1d5a38cc75b8e31050938ce07e8ea901f238ec0ea808700c2040475d80d90196032479385452d6614e475f87970f42227443682fb1d86493436f91dd0bed38c601980cb08a538be6c084a9095612b475c8eb71d7e11e4b564e2d83aa0bdc3fb4dad8a7215146d64e2b83c607647528ea902de36c471d4e299b0200bc08d8e290e5652843ac82869c530414018802f0a7219a41438355029e1f2442a92931d6e1aac9688eb89c4b212c3df8e2506aa0dbc713c1511d493896829828b1d6e388e32184449c43157475f47ad895a47022adc5a700de07e426591ef01b236042ad8eb101f238ec3d68e1f8fee3ab23d6d6af278a1d6c1b4866b0e55156e2d381f91b021eb475c90910b52156c87386b121751eb670f85a7099607e48f780d900c6360404484a90f6e217c3d68ebd24663ad49c8840708bd1eb606c80630952022406187e5011e180c3d6820b034e0f949d39375003a00c43158c229c3f018c99b961126ee3ae40188ebd274e069c3d64e1b893a4e445814e198a720bfc70c921728be3aaa70cc7f521360d7c0a84e15802600540a687c504f1384e4288853213643ec0a6801104f1239607d913911c9381e02888e49c0b21a443291312c3d37fe89c907b1d5600846cc828f1d593666332937f08a52836062907a911f190c32686dd0de63b023ecc06901f2035a2a1c35506de44647524235a59248b203acebf00ea14ec75e81711d5207642a08543222a356c1aa806101b21f64759836f1d5a0a6c8dd879d0f421f944368235113a003413b423583b2036406580c9018e35fc1788ded05fe3aec300904304160fc43c788e7118208d4375864d04f51f660ec8d5b02be055c03080d901920fac2bc8df7113a3ac417e830102023ab47618ebb0826180475c820b1bf21f8c6cc91d48af302140008ea7141a102e0d3819c80eb3afc6ad80751d7e223c42580cb0bf6089475481d90bbe165421f92d10806101475c84751d6a41a4246861c80eb057c6ad884b00ea3aa40ec80d90196032406391e707de3aec0808ded1d623ab41f996bb19290fbe3008ce280eb07f49c6821701fa088c11281711d623af42fe853b152a01d46579261087e22041f7840b0fb215e26ccc2a71d56017c6cc4dfd81b2031c8dd96b323560a6c75580371d5a08e4b114dfb80e203f40be8d5b02be040475d80d9019637e49258eb7228221543d091bb2d6646ac14d8eab006e36647564df982023aec07e8ea901b2032c0648eb5272246a43cb87a1108a21b4a0c84db0b2a17ec30085f11d7d37de0eb82f3113937a61598441107747cc8dd441386de3acc1b683751ab6055c0ad806b06aa024426480d701b2104c75e81711d5220ec6f1c6af1d5d20ee1f581d7010e0be40618f171076069c90c819d1d4d375e04382f92295104e06c809100e215bc0c380fd1d620ab41f48dd30f3a20ac8958ec10cbe1abc87684129ab7056c03584a71bd2378c6eb815f094e115c035815f1bb237a40c38d5b1d7638ec05c815b06aa37dc76184b509763ae475f809125ad37de32196e50ce23abc7568edd0536450a6adc0b9017e12ac25484ad095e3adc75c8ebf1d860244b568fed1ab63ac26f4cdd91c7602e406084a702be0d546f48ebb095612a42578eb71d723b0c92596ad1d6a190c33891a91d5a1e5c14d911504f937a66ec8e3b01720304253815f02b637d475b84b71bd23afa6fac3551b02492cb6c84511d6a190c3ad8419007e0db4756829b233d37660b98dd89bdb0bc417b8eb123e23aba6f5c4c31bd3183c2fb4dd982de37a46ec8eba9bd3057c6f44de382be378c0c380fb1d7637a625584a91d6e37968488eb89bc702e405f938d01fa12ac25484ad095e)))) (q (q (ReplayFast.packedGroup 6 0x4df26c4ce3b07e2416c760865f1d8641a475281f503ee3622834d05b1d82197c76186651d6e12e483990691d7e07b47f850739c760a0c11c8324a0d33adc2a2864303a20d540a8905f8f9221547b9505b856638ea7ccc2850cbe576c75b86c91f313fc66d28ea89f333b04141835503a2056c7528f990a8a3afc0fc81f303da3acc7538ea9223236943e391310c8a204c41687e31d6203a41f988f70736370c3738ff09f330a0c0ad8ea506aa0a1432181d102a21f2484d88550f3a3e6471d8079000e110a7ccc283062219147548eb12d020fcc5794f939d7a07bc753815b21de0a24b578eab0cbe3abc7609087073e0aa43b18af09ee715142224f2f8f2e1efc95e4f1783a20c0425c8ef50a8a3afc0f98ea727123c3604291289deb127c5db8087001e3abc223864327893bce16c83229c3752842284da583fa362e0a4817c9b0f492c75a4d5f80de0dfa6aec2ff053e129c26584bf098a3afc75d8eb901ce357c6ae4d838c8e5cac2224d759d4a151475f82812cc11a5e1208eaf04723aac29c80330056009417d8ec30d2e499c75f85451d6e19c43f5c4cd08b11a5e17d8ec305de3ac434b8e2c8c9707d40b3464581f241ec77a8ec08a830dbc188854123fe3aea2a0d2b71d6a0dd41b68d8127fe1cac1888ea906de3acc71b80eb0a8247f414245418c86199432f8eb71d86019c2558405060211048a3914b010a1dec75385a71d7d0fc68768325854e3aaa12ec0fd240908c6255803d15fe1e8443687971096039c1188ec30dc2191c27092c122823ae426385d31d7d08c601e8aff0f4221b43cb884b0992133c75c8ebf22824b4429d85450a82192c3228ebd1d4a08c482181711d5108c6065803d15fe1e743f287990fd635fc36f868302e23aa41f083e507e20c9483182c5046209721f0c0e707c1358e0db8eb30c8612ac55f8ead02920a149e2801f1b492b7676086011b212afe1888ea900d22b74327864d1d863b043d78eb91ac603e475882f107e6511c55f87f49ac7132404880d703e23a9c8eb8de295bb08b41888ea901d60754034827b0fea426c55f815121fa35d41f9854527120bfc7588ebf011a3b0c07c92668f9720f40db8eb306223aa40ea88391d5a223c3fa909b02a243f429c85450f964e22447c22d1eee511c13d8ec305e2130c4478eb0907303ec1888ea903aa2f04874907b23ea3ad400f8ebf080a0a142a28643107120f60db8eb306223aa40ea82a9051e0a845e08ec11d5a3ac495b80f9100a41ec75a8d6706aa007c20282850c861f5475d91f51d7e151441cd09d02a11f569ff83711b020da439592b71d6a10141aa8d6701f20c447548bc103aa01a43d78eb90882214484d815121fa361c2a29389286e0c7c75f81f3098e47a20dbc3111d520754033835d10723aec25580eb147a3ab40db82a905423b0475892b701f241ec75a801f080a0a14321865f08823b0c42888550602426c42396da836f019c1888ea903aa12ac0758a3d1d5a0d741f5843b157e214456e87c7226220f441687e31bae0e6c1ca820b040a3abc1a18601048206dc04280c306023b0c142866f0c86197c7c88eb907af102422041b7836e1f54827916525ea0f5c18092c695bb0c4475481d500ce054487e854500164e2475f80c3011a07cc17983011d623b0c07c9202957f0c4475480eb03aa35fc84d87e5105644641028395077625f251ec35d045a0a3c17e827711671fd43f9909b2296211e00590fc90730d741888ea903aa1f0c756822d051e0bf413b929b0fea3a9c84d81510a7215143e5cebf03e6183caaf47c38f8643a475a47c381f60c4475483eb077e09340ea880526221f0c8ff8eb107f20bcc75882a1157e24a41268067147a2bf412b82e5225e4f1425c865f1d851f0e6c18ec08d370d747524699a2723aaa214cec106ff258c06b431b8ef63b0a188cf0d009b3ab41888ec306363ac40268ec10c920bfc0bd816f1d7a3a9414e876306be09f43fc88b306fe43a47798eba86ff192434c920719650c6e0268ec10c920bfc14c86e302f63af40b78ea50ec60d7c13e87f911661a6a188cead06363ac41bf8eb7099a0c44757804d1d82258c07b80691072035a1bfc04d1d820a640bd8ebd05e210a43268ebb21d23ad40b78ea50a7e0d7cb6f431b82f63ab43e1831b07ee0dfa18dc7c306aa3af4034804d1d82258c7f68ebf01ee0c9c85a86f5058a3aec4238eb7099a0c449d187d9240a3abc75981e71d4a08cc753853d06351f0e75e8069009a3b044b18fed1d7e03dc0b78ea50a7a1f0c19390b50dea0b1475d88471d6e133418893a30fb23abc75981e704660d9418d8ea68f873af4760876f07ee3acc1ad829d0ec62b72026cd8b1d6e01346b18ec31d661f0c75892b702f63ad475e8e1b1d5a0d6c0b78ea50a7e07843e587c910aa513c93084a7111d386e379865f281e43443504d8b81ee362c7568d99004241ea6c5ce1b1d6609bc07b907b02de381c752837706ca2b5a3e1cd8b0f85358e0268ec31b1603dc78b8eb10f871f0c6b14f29a88e3aaa78bc3f723453c3607b907b003e0a1477a8ec10cca197c75b804d1d853bd6029805118873aac6598c429dbf49140a84e1b9c363b7a779c6e12551215e99b8eb890730bbc0e881ed03d6079c0f48ebf1d663a9c75283e9073e0d749c483d7107244c442b4311899a03dc034808f13d6) (q (ReplayFast.packedGroup 6 0x3b0414e80108573034475687cd15be2352008c2b90d123ac40088e3b01a23ab437d8ea503ea3accb2f888fa40e3aaa37dc6fb002238ec3e2c3110292060237dc2b90d123ac40088e3b01a23ab406a80c9240e3aacb2f822d1d6607d4752835f04ee09ec44782ff0c863adc76184570dea0cee2c384f88573004471d83111d52034475681d101aa36043fa909b10561bec75282b924820d7c75f8ea721fa05440f881050a72151475983771d6e0fac22b9067072a00cc20b877b067a0cec3338ec28df707d475986fb0f8a3af237dc0110df51f163fa882b03263b040088e3b06223aa40688ead06b60fac8954689802238ec1888ea901d2064c76080d11d5a0a640e880d5019228f427c85fb0f8a36144bb8eb307da082c3f1882906b65b9c344839a92ef17ec1888ea901d2034475681f503e23a949c483f312ed36161888ea901d207443fa87e51b8528f636f87c581a23ab40088e3b03263b0414c83111d5203a40688ead05e207441f98315101e204489887f30fca082c15c8ebf0bfe3af40b98ea506be368c87e42b983f236147594193802238ec1888ea901a23ab46c082b91d620bc407481928573035406486fd064613e482c96c6832703447568a3d1d7e36ec15c808500163a9c0f781f11d4a3acc0c983650f8928f651e81f71d4928f60f98ea703f23acc0688ead06ca466c3e2c7c5147936ee25b908f1d6d28f60688ead002238ec90b8f288573004471d92171d560344756806503a2030c3da909b21f628f415c8ea4947b034475681f51d660d6ca2342b9802238ec90b8eab01a23ab403281d103264e240f88a3d1d65064e0688ead03a24a0a008c0d11d5a064c75981f503e23a94753801121364902008c0111d82064c75981f91d7e07c40f58ea901c60ae475b908f1d4e02140688ead00ca07443ce91b31d5636ec061508f897612cc846cec320ee3ae26ddc0d11d5a0bdc1788dba8573064c75981f11d4e02140f58ea901c607e475f81f51d4a4e240088ec101a23ab40e884b70a8a4fbc9ea95b921363ac417b879d1d5e46cc1368eaa8327004476080d11d5a074406a80c905fa0ae475281ef03ee07a47538ebf1d52021407181931d621bf41f5908d0fbe082c2fd84f8a11b0344756806503a24eb444e8eb9097612dc7618eb720ef1054a0b419385723a940f48ea901c607bc753808503ee3afc0088ec101a23ab40e880d501920a5c1f69077041617ec27c80d11d5a0bf403281d10dbe1bc447b8ec30326202a83bc2b91d4a07a475480e303de3a9c04281f71d7e034475682fd00ca07443ef87e5113a596c25b864320ee3ada15cc0d11d5a0d9417e81d1211a0ae475480e30fed42360688ead0f8e43ec14d80d11d5a0d940088ec103a219f4a1490f901ca3aac6ddceaf1d6209b616c91a480230344756829f0022038c75481e903ce07ac7528ea71d660d9415c929b213600146dd401180220344756829f03a209b475b864d2d4a0bf47598adf1f0b440c8dd426da11a3ae404480d11d5a0a7c8478ebf0022074484e91a9236601cc75a8eab000a41bc321826d1f0a0bdc75893971d5d427604480d11d5a1e5c3cd87bf27563acc0fa81f11d4a4904753508d882a0344756829f0d02035499b909f0c86423475a803f00e61e5c88a914d1d5e18ac3578676a11b424424388c9131e10ba008c0d11d5a0a7c8468ec30172423c75f84b71d6e004403d508f81a23ab40e881f703f23a9433e8eb2a11b02e406080d11d5a074425d8ebf03ee07e45df8eb291ab0d947594011a22a1efc06080d11d5a4234321914d04f209f47578011211e3a941b28eb303d607e47548ebf11aa12cc29c8de4a11f07dc75f84b31b4142363df80b901a23ab40e8908d1d6641dc75f81f70cfa3a92846c1eb03ea07c40fc8ea91d4a4e2475f88d5096614e4b568eb8a0ef12cc42b4f998eee1c1a7c9c0e901ca362675483111c7536160fb81f31d4a4e2495e4adf83a207d40f881f91d4a4e249f68ebe93c70bbc163911690733aac01e8078857307a40f382b88f8707d40f882b99b0a3a920b0c0e507d20bcc4f196ce81a31f0c0688e3b02b63622068c0d10f8607a475480e300c207dc75f81ef1d4e07d4759883903a2032403987970f3e1e6c8b9881302c20a0cb57822b04723abc75594491bae0ae475884bb095a0b141918ec30dea3aea0b0c15b0f8503463e180d1019a360401e803f1d563ad411c828505061d6c1b6816108211f0e56f87c31d8236241aa83111d523e647618ea5107207443228eb101d20bd43718f9307e6054418a88130f8d1f0e6c48f991d863a9406490771d6e1f0c321937ca0ef36a4839c66505093e6641c8f990192007c83d8adf95be36947524adf9d5207ac75981ed1d7e20e456f8f9906352b7e75481eb1d66079c753883901aa03440668d7f04823abc1cf94c90426286456f83b72601416e01e8eaa9f2707f40a481810a7203244fd8eb70a8a3afc0fc8eb31e2f06dc34c49fb81aa03244fd907a9b130324402483990723a940fa81f71d663afc6c481731f260c6a41ccf171072362278bc283003e032483d8d889073416c32190730cbe19947618eb70f8712e406492b51d6a0d541888ea91e2e3aec90b8eab10721f0c7594f17897210140758f1708823acc42881f103f2426c9c491991d7d41ce760864520d30abc758505b8192) (ReplayFast.packedGroup 6 0x1a523e5c01100d204045e091771d86115c75f84bb20f6008490b8eab0dfa198c4028d990d520d542a08eb7217e1f2c752486781c646aa427c3111c763ab414d86c9087619e47568643062238ec25c84e31ef24534755826d1d5d138e3fc911510aa1e5c220800700f10fc625c806705f6021c1f881e503c607647598ea51d521e342718643109d138e25c84e3109f03f4138832702e21b7c75e853b0bfa478c22244e38c9e3ab41b7828887e309c425c806705f6021c44e879709c6213c3278ead21da3aac01e83f100e5213e04382fb0972019c138884e89c7019c13887b710aa22743cb864309c51f16138806706224adc7548eb503b245223c6c3e504e20fdc75481d9220e0f8215ec323058a1b249ff843b1b02131c3448eb9228221348a988590f8a198c4338eaf05f651dc3c682bd07aa06447598ea70b4e5c0a433c4c71d72450442a87a104e20b643e6d6b31d551f169e282850f873abc11582bb85f60aea344c2710022190c3448e3b0f863ab487693c51cb60a141918eab1d5e133c11582c5007a3b0c17d82bb10021e6c15380728f87190c32787ada49a3b0a344c01106223aa45e087af1d72195e26387d88aab15542adc2a11d55155687682951d59115e07d84c1052701a40088bc101ad079e4f18193a3de3aba05dc31100d2004426580bb081a10540f38ec10852064c14981808853008403f8eb11b920c4475480e9082a3ae4044840d1d6a00c475d849d025a12a42148ebd0c06136c4df886710ca216444e8df72832074c75985952c4a3a9a214cdc906223aa407493771b9619743328ec31d5a1b94032889d07e60a548b441e7817610542068eb5005a132c00881e7093a04b43ec8eb1055e2c0a0f3c4cb00d200440f38ea50527157478a41e78176103400884150f8a064e265854d0c1e40042f8906d0d8616ec25140bb89960c44754961108a214e42a6855d1d7a3a9405d8ead0ce219947618ec112c60a4c0c981e71d75064e25781928527004417a827a83cf3b044b1801101f647820c9c1d500c609c430186e11c0a138205dc4cb08a2157475285550a72584432183111d5201a40088d8101763aec0f3827105263b0432b865d1d860bfc8ce815303263a9c7598e07011a308c1f1429383ce02ec75d84cb06223aa4008896301a2064c178827b8fb23ac20c9d6110c86132c22885390aba3a940ea81931d6609c46bc919d1d5e156c75341e781763aec1888ea9099611442ae8ea503aa14e4b088643018212bc76194171d8203441af8ede83270d94a1596e081a30a4c14c8eab240e3ac205dc4cb08a21574034801101f601347619417085101361888ea91d4a075470c401180223aec02684a91d7212b475f81931d6e02ecb7f8ebc8177034475680111d7601342568ebf03f23acc0fb8ea506ca07b475481f3271209c430183eb232d01360088ebb04e2079c0268ea908ae38ec05d8eb303ea3a940fc8ebf0c0207c49c48ea701a23ab41af9241232e1f1c1f990fb1d62481c755822d051e09ea05dc0111d7609c40f384571c7602ec0268ea901a23ab403281d105fa030c3f286891d4a07dc75f860107d6082a344c0d11d5a004475d827105fa064c75b81530a7227ea05dc0111d7609c40c98eb701a23ab406a8089010a02ec75c8ea7082a07bc0f88ea51d66054c29c845088af004475d827101a23ab422b80850002002c75381ef03e23a9475994532565115e0088ebb04e2079c0688ead03a2115c760829f00ee0bf475981f503e23a9475391bb0f2e1efc9204457809a3aa40088ebb04e2064c75b80d11d5a035422b8ec30cba17cc75a868905fa0bdc7598eaf03f21abc75f91a9025a18048df468980223aec13881e701a23ab40e891ea88af004475d827103263adc0688ead00ca074406a82ff22961e6c8d491ab1d6a00dc001840d08a2473c219853925c644b42a98ea4809b004475d827101a23ab40e8804d03d207ac71d8ea5294e3aca138c0e701d636220f3c64303ce38ec1888ea903263adc0088ebb01a23ab406a845308ae4cdc20684170a723ae424e80892722057475292631d6607c40fc8ea70b6a3afc2cb8cc683cf190c0c98eb701a23ab40e880d503ce114c99b840d1d723ad4044803f053659c20f3c0d11d5a0bf413a82711d663e143e1419381a23ab40c98ea503ea3acc17e80111d7607a475480eb03ce38ec25586fb0c9e1a2476146fb85363e0a344c0111d76064c75281e91d5203ac0f78ea7010a07440688ead00ca07d475982fd03ee3afc3d686df01aa0ae632186dc83cf064c752817300223aec0c98ea503d23aa40fb8ebf0c023af430f853b02ba338a0c9c0111d7612ac0688ead03a2079c75480eb0326151475f81f903e63acc753938905fa0d94786419380223aec0f38ea901d612ac0c98eb303e23a9c8ce80d11d5a0bc475881931d66004475d81e71d5212ac0758f271c76034475692071d560a3c1af8abe8327004475d81e71d5212ac0758f271c76064c75e80c91e2d079e0088ebb09560344756804d03ce07b40f58e3b1d4e3afc75980e70a8a23c20c9c0111d7612ac0688ead0a7e064c754804d03ce07ac71d8ea71d66039c47841938a7e004475d84ab01a23ab403281d101d6180c15c87c92262215443688830fc610fc22293b10f7a15f491b820b001e0edc8a582f113e500460688ead0326))) (q (ReplayFast.packedGroup 6 0x38ec32786fa832f129c06580c31d661f347568065022a3a9c04282f90f6a452c3db90fb1126451c42f81971d860f5c26284c7097a3adc75f8ebb0c9e101c00a84051eee3ad46b78eb10da61b7c95b83270f1a38ea203c4a708810f5e08a8ea7010a0be425387cd1d5a01943db885f032e3ae476184a7010a0be403287b710be452c8a384070b2e3afc2658eb70c9e0f5a203c4a7006200742318461080e11dc2198eb4832f129c26684cf09923adc75f87f51d71030e3e68ead00ca0454753808505f207740cb88790186129c26684cf09921edc75b8ebf1d72217c3fac59711e5030e0cb8879022a3a9c0ee87cd1d5a021408c811705f200a40088d810186190c33385631d6e3b043ff88111d5e1fd43578ebf1d7212dc2cb8d7c90230be4119839f229a1fc48a982be8fff004414c829f1d621f6471d47f58d5a1abc395875918ae3612061c0290046004406b819710f2045475387cd1d5a046408b8031040e030c4088eb8818700c40cb80c30fea3adc43c81151d4e021417c81dd0f9a3ab40328117023200a4011801101ae081c3db885f081201940088d8108c616546c2872b0d5a1ffa6c2c55f0bf1030e0cb8879022a3a9c04282f903ba1f3475680650062045c08c80290046004406b82070f6e217c06187d1020a360475f8d851d72165c782839f1d5e1ab4395846308123adc2b087ea9b0b3a9c408c0650d5e1ffe3ff8eae840f36044088ebf096e12cc75b8eb90fd61aac1034811802236043fa8eb709563aec40884b11d71204636e84f10d561cac2af85f68feb15743f540c3832e21e408a8ea703ba1f347568065010a046408b82f9006236040618d891d7e1fd425584a91d6e3ae42ae86672d591fd601881170232065c08a8ea703ba021417c87cd1d5a019443c80c30052008c00884a701ae362475f88110fea3aec9c691f701f63aa47588e3b07da0a5c18a86df1b0a3adc2588eb90dba190c8a68de29b0b36046c24d899b0212dc75b8d858cce4a4a43cc0230052004406c82710f67035c2618eba832f008c01480111d86065c06c827101ae3aec26087b8832f3b0c08a8ea703ba1f347568065010a0be40cb8d850f6a452c87d91471b1214e443c8eb70c9e111c00a87b29b131ee43e68ead00ca0454753808505f207746c287b521f600c49478eb70c9e0d6ca0a94471ade0a6c7558eb1240e38ea6c2c117022a12ec25c84b51d7e3adc75c90a52d59065e76187cd1d5a019408a80311b0a1c7c3ac8197095e12e475d90671d6d065e7618ea703ba021417c802f01861f443f2877b1d7e065c2638adf1d1d065e0ee8105004600a400880d70bf217dc2ca85fb044a065c75483c70415361608c81171b0218ac3954d5d822e045401884bb095e12e475f8ebb1d6e429483347cd82ae1f324f9c66b0ce61caa3e6c02f05050be601789f305061f3476182f91d6e27cc0608105002236041aa83391aba190c33486db147a528408c85171d4a17e475f905f233135764f98b47805e0a123e6c9f3005e1b2417d8eaf1b1227cc017828305f63abc35882f51d620c0475986c905f23adc4f980c1017a02dc082802f06aa0dbc1b88ea5050a190c33a87cd1c761a543ea8eba8f9b3a7487e8eb52136509c3ce87cc85f327cc6c082f91d721e8c5a38ec28f4700c401787a30ce21aac19c8d5c968f27cc017828305f23ae426282fb1d5e1ac40188d810672386a17cc9f3005e116c5a3833905f23acc1b78d851d860bec7578d8985861b0496582849b0b3a9401886710fd6144c714811e85f30ce44f980311b020c0417c8ec31d5e19c43568d5da9421faa663c023005203ec8a84b4788b627cc01782870f4618ac9658adf8d761b041614abfa5aa3a9251ec6692c7127ce75682f11d62004401489f305fa3acc01180d705ee3abc01782c3062e0f7a4f9c0231d5a26fc75d82f71d5e0bc475882fd1d660bfc76180b7020a00446c084cf1d7e0f8c88783df06aa0ce475483e50d5a1804b008373232e3a924dfc2ff1d8600442618dec848f0914120803308a6131435d423d8c920bfc14f82790ff221b46ae40af8c8600bc00f80111b0209c44df8ea502ce3b5c3ac8247047a43847578eab1d5a01fc71d80af045d26fe25782710c86018c4df89f31d5a09043328eaf1d82021c17d86e10f6a27ee44986d293e726fc138822b0056004417f89f3010e02247578eb90476131475587d91c760a44057827893e70bfc03184af04e208ac8a587f306be09fa4dfc02b004a078c0ea81e11d7e3aa475984cb274523be19b952f2a7522be03180651ba23a920a8c4af097212d475d8eb71d72024446e401383c2018c13889bf13c61e5c3cd884b0f7e054487e85390016004c4bb8ec311de3adc25588c71bae190c45749e384e246aa4dfc1e100c609c40008007000600f487e8eab0f9244c487688550c86231c75b86711d8625de2578301229523c6138928a91cb0a5ca0248d585b20c92441c27109a63ae409684a909b5211e26680110fb2006c03f47cb9d5a08b475b8f770ff221549d88dbf1d5a3adc1168f770fea426c3f984b905fe01941888ea908ae3aec13887cb1d7a05cc6e58ea522960d7c42347cb84e23ab475b822d1eee1fe443683111d522d1c3de86e5256e3ac234ac101002201a45e091771d864adc75a92171d561f2c756822d0d2a237475b469591ca) (q (ReplayFast.packedGroup 6 0x8c0148d6f040e0754754831125ae38ec6b48eba82c7003475f811502323adc0618ea50a7e3af429c811d1d5a003475f82f902c6075475483110ac638ec761829b28d9058e0618ea5023a3ab41af853901863a9417c81052252003475f811f1d4e008c014801101123ae426385a92b76035a08ec11d02323adc0618ea5020a00bc5a38643088a214484d8d9f050504760b1800d1d7e045408f8ea7023a046c0618ea505f204140178d8104fe38ec1888ea903aa1a6c7618a3d09720dcc143469b823e3a9c08e81191d6e00c400e8023005200bc6c08283050a308c32c86679d8219141008eb084ff046475b80c31d4a14e40b1800d1d7e045417c8105006200740118029005e09fc3d881d503c23aa47598667221e36c4b4c94631d55199e29c81191d6e030c752853f276a3af22b1c4cf276909fe0068ebf023e3a9c01880110112000475c91ab098e16a423a87a10be211dc43691de82c7003475f8115023e3a9c08c8eb701863a9417c8105004600a401780111d764b5c2608ea901ae075407d8e3b02c614e429f8ebd0c1e17c42d48eb901121ec20b1c1191d6e0be48f34115804600a400880d904e2035c2608eba801b047c7538115001a0d548bf400d801a3ab408a80c31d4a078c08c8eb70a8a047c753811d02360be4082802f1b0246643e4885502c645ac0438089001e3abc75c84470c860a1c35883710e55058e017827e822b0034756802f1d6604540b1827f84fe0c6e321828482c73acc08c8eb7020a030c752811503c6151417c916b09720c6a006c16302323adc2b18ec30c9e030c75281e30a8a0be4082827f001a45aa2b1c0c31d4a078c08c8eb70a8a0be40828879225a12e604380891b423aba12ec64f1ade081e97296a3088d047e25c8eb300520974758802300223e4c2b180d7023e3ab406181191d6e3a9410384ab1ace4e3471d8ea9221a233a103c4b91d660044886825d1d623e4c10344b984ba3ac408f8ead01863a941b284b884bb0974761811f1d5a030c75281db05f200a400888790ac61f643fb8e3a8ac7097476180c31d4a076c04281191d6e018c17c84a70992133c3db8eb91d7e21542048545087d12e67c9811f1d5a081c08c8eb701863a9401180290022129c25580d71d7603ec9c68e3b0f123aa212ec1191d6e047c756864f01863a9412e835f04fd09760618ea5023e3ab41af825c880f450475c427f82323adc0618ea5020a008c014801101b209c406b8ebb098212f475f92d51d71047e01782850312046475b80c3004600a4017801104fe0a0c1aa8339023e145c2898207094e12dc06b95bb1d7d0dce1aa912884ff190c08c8eb701863a940828023005200bc00880d904e2035c75d84c1097a0a0c75f8eb906aa4b5212ec1191d6e12e4103c0c31d4a02140ed810505f244a208cc119040e0454759420782320d5400883e282c7030c1af8ea4829f1b7c37287ac823304642658ebf01863a9425381e3097e3aec138810505f2131475c80892251046600881191d76053c6638e3a829f053c0b18eb0829f046475d80290022237208cc03108a6190c22882f904e2097475f80bb1c76058c0a78eb10f8e426c08c90fb0f3a3ab48d5800504fd058e018845105f2053c3e3909b21f61e740b182071d590976138803108a6190c22885130a72030c75282f9020a36040f184ad22d602140068ea71d5a046c4f941639f2646a4b6a8eb528463b0208cc029002236040b188dd02a2046475d4197832e01ca103c29711ca065e0028276829f030c75281050a72053a0b1c0c31d4a0be408280230052004406b87d901b203f471d8ea903aa43f4894909b00021e748d5411989523b0c3d18eb8822b1a6c061c1151d4e00c40cb81631d6e030c0ef92391d7d030e01480230022065c06b80c31d524e3408c8ec304ba3ac437284af080e03643e68ead022a3a9c04282071ac1030e08c8ec31aba030a103c1631d6e065c01892548187045475381d3032e058c75b803124aa1f3475681151d4e021417c8029004600440cb80d701b2101c06187eb1d65058e08c8ec3080e00a40118011032e035c06c87cd1d5a045475382f90c9e12e40b18ea903a65a920b1c0d9062251b471d4119880e00a40118011032e035c06c80c31d661f347568065022a3a9c0428119022e0be40188d810d563ae43338373040e1cac35683e31d5e0d540b1823321f21fc43f9915310b2452c15f81910ac50dce00880c306e63aca333cd810022045c08c80c31d661aac75c86430cce1fd475b46ab8d560dcc39547f5880e00a40118011032e035c06c87cd1d5a045475382f909625a940e98ea906223e0c71d47eba21a448a2b1c62b08c61fac2048eb6880f00a40cb87cd1d5a046408b80311b021ffc76084070cc23ada203c0290022065c3e68ead080e3b0c6b78eb10fb20f5a203c1170232065c0148d810f9a3ab43ff8ec10ac61b7437982951d610dce1b983e287af0a6c71d4197832e1f3475681151d4e046413888791d763b0c25f84c1097a3adc75f85b51d72193c2cb83d7080e38ec07280e31d623aa44278cf0880f3a9c1388ebb097a3ae42608ebf0b2e12fc76183111d5203a475884070d2a19e2203cead04e23aec25f8eb70c9e2cea1ebcd6f1d620a6c48c8e3a832f129c3e68ead022a3a9c17c819703be074c75f8ea9099e132c1888ec31d6e) (ReplayFast.packedGroup 6 0x1f6407c9207100a4dfc7558643036e1f5475942058fc60c4475481731d4a0754255806704e2003417a83f31b86452c1028601010a069c6ea8ebe87973adc1008ec106223aa43d78eb901221b9417a80690956019c13880110796204c0b98ea503aa0fcc3da89412a1e24a21e5c31107951a7e1888ea9095613242678eb91d7e1ebc56e41979d6e3ab40cb8eab045a1a7c7618d691eee38ec3f98311101e0f2e75483f326f5065e178806704e2129c065800d00220f2c76184c9099e3ae475f808908121aac3da889d229643ec3cb9147087e36b41aa81971c711aae0ec81e31d523a94188827f1c7620ec968469f85e20c0c2648eb9099e3afc0448271094e363471d803d1b6259c40ec8ea88d370c0c76184c91d72133c75f808900ce09c4253823904823aac75782ef1c561ed440193828cab3ac43738f93050a08e41208eab1d5e0a9489b447983c60794710411d88f2133408e44798a9e004472d445989963604322845908f20a12322c0330509185e008854f23c1183e15982a71d823aac32f90ec8a9f153c14445aba55e3afa2a7d0ed1d5600f407e8ea902023aec03080d91c6e0a9c039879b050a4f147178eaf1bae38b471045439d623aac3578d9689f300f406c886700e63aa415180fd1d61138e00680110a7214fc752836f02cd123614b8f9323a90b262068f931b22138476086e5282e3b0a0a7ceb5007e0a5c0a7803b10ad0ae675281e1177d01360268eac846f4e9c753415382a63ac476086f10986134c0088237018a031c9c680fb1d5238ec2718ead091a13e475282c91d5e150c15c81d91d7e153c6f542b986aa0bc415683f31f261b246bf82b91d6a00fca08916d0f3a1e7c4158813072a0c541dd891a85730bc47c98355252a3aac11d82ad001a017cb1180351d72103475b84b1057235c22a1ceb11d5238ec75684f91d4a0bc4156806107e63e4c00680110a850b260a98eb109a63b0411b938d1d5203ec71d84c30de2138c75684f91d4a123417882ad00c20fcc7c9800d00220b241aa8543a55e059c75f85891b7607646bb86430d3d0b260a98eb105e20ab41f98f930d92134c6bf90f921461fcc407830f0592246a27cc35f119d123611b84d3271a378211bceb10de2130c00882372ada035c0478eaf091a3ab4271c65f0db9123614a8f930de2130c2719115091a1e5c1f98ea9062209f2271c2b92299123614a82f11f261fcc88a880f0f2e0c3c1638eab242e09f68dd8e3a846f1bc426184f909ee3ac4008860f0c2e3afc7548dbb03b2123475682370c86138c13e80d689c701a403584b99a4e38ea246c01106e7197c72d423787e63e4c008806505e20a5411b8d771d5e38ec047806901ad054e76086f1098604040a986430d2a197c32e8e3b1d5a3adc27b829b06e63ad42438eb90962102422084e310aa45343d08eaf00f209b482d4373807e1014008829b28ae01e4752879700d6212c018802308810be627b85c109f109f64ba858b0d3d054e76084c30de21b7205cc355016e3ab414d827c816f0dbc38b400580d6038c7548f931d6209c475d80b9016e0364008896322ee23748fb81531d863adc75f88530c8e43ec13f82b31b0600dc002803d04f2367213fc53b1b69058e4b18f931d6209c475d801111ba3adc05c80b71d4a058c2a28ebf23ee01b41598ead0c9a0d7c271827c82c73a944b18f931d6209c475d801111ba3adc05c80b5016e058c75f91f7098201b475687ff0c9a3854709844082c73a944b18f931d6209c475d801111ba3adc05c816302a63dcc036864d1d59058e428885521361e849f780030fd1054e00880d904e23aec4b18f931d6245dc76188dd01ae3adc25e938108123ae2096c12d1d6e0a143218011080a00fc0a98ec302a23a74220827101c6215475d8ea90f420fdc03c91b505663b020a9c64300da004432f8ec102a6258c0188eba82a709c42558de8825b0a0c1b78ea506d20a143ad83550c8601b400680111b02576c839841913e63b0c760864502a2258c32a8e3b11ba00d41598ebb006e09c44f191c30f3e1e8475388b110da4aa426e8ebd08ee054c75a812d098a16ac23a41538a5210ba08fc3f72169041636481051d6e199408ec2470509046616181158d820bb2082c4b5108a1024a3b859510962e843df800d00220a2487385431d4d030e8738ea6806304048bb4023801a00ac00d802d0122258c75c8ec109623adc32e8f5c801b004401480230062046475b811f1d4e003425384b7096212ac75f8eb91d7616a423a84ed281900360068ebf02a63b0c25c811502c6030c75282f9020a047413f8ea8823b0dcc0068ebf022a0c4471d883b02323adc08e8ead0052008c0a98ec3001a3afc7f68eb106e60c4471d94590c9a3b043218163249a1bbc267811f1d4e00c4968843f1d7210142d484751d6a123445b437382a63b0c08e8ead001a3afc011802906e63aa41888fed1c760a5c758437382a63b0c25c800d1d7e04540b180c31d4a0be4082827f83aa44b20a9c00d1d7e04540b1811f1d4e046475b80c31d4a0be408280230052004413f8eb124123aec0a98ea903aa3c9c71d87d9098e3ae4044912c82a7003475f827f1d62058c0618ea5023a3ab408a82f902323adc32781531d660fdc07e832727621b7c4fd885284ff046475b811d1d5a193c0068ebf022a058c0618ea505f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c15284ab2b6906de102822b036e3aac11a8ead04860a1211ac04d1d8202ec76188471d62081407d8ebb0dce06dc75582a506223aa411a886b102623dc75988690fe63e4c178822d062a09dc1f283552ba106de115804d1d8202ec76188471d62081407d8ebb0dce43b475682f1053208d44358813036d08d6115804d1d8202ec76188471d62081407d8ebb0dce3e4c266827b08a508ae0268ec101763b0c4238eb1040a03ec75d86e71f26258c034800d0c8619c475682f1053208d440788150fe621b413c822b045a3aac028803504f7103420a8eb51b5e3ae211ac0bb1d86211c758804d1d8219c4756829905e2081407d8ebb0dce06da102c0bb1d86133414941e7a0f64dfc3d540bb8176034675d90e901f601347609139188502ee05d8eb7009a199a05dc04d1d8202ec06584bf098a3aec75c80d11d62481c95a849d272232cc66540d18176131475c808906223aa42658ebf03b212fc75d8601009a3b043708271094e032c364830305ea1c14068893f09be4ad49c840d18196013476082a50d3102ee0268ec1017641a405d804d1d82258c00880f923c2034475640bb809a3b044b1801101763ab40f38eb101f247820f3c0bb1d5a36a41888ea9040a3afc0f38eb303ae0fb422b8ebb095e013476086e306061b2475d8705128224fc87a41e7809a3b0437183030d92258c1888ea923ea0a0c75d87051c6e22bc25781e6840b013476086e30606258c36483111d5201a400884bb03b21dec75980d7050603ec4578ebb0e0a079e4a083f321e902ee05d8ebf09760134760896306223aa40088c2104f506de7c98311133101fe17884ab0c9a364443491470fe6493a026c04d1d7609c41888ea903ce3a940ea806300fe3ac46e481b71d86081475b865d282e4cdc2148eb91d7e4eb43008dc6840b06dc761804d1d760c4475487af1d7213240f38ea5001a004410285390a8a3afc11a80851d4e4fdc2d492c90be108d603f8eb11b92079c752806306223aa40ea804d1d7609c4255889d0fbe08142a28ebf0a7206dc76187af1d7213240088dc30bf617da102c3111d52079c752804d1d7609c403f8eb11b9212ac0ea8f6f009a3aec1888ea9036e3b0c3d7841d1d7106de03f8eb11b92013475d827106223aa40f38ea503aa018c25786e5040a3adc0db8ebd0f7a14fc70241b79d6e013475d81b71d5a35bc0cb83ca840b013475d84af00fe3ac46e4827106223aa40f38ea503aa018c1f980bb1d7e18042a087e70fbe204c44e937b010e002c14a8eaf232e3ab41aa96ae80ff0c447548bc1009a3aec13881e71d4a075403180f900fe3b0c257920720f63aac0108181040a3adc6cc8ead06be0bfc4599446840b013475d81e71d4a10ec0db883d0f9501fe0268ebb06223aa4008884708623adc3d78eb8809b079c188818103ce3a9422b8ebf009a3ac403f8eb70a8a1a040a986950dfa1a9c76192171d56162441e8b310d962cca026c2050d02054c76181e701f641ec01090671b320132102cdc91f261a040a98ec303ce3a941888ea908ae3afc25d81d51d6e41ac2a2801f00a6127c75a8611080a3ab422386431dea0d5414341e79b72081475d80fb08ae3afc29d92171d560c447548069002217fc11a84bf00fe3ac415085410fce204c0f3407f897e1a543d5807e846b0c447548235040a3aec22b8ebf0bfe1a040a98ec3097614ec29c8eb720d6014c75a926110a21f9444085410afa3ac43af86950dfa1a9a2a0cf931b8514ee1888ea903b2115c75f4205846a0c44754800d002208140ec81d31d7e3a9c2ae8eb70f5e3ae42d490e6840b08d400882051d624adc07c8bc10a8210c429d8ec31d7e131c2ae8d95111d15061888ea91d721ebc2ad8eb68a7717341028eb106222f042aa84d3046a00442188ec30a76154c03f84150c3e36645858e071d5914ee25685cd040a3ac495b8eb50aaa09c426982350a720c4475b8405087e451c43484e10d961b443e281730c3e273a218c4c90fb108d618881731d7a180c2188eb71d76155411a8ebf0c3e14ec6714235802210c475d83110c063adc75487af1d7208d41028eb10122195a11acea9002207640e98ebf1d4e131c11a85a90be110c63018eb7001a00440b38dd902e63af41888ea908ae3afc0ec85ff0a7615047588f9307e6082c3f191470861150634081531d86485c75592b70a82364a301c01106223aa403480bb21223afc0ec855b1d7612fc78a455b9d72134c1028eb1256e03e424e93911bfe2c0a102c5551b920c0c1888ea904e2134c0068011040a3adc1f981730176082c75f861f0fbe12b42ad909102ce3ae49d688af07f226c22adc3111d5236041f9820b0fbe3724181815f0ac215642ad889d00ca3c2c756455b810a26cc753917f07f115561888ea90c0636e2102c17306223aa43d78eb90956019c6e482711d7a180c1f9820504163ab43f187df052a35b444e8ec3083b021c6f1420586223aa43d78eb906223aa41f98303012201a40068d81040a0a84755823900a200d420d90ef083a0602102c40115e506de1888ea90f5e3ae421d81731d4a06dc8a382051d62156c75a86ab0c864dfc2aa83ca8ab701a40068053256a588c06582390ab60f2a355c4ab2441081625592b701f2481c4028eb51d560d54202883d1ac611020dbc1731d4a0c4475487af1d72024400882051d62) (ReplayFast.packedGroup 6 0x3afc1f882051d5e3accb57836f07ee3a94b328ea880ff129c06980cf002247dc25e8ebf1d7201fc05b4205800a3b040078e3b057a1ee20a8c0050062129c760800f1c7649fc1918ec30dbe1bf475d8271040a1e0c8d38f771d5a0544755803d25822bfc3cb87a1109621b48a084e11d72131c75f86010a8a36dc7544205801e38ec0db8ead02a20c920dbc00f07ad0546b5590ee81770014760800f1c7602ec0a883230df24c3415382651d5505460078e3b116e0b8419240bb800a00c475b8ec1001e38ec6c080bb1d76054493f84c91d72450442a87a115fe00f493b8eaa82a33adc0078e3b01763aec6c08ec302a23ae42638ebf07e23abc79e877882c71f941f04151894e3adc018800f1c7602ec75d8271234e1e0c7618f771d5a00147608d8108b6134415e86f90ef102ee0028031094e034c0678ec1001e38ec00881530dfa47dc25e8ec306463afc75c80bb007a3aac170922f0d5102ee16286fd016e3ab405d8eab04da22ec75740b782a21e5c8b9884b02c623ac05b8ea482a310240a88447109a21448a9909b02c60d5423c80b71c4d058e14196af0f8505460078e3b0a8a3a9413f94111d5102ee1628f79045a1fc48a986a9057648bc16e8eae806300c47568643000a3b0405d91a31d86193c75b933702a23aec37e939920de12fc19082f9258505460028ec10176468c76180311d5a193c75b8643266e3ae425a808900de0bfc0078e3b00c20044138815123de0c7c19384cb05b21b7c75f8eab052200f40b18ebd224207640f18ea902e23a920b1c5fd250e2bfa0a8c0051d8202ec8d18ec300623ab43278eb70c864cdca0386b6817700c47568643000a3b0405d86f30dfa3b0c75d82ff0c9e3adc0088151001e38ec030804d266e132c75c8ebf01121e3438b40bb800a190c3518ec0815f1fb43cf404d80de035c01684528063190c0028ec10062446c75d40318c86001476093c51d5e00440188ec31cb602bc75b800f1c764ffc1f88ebf0d12131c9214031a4fe1b048324005801e38ec0088963000a190c0db804d1d5a01b430b90ed1d5602bc75b86471d8600c410240af801e047471d404d800a258c00886490c9a3b0cac78eb6800b00144ea800500de01b403586811a5a545c002806d1d5a01aca2a8ea4800b003c71d82b3009a3b0c4b18011000a02ec7564079a2864532002c005009a3b0c4b18681001e38ec00891e1015e3adc70481631d7612f42608eb91d7e10249c088550f4201e4877883880f3003c71d8409270221543d089630eb601fc03c4163801e38ec4b1800d1b0209c41158eab21de08e43ad84111d6a1aac01f88550f422bfa057c4a712c6003400888dd099613142258ebb1d7e3ae40b1803721320a0405741638112003c71d89630022237475d86e104e201846c08aff00761e843cd8eb510da410c27084dd1d5217f423b842f1d7a14a44f981711d4a078c4bb8eb307ee0da41ed400592c6003c71d81631d5a185c8768eab000a08ac08e8eb68457003c71d803d12063ae425e820584623aea0b1c04d1d86258c00880bb81ae0bfc4b1800f1c76004425380051f063adc46e8ebb0dc208f41198eaf272e08b47554005801e38ec0028162809b258c0078e3b002200c475d80d704e213342648eb71d72450442a87a1017606dc481803d1d5643b40268eac836f003c71d829f05563ab4068d0ed1d5502ee008896300623aec0078e3b09923ae42668eb7228221543d084cf1d7e09c40268ead0cde01fc307807280ff003c71d800d1b02000c01f803d1d6a3aac877823908220d541b68abe809b003c71d829f2375003e0088069009a3b044b180bb1d860814321800f00fe3ac411586d901ad01fe068800f040a190c0db8eb701763b0c0268ec112c601a400884ab01ae132434f8eb910d210245cd400f809a3b0407c8eb1055e081405d8ec300fe3ab43378669009a3b0407c8eb101f63aec37381b71d6e12ac32183111d5200446c0800f1d4a15546c8886910d6451c409844511ee14e4033ce331d65003e03f8ead009a3b0407c8eb101f63aec37381b71d6e12ac06c82050c86019c1888ea900d200340ea82351b2221a44358865228e204c22086ab088a23dc00784091d6a3acc44e8eb900a61a5cb114235840a02ec761807f1d5a19a407d8ebb01f23ac406c80cb0c8606dc75b804d1d820c4475480111b0217ec3008ebf046a0bbc1798eaf1d665abca2283691b9a17da11ac1d50956019c11a884b113a003c22042358dce46e203fc1b71d6e013476080fb1d7612ac07c8eb101b2032c102864312c60c4475487ff05e2090c03f4205836e3adc0268ec112c60c4475482051d5a193411a80cb01b203e407d87ff1d623aec03f82f10956090e2aa92d92d4908d60db8eb7009a3b041028ead0c9a02ec761896306223aa40348011046a090c758803108623aec06b8eb90956133c2048ebf088241e482142439d5a06dc05d8ec3009a3b044b1806900220a6406b84c3032e3aea11ac1b71d6e013476082051d5a193405d8ec312c601a400886df04563ac437387b2845706dc75b80bb1d860134760896306223aa40348011006210c41938ebb01ae3ae41f282710956133c2048ebf0882076430096cd10a108161888ea905124f1414290ed1c6e3abc00f8eab20f6021c0db8eb700ce013476080d901f203ec7588ebb05de)) (q (ReplayFast.packedGroup 6 0x3adc00280311d5a0bc40078e3b052e3e4c0308011010e08cc6bc93b72296190c401879b007e3ad420692931d8643d415f83e5078e489c759403f807e2bfa01bc03b1d6e01bc00884bf006e0dfc0a9403780763adc0078e3b000a00c475682971f2602ec321906f1d6a00fc01b91bd10b500de01d8eb7097e02ec321845308065b6401b8eb900ee01fc76080231b02117c23b84f709321bdc0828ebf03b2185475441058aba184c96d40c383aa3aa205dc0371d723b0c01d8eb7097e0044037807723de3abc0188ead0466008c00282f1001e38ec14b800d229a1fc43fc915310b220fc15f86d30dbe13dc23b84610b2a06440614077806e3ae40448077000a00c475682f11f2600dc75c8089001e38ec030802300763adc14b864320de473475a4077804600140188ead05e2003c71d82971f2601da03fc03b1d6e12fc0088d5e806f00ec75b84bf00de003c71d800500623ab414b801123de3abc99b8643006e453475a9115007e1e5c472402380fe008c75d407f81763afc00280311d5a0bc47c9800f1c760a5c08282b91d6600ec75b806f095e12a47618eb90122499a011c01100763adc03780231d8612d403f402381763afc00280311d5a0bc47c9800f1c760a5c08282b91d6600ec75b806f0046499a05dc03b1d6e01bc00880ba820b00ec75b806f001a00446ad81670aba3afc05dc4ad09663aec03fd1351d7100ee0068011007602fc03f80bb0a72356c0b3403b80623ab401d8ebb01a20014178800f1c760a5c7c98f8281a3193c06840bb80fe01ac08284b101763ae2082c03b1d7600140188ead05e2003c71d82971f26081c12e80d18c9a054c76140bb80763aec008913480ff00140188ead001e12e201dc43b000a00c475682f1001e38ec14b8f93002235a40cb84ab1d863e0c321864d1d8200ec757808f01ae01ac75280bb120e01ea01dc0311d5a003c71d8005052e0bc42558f931f06193476086431ad23b0c21d8197046600ec759807f01763a94946808d01223a9c75c8409091a200442d82bf0322118a05dc00d002236040ed81e303aa3a9c75f8ea9249a1bbc3bc81bf0b42067a03fc0311d5a021c255800f1c76001417882971f2601ee03091ae807700c47568233001e38ec00280311d5a0bc414b8f931bba00c41ad8eac806f40c40a8403180da00140078e3b002200c475d91351d7200ec75b82ad006d00ee0188ebb00da004425f80d7005a258c7608665252d00de0188ebb00da004401b8ebf098224cc06b4037896202240188ebb00da00147c9800f1c7600dc76081531d860bd401d87872ce2190c01e80d08077003c71d81e51d66041403d4037881200147c9800f1c7600444b180d709863b0c01b9380806301b40028303002200c4760896301ae19540078e3b1d82001437382b109a60c0c01d8eb70ce21c14588403b8c86003c71d80051f26080476184c91d72450401bc8550f425b52018c005001e38ec0188eb70076190c32f8ec305ea1b9403f82ad1f26003c71d8aff006e001c01e88c71d56214c11c881304ce0b14189407f8dca12ac0078e3b1f261e5c3d0884b10da175201dc0311d6e0014181800f1c7600448768eab007a0a8c57f879f102636cc142869b1cb500c60028f93001e38ec03086651ea611647558ebf007a0a8c25680311d86091c17a828708f24cdc75c8089224100c63328011099a0132002c00f1c763ac40028ec100fe00c47568665023900c60078e3b05360814755803b1d5e3ac4018914d222a1e5c05d8ebb001e23c471d403b81763aec758807f00de003c71d801123de3bcca1384c50dbe3ad475c803f0075081605d8ebb1d6201fc0378031001e38ec00882050f2e44541178f791d5e3b0c26691ee840b003c71d8271236502ee75880051d821bf403f84bf1b02081203fc0051d82360403f80bb0dfa0816191816389ee0be48414151890e13da05dc07f1d6e00c40088ebb01763ae40a88eaf011e4784756800f1c76450442a87a111e1054615b80bb1d723adc75d807f000a3b0400881511d5a4ffc1b986ba82a300c40078e3b2282214c87d829b229902ee75d807f002202448f08ead1d6e00c41188ec31bc612ac0078e3b04e20bdc37d40b99bae02de3f98edc80ff3adc01880051d82003c71d8d81094e02ec3bb815100fe468c8da83271d863aec36f80b71d5a4ffc832866301723ae42638ebf07e23abc2d197030e2d02e60078e3b04e200448a0914710d213846d784dd0bf63ad423b842f0a56171c75e82290f7a3aa205bc2c5094e003c71d82ff040a0a4475582d91d5e08cc32d407f806200140078e3b07ca01fc756822b1d5202e475d82311d86133c05b8ebf02c62142118c00f1c760bfc14d82048173003c71d822b1d52038c25380d3019e0184006801102a647dc25e89bf1d863afc75c81d90112452c8a387f3276623ac6d680b91d4908ae06980cf001e38ec00883f71d660a6c17e96e70ff2215405b8ec3040a3aec8fb87b8840b003c71d827128d902de0078e3b02a613242038eba80ff054418c8777000a00c425380d3019e3b0400890650cbe3b0c03f80b71d7647dc75f82051d520fdc38b4205801e38ec0718e9d1d6a124c27985bf085d02de0a880051d82003c71d82bd1d7e0fc446a8eae80ff0014760865f1d86198c0a88319058a00c4253800f1c7601fc75d8271057a) (q (ReplayFast.packedGroup 6 0x36040438089010a3abc75c8ea704820b0c87386c10b4a1de2009c1b700020054752800501b2003c71d80611afe004c758802307ca00ec3cb879d0f3e00dc3f288131d520c3c0ea8437113a0ef4042897c806f1efc00a8ea5000a003410e9241046d008e000801107bd004e00a8ea5000a03640078e3b01fa3aa40ea87f680170054752800501fa3aa40ea80d9001e01ec71d4001802a3a9400280d9001e38ec0308eb303c20004758800b1d5a0d9494a80671d55002e0008eb100263acc0078e3b21de3aac01e8005002a3a940808ebb03c2036403096af1d5e375c3cd89e28003004c0078e3b00020a8c14b80771d5608e47564001800a03640078e3b002a3a9475981e1000219f475640018026003c71d8001007a00da000c0151d4a3acc0f0800f1c76018400280d92242004c75980151d4a021c000800b1d5e008c755823b00ee3cbc0394077801e38ec14b82831d5901ce00280d9001e01cc71d40239d66003c71d800b002a3a940f0800501b20d7403b40139d66008c0098eac80ef43f488196ca8027004c005800106aa005475281e1000a03640078e3b277e46aa009c355002a3a940f0800501b2003c71d8061113a452c3ef91310026005475281e1000a003c71d800d00223aec9c681011d523ac488c83ed1d4e102c21b407584721042009c00f1c76005475283550025019e033889d22521e5c00191aa80cf001400a8ea501b2003c71d808700163abc87e942721363ad43ce91a8804700541378376802b008c0af8015004600140078e3b00ce3ab42a7875900ed019e002801501fa008c007807500ce212c002801501fa3aa40808ebb004614e406c800f1c76003425593b125a23b0c75c86af1d5e0bdc8f381d90b5501de033884b000a00540118539001e38ec6c0854f0c863c2c2ac8eb71c62111203ac1870aa63ada033c023000a003c71d801500ce3ab42a787590f2e036406380c5001a360427c91a91d563ad4877823906da1042033c7970077003c71d829b0063001406c800f04f9005601180151d6e157475f85531d7a003c71d8eb100623ab400280d9091a1f8c434803b1d7612b42fe84db09c20b246c893910dca4234760403b8046005475b855d1d7e154c75e8eb1000a03fc75481d90bfe150200aceb100623ab4178800f1c760a5c011853900761e5c425911500ce034413c80150885019e011853900761e5c42592d11d723ac40188ead05e2003c71d800501b20a5ca368ec3222a45cc063800d00223aec08184ab24c210fc75a801504ee150cb3c823b04463abc1ad92291d6500ee0078e3b1d6200c47568297246a0012018c0231b02057c0188eb70ab2158478540318046057c758800501b2003c71d80310f2e5b2c01bd0ef1d5500c6425802302be14e40188ebf006e190c1444037896e212c2224031804614e4002800f001a36042ab855f255e43849c682870956388a011c00501b2031c062800f1c7600340088d8102ce356c0118eb700623ac401b8ead06de0dd41b68eb300763aac11c84111d6a3a7432190ec8077003c0b08e3a806f00c475880231d6e00340088167000a0364065800f1c760a5c01b80d1020608948dd87970bee01d201bc0311d620bc40078e3b052e008c75b800d0022059c6ad800501b23e0a018c0231d6e003400881671ab60d5400280d9001e38ec0188eb306de3ab414d91bb0f2e445401d945c8063008c75b800d0022059c6ad835500623ab401b803b8c86193c3268ec31d821bcc3514037800a03640078e3b05fa4a5475580fd1d52075c0308e9d1d6a509c05c8eae8063001407e8ea903ae008c75b800f1c76040475d800d0022059c6ad80d900c2153c32183eb1d3a37ec75a8eb91bfa104c3cd8ec30af225da011c00d0022059c6ad80050196003c71d802302e2492c01881031bf23792018c00d0022059c00280d90196031c0078e3b1b0204046fa8eb120ce5b646f682f30c5a1d6c0338eac804700140078023271a061a011c005001e008c01b8eb0804700c4761800f1c763af4269800d0022059c6ad800501b2032c1818103044a0ab48dd87a110da008c01d403f8aea15dc653403b9b220b247608eb50cba5ab444140319d7a00ec0188eb08077003c002803781fa061a018c00f1c76134c008800501960c0c08182250ad2008e2fe85f71d7d00160078e3b000a00ec75b80371d7601dc01184cb099a3afc76181d903c63aa475281711d7a17f42b4402380763adc0078e3b00623ab40118ea5002201bc8f78eaf007e1e5c88a92988047008c01d8eb700de00140188ead001e38ec14b800d0022059c1aa803f0f2e445487c8192807f008c01b8ebb00763adc0078e3b000a00c47568297007e361a011c03b1d6e01bc0078e3b000a00c475682971f2600448f78eaf0046190c03c402380ee00dc75d803b1d6e003c71d800500623ab40118ea503c63afc2f9814e804700dc75d802300763adc0188ead000a3e4c0078e3b0aa6157475e8ebf0bfa4cdc2468eb910d2136c164939080ef01dc757808f00763adc037801101ae003c71d8061000a3e4c0188ead05e200ec75b84c51d720a5c2658ebf275a202c01b8ebb099a3b0c372831507ca004403f83df1d6501fe00280311d5a0bc47c9800f1c76018401d8eb7098a3ae42658ebf275a202c01b8ebb099a3b0c3728f8880ef00dc75d80230076) (ReplayFast.packedGroup 6 0x87e10f88d88aab135c37645538a0e01e42c1847d027e1034297454f81ee44e22a5c5d1045d150e2648474840f2234445883711fe081a0e1c5e903851506874969c8a7f0adcb84452d856e40c2295c69319350f160c7850122f25afa117c18f045d03a6074830f0a5a082a06dc0db078911ee23d852a8a77141c9a0452b8952449a10fc8710af5081e386844480ff10bc295807f0ef6180410f8fad1f66081c7cf407f9f5201fc651452b8a561dec869452ba01e0a847e843c187825afa294d4e717ad13e60d7848489ef2d2c65e838d1815138e57a838f15850f6e1ed947289bf143c26f85ac89c3342c0958a8a891f123c74b44df8a1e4cfc962856487870f0c1a444dd949a136e1d683bb14d513463478c6f07622a0a266c3bb07622eb225cc1170c9512d653384b5148d08a611485b2896b299c1d88bb089670eb43c744b18b064244aa987270e461ca439c84b0825f3cac7c6812f1df112c635986c12da21aea09fc135027e00d215ec0ff057909fe341827e88d311a457344a78d7a5a0a188c5bf0621127e255926089331b1c89e449385b64dc2061c7590185123607c8804890f1b0c94e448386325a8223ec5832ded11e6147965e88c31b14b0d445f8b724bfa22ec6bd2dd111660418ed088af141cb7841a583de069207ac0f525bd114e35e95fa888f043caf74445875658aa221c5bd2bd910fe19b953a886f1b0ca4d4417881a105c29a443199c2174c6764429a43a1aca097cf0f0f9e04ba20ec4c5266e42442a589f30cc255ba209c05b219510462e0862088171c84a2844098c4a1a14a814407884615dcb7d4305860a1b3437543f18606134c37643e98ba643721f0c6c5253d0f6e9a7964887af0f44a5c43cb831e4f7a1d1c5d307a2457a1bfc68521ad0dd610c92f886e71b2c13e437189fa523c03d43258502092a18dc6cb295652b2189c73326090c462c5853085ff086c0e442ef8b864d8498542cd8b1a4bea165c18f2af90b26280857b0b360484acc42c787d2231215fc5c32e810af626193a085770cbc9f5427984f24d0215cc753217d0ac62df964a85571704a8842a5a66613dc30c42a384ae4d6214fc63b132209da08dc11b2ce9079e25f80fb00d25a9c4de81e7100a006c3ac93a325ae01ec2b3429981a25a620aac5eb08e2035c2f68154852f0ef404a89ae85271cc43998cd885231c049ca86d5278909fe31294ad2cfe4f6a13ec9ab0dd109ee2e2852e84f31864838861a84ef0cb41d6834884e34ff41be426fab960d32136c1b10c0d09762fe94ac848f430c948813d2401090e31187091b1e1ad2120c0230e4a5a7a11ec0110ced08ee1e39180846f484c92141619e3e3e847738f491fb23f6c23d814a82a705840a94235999e3372119c4ab1e4d08c6312874d0e2908be86c822b91f220c44438713074501be03795f0845306740d181f30b59087e77182a11ddd087620c8450840f11fc31b8cca840b11fc23e901a84032f1c2118bc883af2c34a178b0481e303c40594055839601540e441bf9dfe40f481992891d3d044e08994ce836f089c97c419f866258c4ad84197adfa482a0cac607112a16620c9c5d12772166a0c8cb0f0d062c320b0c29d15f1054e57c829b051e39d20a8c5e502a9053e35f9264825b00cc161411d805e0074133411989ae1ba2082c6c320ad040e36283190e0d0346b549290818718b422686748183016c0288182817f0cc4ad440bb8e5e241205cc6c705d902662df862081132e645ca84d71715021e04884c72739003e0078ef11dce0b1c776407f8dc21b94813407b8e421ca41bd40798b064c4a03bc3bd090501d61de931480e71b249c5403b8e461c840a296ed06a2107cb274037875e2ec2018c1f90bed008e2369284802b1b1c4c540139a321df2008c7270e3e0de2003c4ad01c211ec2cb81950fa61f4442f87a908ba001c04c400f801e40241668fce801f0b3c1658fca801b07c4b02400b8dba132435c400588ce000e35f92ca80030054752800f1b1600040608005001e38ec07e8eb105e20bcc7568eb3001a002c15180031d550036000800501fa3ac41798eb305de3abc17a8ec305e23ab406080bd002a3a940068eb700621e5c712853909c6151475e85631d7d003600082f31d660bbc75782f51d860bc475680c1017a001406c80cb018a003c71d800d1b0219c4829836906e2562c29c8dd31c4a1e5a000c0151d4a001406c800f1c76000405f801300224e32009c0151d4a003c7f840119c3e004475b84ad095e3afc761867108b1004600a8ea5000a003c255938d1fe1000e0028239050a1d6c06380c5001e38ec0068d8106d210441568eb5025a3ac2000c005018e03140078e3b001a360400080131d5a000c005836906e20ab41538eb11d5608e403a812d1d69002e00a8ea5000a03640078e3b05060a248778eab05460aac7588ec1020203f43328ebb1d523adc6ba8f268007005475280030186000c0188797109645cc00080131d5a00440058eb100460da41b880371d6e00ec75593831d5e019e1208118807700149c680c7018a00346c0823900ea3ad418d86aa806f001400a8ea503c63afc0ed8ea71b02116410f89f28047001400180151d4a076c7538001001a4e9c10e93748007004c7568011002a3a9400280d9001e38ec0309121000600f48948eab06aa43ba008c00d0022)))) (q (q (ReplayFast.packedGroup 6 0x1c8c86f90c3022e31d20cccc6709ae31ca0b0c4f321d20c6497c94810d8a0ba415e82912e061a9208bcae10716305207dc6d92741018e19993428083171c29b40098082058408b80fb18be01040b0811701f6113c33985a50cb600240b7817b03ce0664015801b0116018a0ccc04102c20024227817b022e066407d8069050e4e84b1f419982f6045c0b781e701f619c42d286131aca57ca004c04102c2045c07d844f20f6006c004815d23c100260208161022e03ec22786710b4a06042c384f50d8600242468700801301040b0844f022e03ec0c0858709ea1b0c83d801b0b4a19c403480d70e02113c0c0858709ea1b0c03f831f00121de4244845c822f113c33885a500d21c1407c848d20f6057c00d804f022e15349cf8180822f19c42d28705091a03e483d804f022e19ac0cc817b035207541fe831e83ab1b1437f41af95820e4c5dd41a986d2125a0ccc15f2c7e443c0c041618082424422e414b84a2550a022c045130d04d6a048fdc82371ddc8be9406822f1dcc37f411580ce14a43478089870a30ca033cbd1070a30ba031c06902de05ec031808f12c60b94007895080c700d406b851303da159a022ca05035e06a476640418cd619c432d81170b4a03bc143835500ce03e4a1b832320f60f949488fe5058a006c00e804f03c601040b9817b0112035425f84c50996113c0b0813503b20ff40e3819d08f6018c35987771e7a18742d88111068e000478d8f111e46494c022411197da162c5fc408982f601a4b2a807f87b20ff2020c2c500d20104228965502be084c0c040418b4a19cc3388117097e1314265844f008206041b783fc80833f940b783f7044e08641bd807b023614cc96e847b28fe018c0204067850e03bc32d81170b4a01a4033836f06d201fc07b817502f607ac83d8351210e006c00e80d7097e1314265844f011204444f986190b6e16fc28c41118eea1862044c1e30ce2020c4f981e301123c947ac8fcf2046408481383470bfa14f45f74089893a078c044933b0a6e171c826877708f60bb4830800f02222aac1508fdb0c9a3f8a088d03d20823f7c77f86e5054216a2044d47f1fbe40cc15081d681071ce4a3f8e3480ff019c1438369050219ac339865b0b4a020c1a8807e8107013c0bc811120f6421c39c8775080203ec0f186211c6a376c70583f32bc101fe143806706de03bc08b85a50cb6060403f80fb20ce12fc19d407f86de0604338836906aa19ac03f81150112020c7058fab1e4a3d6480b841d040a052a08acdef083a0582041c2a1022a020c6e28f651eda3d8420e847f0dca127458d411585423c6c7de864f068e2b3a041c063059e0a8404183f303aa4b4c7988f39095e43d2044cef100023b847738ec907e60754150912480ff3f940f1407d8552075a033c067212219c4335807d20c21aea03ec0ef0cb60452033c5610cb6169433886730cd60a1c1fd828101de01a4227815f08aa4c6498d807b0e3a04440c0856f0b06161c2a6906d00fa41ec00d80d700ce07ec0f182e5001e2aac0f1800f05ca1ad49c786bf033228bc03f9617011101fea7081e3207e01fc57d407d80d2031403e8c228223013c50681108ac30a1c03480f702f641ec00d8561089e4e74b1f45618ce219ac84886bb20c21b049654041808240f2143c287091a0a0c00f907b01ee1002143c5a5050e114422a8559ae022aea22ac589210d0a1e0658804848b0eb45b541e383c6571ca188d0083c73424a1886911625055e0f18b88826b3dac7dd8f0125a63cda08bc40d00a601a41228287022e0a0483d80c502ae00d208bc053081a09141439721026a114406a8167022e5b0c4f94135891a091414380530b4a196c034844f02690a1e029972108aa15842ac815f21c20a1a122c6610cc60a2c99b9223050e091435d46638cc2123402985a50cb601a46d38135881a10d4339972108a2141c2c1908728c2050409a90e1006a023c045896305ca003c4a5895d070a2532330c05320f61034a1c805300d20314afa90eb06f5196e11c828321da198432d86630ccf481c2a784008cc7014483d95fd0c8d1986028896c8cb7014411c828302d652d232bc18f2b45195606683de8c9f1b8c3728fb68c9b14f42fe8bef1a720e44596430d860e0c345cc43018e621ccc69540419dfe41048178f352076038418080408c93412c29a448588461212323c75b0c2d191609f85328c2f0cc41bd46158e56145e28b851500691846308861514a60e2c53b4615870e0e4c52f4611942e28b41c48a1a8c1f106cb18447b9ec23d947648f3f1e063dac7c08f628083010423d4603977a32922f9c5730aee2cb2185cb5115720c2c58045ed854e50422f5c75721bd17961d883ad149d17566a585d31a7516ae74c8ea285831b0431982c10d6916a655b8b1b012a28aa2d2cd990cca19122d1d0892bad1686047908a8b3707c495c45998dfa040493f84c302c50f162ed83c48b2f0fec20082232741162e2ed8bee8afb0d7c48541e38aee2e020ecc1d903c63d022bcc35f1ebd0446034804f022115a628785668acb1c8438f85af094b1ddc35a40459e623cb479c80450949158e02892ac8abf07d40f483fd2341071e0e381cf0b7a5892293c4230a4e249a2aec5a728422034298455b8e461c9c33b449b89424fec24d400388da000a125c2c10c66092a2abc7312c99) (ReplayFast.packedGroup 6 0x1e3600c96228f130064afc44ed803213b23c3c0192be91e0e00c950e8efb00644f5477b803247ba3bac01926691dce00c90ae8e2f006497647158032499a389c01924d11c3600c90b08e17006483a40d78032035a01ac01900691c1600c904a8df70e1c589448599a215e42e182930df64f2c090856f2592188404984d309091bee149857926551bdea6e8d028ddf3c6453783bd16e51ba622d85b48dcf0eac1d88a6e8813108c20446e38e764ce2370c74309fe0cbc23795c28daf1a3cad2469f8d1e23b4451969121ae0934384870b124e4c1434f8c248da7324465095e10c3a1aac64c46cd855a39ea358c6c7245d1ab639d833104391aae21184070e121c2c43786388c9b193462e46a1aa3e521a34fc12126211a6e39b81048d334d6458746978b22573234ac4eb0b82464223ac47518291a2622d845c839b02ac51981cd08b6554233ec62b2c8919ee28088e72796221420f859f08b6121a2b0c561193519ce2e496868cdf0ebc1d68b548cd70eb4a75466398de1a3c6394661900e229445c863b056e188c35a464f8d8e02ac175464d8712305231acc330d1e30d230ecc9f0d1e328230cd3af14dd184e12684828b530e145e445a599260e24613458b805e56322bec3af07562dca2bcccdf2b82340a2b3c0190a2e59f401a4561871e2f422a6c46d0871146600c92128a2716dc30d44c9ae62337a258c583264d0fbe2a283ee88f7249ca6094fa88eb0e145d344278b7648421f9c42b04f50dee14095c485930b246508c1d070a04e45dd42c9859204e4a3c42c9867a0e3c5d240d382024782063c62b0d821aec83094ec80db1a0c49d4019803243044e380190a263d9c00c406b8afa3d0c7a24069880a109a00cc019125d009e35f85c1261900664ed838b13020dec036822707160e44258806900d605f4063840101a6009cb34929100324e5c3bb85b70b82082623a86b8818f0dec4af93e10412170c3bc84010d82031a036c47b059214e450385930e8614e44e6806d00d2244c1c5956d02420fcc9ab887511c21d94159829d1d010fce4c4918b1f820efc28c42c988f60dec036806b00d213242c983f307160614164898d055a0a6c8c583f71fd113261c58981072201b405f896688f71534264847b12260e2c0a090c3131911ee2c1847b27e11536264853912260e2c0a090c3130114662e9934d11ea1a344f74025828a4bf4394853080330dec00c80250a324c3229ec2a705363f1a28dce83051e39ca28cc40105c2099a164c06900da3a040358e4f06f6529414a835f1d1626341fb918a84c70ec416540c7818e01b40348019004a0c8c13186f902a508362e882c8841301b4035910a816b083405a82088a27164425844c98b1a12c61bd806b00d2089c0c244978d0e2672247c5b92641123635086d6817302ac05c447b8282123a237c635279511560a296152dd910a61db841d8e6653f21f9c9c70ae6270a1bdd5d913490da6101935286a30a54734433b8d520c7e15c86a2859f1b14986429186ba0d6c7a841d58af23fca0d4c5b72671065631286830c7104be39894ae81f754cc5b083bd149102063a883a280df1b7435a406381024d0c394814106a6018c097853480c703ec040806f0b0615bc0a093430e5250f40d4872321be0cd439390c300c60d4c39c85c70b72068c13385630042015c2588161280217bcade819503aa0a1cae481d8850f2c4c68386871a05075686b8d191f363c0475190071e6e06b414d8a2c832b0ebc1d88a3114720e2c509412f80be4ab207dc14106a601bc07d90c32686160c25c8287223903ee340806f0b0615bc0a093430e5250f40d4872321be0cd4861806306a60fec14181d508b659e429a96ed0b7245540d183fd03fa05c4ade80fb07a230b409785d1032a13ec2818c4c825f56f46298c450ba613ea07dc5b90bde15bc07d8c2d025e17441488f8c825f4b742dc851b086204ba148c5d1031e23d452f40fb8b72245c07d84310bb617440c78a9483ab018c0a090c326861c8c86f83fb0506020439381d50d521a94379867e83ab01bc0a093430e521c8c39387390962105c3bb81e681f73df41af8f3a81030204037858326860cd4031814106a6098401a80fb082e10540ea87770e4e430c1a984b9050e1004111821308510a1e903910f02f907560a09343066a0204031835304c200d407d841503a903ee9a1814106a61c9c07d8287272e0b8435a4287a68602040a0835301f60cd403182610802088c1fd80350e4e1b0435986b508de27aa07dc0fb062e0946111840081f7050486183530e724d0c39487230e4e437c037808101f609842c1913904a212e49ae817c84a31ce40b094010e46520492384c903ab49ac1fd41618e4e1c8c3948f0b0cf503ee35486a525f2520411180fb2e05020603793430e46437c39387290282430c39c802d079e12c4785890f121a1aa433d406f8282430c1a9956d00de03140409139030501be0a0835326861ca429985310b8a4beca1e81a90e46437c86180630e7201bc0b081d4840b332c26b8d0083f70ebc1d88a3483cf5b4435c41d583c6107c12681d503b32c341c58c2e83ab425c1d88a1d071629520b0c05f04ce03d697c935d290101be1a9805f00de1c9c391872900be0934133841f1626340c54480f503aa1a0408181e281eb03d40b041d58762425a0d4c1412686)) (q (ReplayFast.packedGroup 6 0xe24af042cb8b7a0b2609c82fe85831cfc41b890122661dfc1c486c9058107ee2119097049a0b241a9419b8ade582c15d8c288333050cb0b41578286058c63486630596559460a41438286055c63a83b11511055e0a181fb02860f04306816302ae0ec41d78a7b150606642b787bd0aee2a042db85e128d106663a586a114f216ec17c41578c1a31bc6348c7314c215ec36b83bd18ce12645b4414382c6050c63a83af171216f4981414383c6058c2de819907560ebc0a1856f03360afc10c813906a6073c0e49535074a055c5bd43a58272027c89c419b8ade58bc15d95e082870ebc2de863f11b220c40cd83a5138a309c66e8b7b065e0f441eb905111ea050c66d43a58e7e1a841d785bd05f31cec98684270d822de2160cc91000632720cdc63f11b220c42de89d31a0230bc5c1832f07a20f5c82888f519fe050e36485cd2e120b040cd82b70ace0ea40528143298d066639d8c6f18d20664165c56f0ae6588463582bb843604e42f092b12592122c30f4199982a1d14350842718cd058e15d8163186a31d454483d1076215f20b1c2bb03320a4c0b182cb0cc62054694873f065e0e943478cf30a020be423742cb82c60aec0cc82932c2e0f1416582f919aa26b453d42f987a21cfc2b78577094a33cc54394bb045e089c17c89ca894b0f44197856f11ce457c82791650b9a44cc3bf96bf2dde1b2415b84d119da33c4113862b094a186a268d15f0b9a239c827856f0a02063c8318a7f0486089c95143a5874a20ba165c1990576058cb0b83c50ade0a4c613960b185629543698501044e0b2c17cc4010b9a0f8ca1d861b0c3e035417c43c58ade0a4cb108c73182a1e3c11389cb11f210041df90c706060f8c2e6932f09a627620b1c2bb02c607ee33184d107622a1a0b1c2bb03321cec1e2856f0af607ec1d88a7b0f7a522c0b18a808af715bc39d8c692c4229842b983bd18d62da40b1c227139610041f1831701aa17a40b189d8878b0aec1e08745022e0f440fd83b111ea29ec5418a7f0d42202c53c43c1982a0ec452a42bb83c6066414982bb0782337c6818c3518ea33d43a5832f07a21404473915f0f16413c8b285d10c461dfc1d08cfd0d920adc11086b50d7e12121e0c2bb03320f14b0b42bb83320f141e08c3518ea33d41e883af17120aec2bd88f8878b15bc10c81392bca4fcc0c342bf844221dc15f42ef8ade582c4c28221057f0bbc15f43c1878a1d141c5876511b2235c82783c10b3e0ebc5558b052a3e086409c937316050f16617863f078a236215dd647057633f22bdccdf0a02340c4388887264615ec20f857902420732369c9cb2c15167e634951f0b3e319a0e6c5c90399167e35f93ae878b221c4388c27182a30ac3e79323075e14042bd85c9083e2d9c09081cc878331bc6178cef07a20ebcb238b8319ee0aee36085c3261906663ea81990c1a15f43ff82ba874b53a467742bb83321f54306857d05260f1437b8761074a0e2462e8c97057629ba1d2c60d0faa309c6198c1d182a30ac52a86d30a02063c47c88e722661dfc442916507821b242cf83a50c563b12369cc150aae29521e2c7d5033218341e2857d852630d463a8cf505762a221e2c60d2c2d06660cc856f059205fcaf0960b07121bea0ccc7d507ba078c35483c50e760a4c817858703321bdc2be869f986a1bec650457d8e7620144088e0d184e1a7c61941998afa1f344008e0d085e13cc369902b205a0eac0cc8cc8902b18d461747ff8dee1ffc31a480590222014615481187121d14649941b1931201660e8c2d2b022d9a400cc690756324a3e7cc2718661b5c61243c58faa1aa40f188010c1a1f3c3de83c52c5e0e4c4028ad6878b0f1461a47cf8d52078c3e788018faa0f74400902f28fe04e40bf4801827220021e2ccdf18ea33d41e28cea901b30aca728c288f7b1ef453d4805871258ba3e7c60d0faa0a4c40288e70f1e413c46c87cf19ea3284ad08cea901717047654805986a30ac61485db11e9200e36d80d68fab3ec43ea8c1c82ff170c10d92c9039203bc0d2817e9003164c2e1821b259207243fac0ef0fe91ffe1c4861c8fab3ec41e88c5c898b1b6c7a384c5259519be3ea866f174d1fe61c68bd08fef0c7485e47f5834a05f207fc0ff0f051fb620f8121262d0f0663883c118611a363468cfe8fd70adc01147e9870a2f523f3d04521ad1f8e1c58b0c8fbf050498846e78282430a306c60d0dce3172286c5c7264e14c428695ea8fa31f4456047c98b8e4c9c29885370a1a142c3e447d5875a0ee45b442e5864e0b923e9c5cf0c110fc61f892508fa3095c55547cfad921d923e6cc6f0756326a3e5d569179d1f2621980592bd51f1e05595ea8f8b573c5eb47c399f215d4673457d8afa31741da8b688cc7198c63a45a78b8e0b3409d858d0436186c2d381c88f7f1a4c3428b0e8f7b2a242b98a7c8c930eeca8640f381e602ca00cc0190c91168600c85a08c2b006430a45178032145a322c0190c89165e00c859680c7006403145538032154a209c019082504fe00c813e82ab00640aa42bd80320af214cc01905310bbe00c82ee846f006411b40878032021a089c01902251ee600c941c8f6f0064ad947b580325a5a0cfc019033d1ece00c925e8f63006489a47af80324e823d6c01918451eae00c96548f530064b2847a380325a623d0c0192991) (q (ReplayFast.packedGroup 6 0x582c0c98b9f02561cbcb0b88ed266242cc31b8276832730b452a8c15032630ac61686e30b763094355869315ad064e280818f032e463c0c94145801a29541e08c15185e000c01d81450562173439f872f2a2a272a0a2c72f184e07e42b781b7044e2d9c200814515ae0c0c6128253052d07e60fd81f9185608be2db86e283f71cbc5cf832d0256089c97c8b6704ae20620fcc72f0a02063ca92867b1849076639784232a4a234499888a502424c9428e41b387621cbc4d641998a0e16fc0cc419b8afe14ea0ccc98f0afe09e20cbc3b10a9506361de965682ff12540d941638bc215a20abc6c3227905162758410801b00ec0068145070a0e2c0318ac0828b003401d811580c6066a006c00300760154006856f2c16055cb94400d800600ec0a283850716086456092f907fa04e49a4835307c604540064145800600ec39f8c2f182a086456b92f9268a2d9c0a288d880ab170c110930b25f20f8c0fc81f128ca0aac0e580552659055e10c813906a64be42b18186828b0ebcb2b41158666432201dc157183a0e4c56b4025886217442ed8ce28007000c0128d03186a31d4398803b15120ec44d6806799ea019c473403b83c6000c0128c750076171c61a83d113ba045409d909304321dd467581c919fa46040c488f9106245ea033c3d1209e459486385cd00ce5afa08acabb000605140128c750076340c22a8353083e2422033c18913f100ee1d583ad1942018c5eb4025804a04540c6802500761cbc001817f08ea019c3a283d1070a28fc4d68bcd0a1216e406f961722be15bc3e585cd0a624cec0cb840f09bd037e2dc85090b1a0ac42ae854d0b65019e23a80670e5e30cc52a8b9f01be0efc0b18c2d2c2e155c473856f208a23e42838199185616e4993854d032d0666442818f0ba2564c1d3859d295a1b2415b845b1eae30c20b1cc330b7e089c2c6862107f2134c181932e81bf2e7c1c8832d18661cfc52a897f07ca1cbcb0b856f02c604840cc8c2d0aae457c3b888c111f2175c2ec85ff0bfa1f7440f86ed0efe06e41a482f501bd06664c28774831b009408a8003004a00ec0bf847503320f441c2896921261dd45e58bcf0f9606320ccc73f03320efc98590930fcd06664c290930eea30a46169045031b174c47a417f957600960018063004a055e1c4838b15e5009601281570076000c61780630c6a1f54b0b856f0282058e52a872f264e30ac11785d1101a263c6164025800607640b180250712018c30e402582c6000c0a285c700760094ab24163800600ec0ec86352c2e05142e3856f2d124c4c0bf904482af000c031864c807700ec0ab866b26ca2e9a0abc03b0c1a018c001403b8006171c01d866f02871ce4974405f8ba251aa01dc0030b8e055c0a287e3022e0eac1d7803b004b15bc01280410f92143402f80ab255900ee01d8063193d00ee1e881450d1e0f5c31f905111ea236446b86c91142413c01d816302862dfc0c68cf082c7591c2ed8163170233e40c6d7090c565abc8b841638b8e4bac9818b7c82871424b76841f0285055e0018c1507560eb460e8063173d050e992864080070a4c0a180031a06342461a8c7517ae0cbc1d68157151213243b8970b103e20dc36486cb06925bbc683853f0f89055e5eb83ad186a0f4414981570ade058c67a8771106e45ec0c485bd0e96340c66f829322be17342d785b1267e13f4a3f846d043612120b1c3ad07a21d2c8af85cd0ba233f42e1971082af340c66f829302ae33d42de8771106e06320abc3d1065e1d2c66f82930a025484831878f11ce15e447c91652dde1afc0a6c2b70485000e0a181990286019c0cd81fb0286066c3f482930286000c0ab8163033609040a696168483050c001815702c60a4c0cd873f2c2e15dc2528aba83372e7c1c88ad6833316a461341638286066c0b1819903f70e1429441998286000c0cd9617070a066455d419b82c6050c00186352c2e0bbc55d41638286019a001c14329be19bc0ab866b075a2f245e88bd5173e1cfc29483d103321a841eb905102c62f1c5e986c900062f320ccc56f057e51ea0b1c5010e7e1a8447a8793178e174409080ab23062f3a0abc47502870a4c0b1814302ae337c6818d09186a31d43b8883722f65bbc0c482b703322a24b8586c90d96341c31582410d765c24ae08cd108b601dc5c4419999be1d2c1e88771106e45ec0c485bd031a0664acd933e83330b24a3f418d87a21d2c8bd96ef03120adc8af88d30b9a21d499f85af19d61c94a7d802319a1055e0f181570286058c14996170ade1cfc0cd818d184e1e5453d96ef056e45ec0c483d119ba457cb8588d10b9a1b24365886119b618ac35d82412e1211c435a845b19862dec3bb8481054a335a0c6c16302ae050cb0b819b0ade0a4c2b981fb029a52ec0cc8ce8829b1e541e8832f0ae615dc39f859522f65bbc0c482bb1eea5c2c0c5818d22be208425d86cb0716177c44891310fe605348a6836685771ef4b168a8083f715bcb058c29033316dc0cc419b8ade31a4b1085730b6e31ac0ccd62d0bc24ac426f92c5082a15aa0abc14302c60a4c2de8157033220541c4819b043204e40e48189105d066e30e86f68333058c2de81990ade066c10c81392e29066e2d281990ade058c2b9819b29760aec674419b82c606642b9819b0286055c3ea86f703f60b048bd81890596) (ReplayFast.packedGroup 6 0xaf656683ad15d90aee1c88c0c852717cc14941af87b206ba108c3d9042100fe01f8caf0ae632a214cd4d105d1014e029818284f3060c2a78180847b4be44b1868103f7598c08182bd2901070e27784e701ad06861da83b7146d04d61dd948c81f713fc2e98781269a4d440908da481ab0fac30340218066008413340b1803a02c203dc07b27f9034ea968d4281672ffc1c88b3e8013002403fc7bf0d1a2c3203ec2490d6d00260fd896300120aec03e84f109d2089c03f80d680fb0aec0fd800912c601f426186f52d021ea43c1407d81661a040fd875b00120aec3af896300fa0f6406a86790cea0dbc39280d3043203fc3c184c12bc5034e00481fb0d02598c15d807d07b2035433c96ab25221d6c33a872506de0efc059875f01f6578c98f80ff04460fdc3d882790b5a009406940ff83020614027906a81f7173406940d592c612fc07f407d83f6002415d896300fa0354277832e80fb07ec00486812cc61d6c17c826501660aec3af84c109ce12fc0e1842f0cea1c94af18fdd00fa40a2059c1fb00120aec4b180b301f61bd415e840081f7002405983d9057607ec4b180fb01ff03fc06b40fb83f60024340966312c60aec05983bf00c61ce43ad80cb097a130425f845f260e19e433a88ef004a0dbc392862d027e034c10c85c705fd034e07d915c81670aec00481fb12c602cc06986f507f25a043d440d3a7c652043ad89630d0208f414080d30aa6035436184ef05de084c0ad963d00f619d417f924b212243c425140d589ea45bc1ff40b3801207eca40806327c603ec13287390d021d6c15d84d30e5e258c06580d5097a1b6426084e7097e4c1c22f80b30cea23bc01281a10c5a58f409f81350ade05c48698298857707ec34082ba86cf06040c2813720f503ee07d869305930b241dc83ad154d0cbea5480d681331634113809885ff05f495a8534826b0bfc0d080250ec6099409a8efd1e6606b47ca42ff891e5b044fc42f986624a44b558378842308441fe42f58a1216e4114810f0b650bbe4b180d6859740c436a8ff72cc64182164cabd075e2a92160c0c92b0d016602c81ce85771af436a86fe854b0edc5324299829601145128693153508f63ad823c85272c7c2ba8b22835f056c1bb41658e520db42b64009801206bc0b28331054a1cec0fd875b0db21ab415d8a3d05024354149896307260a6428a8ae11616287458483c7032d0aee4b186811fc218bc15d42a582ca0cc439d875b0d020a9414082c10c5a106433a42c192c60a62152c3310e761d6c4b186810cf219dc20c862f053106be0fd86d502ca00240fd83310e761d6c34081af054a0b0410e867485830a044b182bb8c5a0a62155c5c5055614c4297842b027d0aae2e2850b0e0a04fc216853681a7258c34087770b8a09e437f88c901a50a9606584e917450896672857319b108565838573160906be33c855b0cee1c64316821d20ce032c5d14009801208540b2873b066206bc98795a9288a19a46e6421592c605940d780bf050219c498f8511053106be34080c302ca258c0d78281053106be05f816585260e3c0d740098b0e07ec00486d902ca07ec4b186810bd21c5c06b82250c421ddc38387d92d3905960b281fa8013161c0fd80090bce17a410a424188ae09020e1c75f29121a4c6b941658db2258c34082a501ae05940e1856b0ce2102a152d43b09e23e6499942938a562bca10ac9630d021c5c06b86ff044a1ddc31040098d02057c06189630b4624442b5970d001213c406b82152d3909e63bb8700848310cc29d422f876e52720abc50902ad08ae09b878683f71d7c0f141a3821e068a0fcc5030bb6098a0ecc3392c8105fe2f189fe82af1ce4a959224828f09340908276828b07f41df9350822b13fc09583c30a45037e19890c30e160d3203bc1472acd019e54283bd1709015654283bb17a5000e001800d1a0630d463a8731022a015454483b101be33f403b8067022f0ec41e896470ba2063c1154077801a01545448003186a045406f8cfd18ea0ec41978d030e62337c03b8bd70992055c00180f5022901de1e8832f028a33d41d887310e961cec08b8b890746239c8af8ceb22ca1734213850f22f6570466881890dd201da08bc3b10e621264ae0970b11ce1b248b296632dde1a0415b8613212d037e5448c751a06045c0bf80df19e905fe1d883d1031e45ec41a87db02fe568c675417f931e15fc29d812102fd045e54483b1065e1cc466f811717ae13240db81578f8a206208bc117045e33d208bc3b1065e1cc43a5818f0a0245ec4198835116a222c312811725cd0156001800d186a31d402a8cfd1a06055c0d9cbd707062c4a0abc15719be064e2e386e282af0cbc1e8814519ea16f437141458e621d2cb2385d10a0223e49e888870c4a528c08bc6891a0d015608a80550005045634f800d822a0e141c58ac1028a04541c5803b001a000c0318193022e28746b983b107a22c2c5828197161207640ab8b0283271f8c08a4145822a0e2c1c28ac10006003401d8115028a018c08b838b143a0ec44e5872f160a15cc58383e3135a07c4b168b08828b0e141c58b0d028a064c5d38a3f01be06cc5e6419387162c3403181458716045c50e83b1022e0e2c3a2872f160a1b84583837f2c2e2c3c34087591be63fda08ac03b001a000c6178145022a29541e08c15184e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4003803103c605641fc828302a6125401389cb085e28ec0eb83f3083100c6354800780160d3439187690d46002c1a687230ed20ccc39380072122197456f86b2800f002c1a9826f2a9605dc200834d06664a4414183f3077e05b422f87230ed204f409083350e4e1ca439d867f0b321b6c01883e30a4a03340e882c50d8200d403786b90b6a124c29480250a7a001a057c0af2751001e003851a80870a3c741400780860a3c7368e491cae397c71e80071cdd010e7338e611c7e39640218e7e80df1b04357846b14b1019e1af939a800f042c0d580068017002c167806f03c602f2005c40100ce061496282cf00de45549cb818700b604340f181c5072a480422b8267005600cc319833b0462002c1c742318d7e0cbc279947f037e4f4c7dc41c5a72e016c360825f038a0e3c36e800b0c6242620e2c05b06961cec4a181c50a1a000a033c2cf00de164c1b5813300b6048487189cb07e60efc9cb80270ade078c18f83cf04ce0c8c01986330196000c2ad851504b61b7439f938f21ae15941eb806708ea173411843cf8ade1b041c786c920a214521c7c6b50d6e024428c431f86d6016c87193970c560c7c90082670066149419dc75b2aa90c7e4a1870b038a58c4001406f8ede1da44a98fe50e461c7c1a7817707fa10042929163272e1b0403742cf8e764204167831f0d4618ac1fd822302ee430c1a79163079e1df4360826105323b6435c846b0f110c7e9cb86a901fa084c19d8177063d0cee861834f21de1c9c19d927f0d765c14351433b8d82098493586b50d46024436d87aa859f100419d86a9272e1cec3b3836b0d460d2c315872b038a096c29241c58c561b044a1870b08361ae2081c10308c20714167405d80ba10d20b0c223069a0ccc1f7813d2522366c3d187230ed20cf40ac807f02c2112c3d7838e88333ed47c78efb12b23a521f7c34f0e461da41b58213044e164c297436b86d60ff20fdc90d03f50d7eaa9866d083108ce159829d1cc239f47258e7f07de3a0a06ec0dd05363ffc7fc90071f4a3d442a2823285ef1224b1b40dd9d0a3a1c7328e431ca616ac17b80dd06be2eda297d0c30a5d156e5838b052d2a2c4a2a5c54b052a0a6c745454b9d020ab47f4453f8a7e0d7c1ad8f5a8a7f4d6c7f745358cce14d2297d6530305115ead7843484b7430c19896ab02da0df20edd291001905661f2822702ee06ec0b4947f1f2e3da474f8fdf03b60a9c0ac902304b646dc80696af200505661fb8283205e056480143f9a1c60fe42c98456892b51fc2c98e9f1f723f7c8018457007a40bc3cb911508f10e5622b852f07f102f6113859328fe3a7c10983e5067a14fc81182ad017a04741ca816701823da490094250a950e561f2833d06aa0344b559425092902f681180e5055a0f9419e82c504be02f4141900305e20c3c407879b1052495c1ca8f3506be05a47b4455781ca0bc4187880f0f361fccb2c40bd81ca0ab41f2833d06aa430c1ca8169105220b47b4880f227602f4187453f844e088c8aa832328fe164c77f8e9f058a14fc21784770799153632591888a7f51fc77f8e9f0a7e40cc3cc87a5255622f481e847709e5152e801835f092914566848cdf1a0e340c28a8cd08a7f51fc2c98eff24ea3a7a29dc45707f914d61a9804f02ea5ad483d421d8832426410e452f830a157ca26452b855a0a9c14d8fbe86d70d3c1b5817c879f0f3c8b187ae8a535834583445fa1c64f1c2c8826f240e117a293c6050dd9149620083fd05de0f8a28ac6830c4a149a0b1c75d0b0e057c0b1450f995615cc658404182760102286d3850f721eb2285c7430aea435a268c57321ad129626884a4897b236c25e44f58116031419382e889e318e4387852489df15cc3504217811e022c175409f842e027a275c5830a0e09ea215cbcb0ae62f22166c42b17c215d45f140418436170c0e780a526e60b342c68dab0081139e2db82ce89bf238c05c43f187e202e2268c3b707562942264c6c30fed05963918164850f15dc355407f80fe0a1a118c747046108ce071823286f718bc1bd44b98b861a5a01ec03d0bd911a62dd846886031cbc180436b86d612e2261c0851b7912fe39a8a08897b1cc4476431b8eba1ed20cfc73b033d0556287815484631a4418d41df8e6208c2003c1df000d12ee07296ce89471cd4a8c42a5a8820a9425144a598260ec452944a3a8823182250c1412c2a50f224ad00d243e400a245d56307720ecc5544245848a2d641d78baa848b0ee412244858276171c0e4447588ea29a41de8b6e88eb0ebc1d88a3688df11bc53483b718c511be1d583b114e9117e11389cb08af51340fa818488ab288c58a8b2d09022ac2218c12b1e0d10ae2bb857317dd10561138186821b061c086818483df2ffc2bb8be4838307bc0e0817c82c31c740b044119aaa3b3c6b58f70874f0e9c50d83b514250ffe1dd83b914250fce2cd81f1267a0d3a1d2c3a517660ebc5b041998bc2066214cc29905cd0f5e5c383bd150d0f1617a932687871b1c95040798b06141c2e283f3027e01e21e0c58d0d290e161c28ad68753192451a83b9147d0e9e1de83b7155104561dd8114874b0eb41dc8b6e87470e445e8400d8ebe00321c7c3fb07fa084c3864389814612821bfc05700b6073a138c72704e10cbe3bb822721c60be61fe861b0e261882177c0c90645) (ReplayFast.packedGroup 6 0x4bc25f9133295a02ec23f80e9037107ee35e87cb03f611f20dbc63f0e5e236429083ec8337089c00681b701320ac4260819b047217e406687748473163411c8992833716342a0819a836f0034004929108b213441c8817f036e2cbc2ad8b24836f003494881b709a20e44113817f08b200243af872f0d5210bc20481d71faa585c47388ed07fa0cfc0f2904f22ca228c1df83a10d82053428e44d188b2002425e8bb317e229245f2873f0762134225ec30d08b2002425e41b7801a00242ae84590a8a0e440db8b2f144e2c940959694836f00342ae8545072206dc948845907520024204c1d70e7e5534204455d844e0264158858d09d203fc0af815b08d210e42fc455b8e7e13422a2c00d252211640db83a90012151222cc45921c515361129616897b10ac25e863e8a8b10acb0b451b8a3651f229ac257012a3b9a0ccc58d03324cec87482ce8a5f0a3c0eb4529865a0452271c3a92c2d00de5b68036864b18bc19240fb8e9203ea25fc685097d07062e487c6837b06f40e040c7818e4b2a041c73701050fa62718602839f1d241f4410f8eee0b8c0e581cf021e5892292cb33262e2ca2290c72f11b2148414384b50979145628a8bdc8a432904b268ba882ff0eec1d68a18801f1aa4007415190ee170c0bf81508a3b0e440eb86388a370eec1d68a68891b4f14246451598060a1c5f444ef86121552203c4070846052c3204497892e256c5b140dd81e6512c06e44cd88fa1994ad444b7864e12b6add943a83cb31a42b98c6a81d307940744059826e016224ac6c924f5124e249839313ad124e4b283911255124628385830c8900fe01f8393052509c639282708913579c3b5828488eb171caad40b181623b1a0c3c219030d088611085c313351166113815f08b2161c83e8184830f061c248817c864b0cdc19244738bee557c267870288d316341588099078a476a22fc5070b061d740af958888b3089c2c3815f03010b565ab83af175100de01b8b5e85a70b4c16a4457899a29121f6ca432c9a2eaa186c66b174d0bceab58bce81d30bcc1f680e883d3061c0c181e902cd03de95a80f703010b4e15082d280df1af4037430b861a0c2a229c37d02da430a04ec7430139067e28b819e8897180499742e5811e022c06282e48837160c98b43e38c5626e2186c30d19820c341f144198b261a9c811440f826604f401a440d991232042b88c8284b72bbc5728aeb15d2096c571438f96920e3c58d4409956a2ab455784ef15610fe66438c7919160a1c63f43f3944e28945108287143d0fbe590941b166d0f8e1848b7687af31f436b8c76879f1ad4b5789b8872b094c1184129884604a21c7cb29166610245a6400b823a002a1b9cd25084634421b5d5172c7652fa1afd039196d0cce1998a77076231921a9cd3526ae35121a6cd1d1a4240e4692434b8e62486a19dc5db235905760ae8d16866b350469785711aa1000676a8f0900010cce1db83ab14d90cbe3d986b486531894329431f8012585a141c439078909061208b7704820a0a17ac4232986249a161c1f9196d05460a880d683f74cdc0fd803305850b3eafb944c85970094290915e83a3234499893cb114a1472096c631025a0742161c63108a50a0e1db8a3884b71a3c1434241877a0ed453b423988720bd2119c62504631cc48ab41fba5264cdc03e41f188d216ec70b803483cf1d1c1b941d188d64a120d5d5710b5d05762118d30800f14d400340d1a0060a5481140078356435400340639992335a003c063044e034403180070b0e5a72068c06321c603441fb8063000e161c0c2815d07c507162bf819b081a0902068c9cb00c7001c86081ab2522001cb49800703560cc406890c325221cecad38063017e04cc11c803512c627744cf891513a227141d8952682c30584153829b1f8906ae00190c1000d0586737828f1cfd0566065832281bb1af4383400782b203740038353240e447a0acc139000d04362e98b0a8207342466884d719f90376003821902720daa037c6d50cf9001e031800680cf1a94018c1fb25f1009e0628322800f14d400386bd07ca1cec01883ef027a019c9488161069a5424081839508020ff439487230e4e0ccc6cd83f30b260c7414182cb03ce1e8c01380ad02a601fc20781d70831019e003803107de04cc09e86bd00ce088c10981fb00161ecc015826680cf001c01883ef026604f435e92f908020ff418e806700164e5c03780910f660f64001406fa48618cc1334067800e0ff41df840122aa0c7401883ef069604cc090873b26720ca47f2845f0ed243bc2a6871f124201bc37a80670f6607c49cb84590a52043411980dd096e12b481b410d846602f6751829b200d01be35e86ff05ee1aca018c73b000e4ce435e803125220d341a98727066a0ccc09e8d9b0f4601bc111822704261ecc359940b08e6172a037c6bd25f2100437982c3071d00c6037873b267200c41118227042629cc297805b026602f435286bd0daa043422e40bd8d7a0c64379800a80df1af4037834d06a609bc393833302ee100497c86f305861ad2037c45f0e764ce435e80310446084c05e8177217e1c7c490806e821b0bdc38140bd8e764ce435e90c3069e366c393806f8f661acc35a82f7272e1c0a018c6bd08020dac97c86f300b604cc005d425071d001e005929107ca0cf41a683530666)) (q (ReplayFast.packedGroup 6 0x238444d88d911b609b208cd11f29fd02ee05d909308fa4c1c21396110742019a05dc73929fe02ec23a85c724de447a05dc0bb29fe0274018800900ce04641818183162209ee1c88bd484970aec5a641838e7e060c3b288df0f2252cc3658bd307222c3a0c1c73f0e6215bc3e587c30d96258431294b3067e230446688a109fa065420f827a823353fc05d8067013a00c4363875f05da0b9c077848d16220024162809d29fe0f9405d80670d8e0bb407782e7278a1d7c018848d0e7e085c0c1876511b22284125800929fe019c39f876511ae413c3af809d00621b1c17680ef05ce1234587831f06860464abd845684973f3c73a8fc926b2155a0c1d3c500ce15bc1558337049502ee39c94ff049a060c17082df08ea49c405d4183874253fcb408183158e08642e3848506fe10ccb1a95308307060c00494ff013a1cfc1c4873f0eca238444d88d7209e2364450824d26b200c422a4389849a00241c483b108f25a3a0c1c24d00121f2c3e18625092208c205dc73f013a53fc01880090176060c24883b083071f2c3e1818307220eeca5e8a2289230e440bf447987220eec514443b8e7e10ea026c15f2b52102cb4596f52c221124026426d90e21cc4476847904d910ee004876511b210ec1d844559a9e115469f418380ce09343e587c30c4a136c11840f781ee060a240c31b0502154a213c5c5277507b6983847d0996160c22f944303da579c32d969c8287171c0a141b18c1a435a083cedb042d02760838943013a041c0d880df04b7183c22e4239a1da0df20f0c3df0192056ca80413f82be0e8406087872c65014e0af858308fa1a94266844d066e1e1c248813f00a506c604e8107036253fc18c92f92d02088c11c41b1921a124a083c75f0d4902763af86a8808f0a4c398961709020d0c25a84dd08ae011c12d811121521d0c27f809d084e23d426c810703c206c43dd44818526585c1a184572d2a096a175c08d011e022cb7c82ea836f1b6c2cb40dd849a0024149968f01ba0e440db42a594c65a54152409f8b8e04ec04f447f92e615dc4b542cd859a1454a5c81eb83d62f6a1ebc73f0eca235c82788d90442228439890d709660d0c1eb9181190911e61a1843a88ab174c8c096c50c0d09b66008bf317ce292c2e9826d26ad0ec6004876511b222849ac965714960ec45da443b90e222849ac863b2cae1c3c1dd83450a462a3a213c76511b613ec25a88ec800b200c002440991da550411843f98c7e237c3c888ad11b2228439f862526b22674aac94b90d96194c3288479228a127a187c5c927f2072c098962480d301a4187881310910fce09b959e80bb1b6c401877301420174873813127f10a4e1498391059901760508f7b00ba265a1f6c6bf0bea45d44fb43c597622eac1068bae874300cca6a42218e6212cc1fc40b1844202c4873438993d23952169c46d078907160e2895685470a549aa4199844e0ac40cc8098850f1b1c2dd846d084e1c6c38c85ad25c2053c0f987b303860e2212ec87f092a265210fc6c9056e4e2a0fdc5d3152507be11890970c4a108c59341eb98020a1c5f341dbad2a2c920e2c33f0461066e10f863e80cf076c03394fe81d3071423e40c3878e053204ac2b72025019e061800d2522146c061800d033607ac03392910722302400480e880cf066c0069291018607ac3af806707222f645248b61012a0024397877110120b4c15b90312c2e07ec0f741eb961a030e00680c303d64a441c8830c84b7290c1d88baa83d70034061817f252228541d88abc80cf07ac033411995920eec51240dd87e60ec412d40c38336003494880c301ba00241c88bd501d30e443af872f0d5213cc179932f05423f6a06ec0c30722003494880dd03d62f1c006929101860e4406e872f16aa28fc129852d00e9030e581819b01ba003494880e905460024143825d0ebe1cbc3c7850b11822c1458881190aaa1b241818dc12d021aa458380c306f6117c09f84b08547066c585425d9606066c06e800d252203a412e80092c2e15bc5608aab0e5e234c431878f118223b445190b30a160a1c12b8e510462107c31187110692048429281190d920a8c20d853708aa1ddcb8342a38e5e0fcc2408ec500e90976004872f02962c5c5a18ac9144a5a442b788ed0462425c8598711083e108c1a48b2302424cec20d8ae9166e07e459640e981ba03a40f5c319121a4be4a40822303d608e606b862b094d03a6581800d01ba4a44397877110122b045558a1d012a14b4a3340dd83361d7c06e800d2522019c05dc009058a03a405d839100121cbc3c7961717aa08e45e940bb858a0024397878f07ca02ec588423991f2230412e9558817723e44608b0f126224b405d40e98e5e03a41c88c0318021cfc36588ed025f189445188ab298a4d62074cac9144a2c5c5a080e9168503760cd875f0e5e0374345800d252208e41c89617025e15dc2ba909507da0a8c983847d0b9a10ec588827f161d08e6948875f0d1608e4397878f11822b045aa8bd509de2f1a06ec19b0ebe0034948800907420e4406e42a395620a8c59843ed964e0a8c55740dd8d4a2aac50e8b0301ba14d2097c72f212a04ba1d0c00904720024b0b857703f62f2211cc14b04663002097c14b26b22d041c88c0081771b2caac9133295a56ac05d40e98e5e1e3c46088d30fb6239c82786cb2ab2) (q (ReplayFast.packedGroup 6 0x43e12b80c082130044051800909c5028e00a80110012028c080d0e3057e4c2c2b783bf07b202a605480e98202035c2748322817f119c03e40b9ace602e2051c01504320044004875f014615bc05f829302be0604090947b01bb0e4416480c10296095c2bb8aae81831cc420440bf843204ecb898474813f0024008863f11b22284438873f2c2e027c4438219075e0f145d585c9080e0b5204fc3910772027c55740b98b8e086409d81c90fea11d2054d66d28c9028e00880090cde585a04fc343068a279a00ac015002253fc04ec247017d01e604e842700f20cdc14095a8813b424c373875d01d2019c0ab81ec802b53fc04e873f21aa027cb17801100121d9446c801515ee0e9c7ba409f813a027c1c98214813f0044a7f90d507260e9c18f403f8e7e435401f80090022027c1c9801596e6094c00a409f874e435a04ec6e729fd01be86b90970ade107cb2e405dac76545a020c45d212201ba00cc80327150056377968e8023005400380191286005400c8655252243b400889ec8033005439d801920b200540038009013a0054861929104be017486a804100b61cfc0d8842f001215bcb1781e507260f1c0eb81e12055010600c84a10029006600a80070d820054948801905b2010432a84f50107250c50190ed00210176099805b06621cecb4981130f6d006600c8041802a430c0a081332522016c28c80df06621cecac1803f21aa09340908009054a5a3a00cc08f01160ba200ad4ff013a002400a90e3044e0ff418b83d900321d6c02e809f00ce21dc020808305c60b74087811b064a054409b8516813f438c36382170171017600c875b29fe005404e822707fa0f648718edb05c202e200cd4ff002a0274018822707fa0f6487183170606002400c805d00ce0afc43b80410ade1eac39f876511b2237c45087910106043c2f1946509a61bb412582351339020e21785c3009a03bc3bc8e1d1bde35ec15381d680bb0064a7f8015044e0ff41ec83bf21c6002436385c1042e0be4276856f123d0066a7f8015044e0ff41ec90e3062e0c0c04e8031049a0e8476d82e105be1dd40238019009b170c76387790e360542023c4ed293e421200cc459001212f41c8817f071e25840f78b18802b53fc023804d0032447c18b821905d600549f18155021d005604e94ff002a011c02693e3223e086417580a88033013404e94ff0062011c00a80090ebe0064149859301061b1c2e4805c81071d7c2c98293085e13cc819903d03ae04c411a405d9c6a1de200cc21905d61ce456384750276027c2e380a5223e0b6c192870500320bfcb5b84330a1a105c1b68d2c809b011c00a94ff013a1d7c041805d009a014402d8186809b3b6c026826880bb53fc00a804701063b6c1d0809d04320a4c051831705be03041f9826906f60a040d7805c8183020c0d3809d006200243af925909e644e42c981be814753fc88f80468107086439c84750276121405282df296a5a04b1a843e808f0054a7f809d008e020c03386c7042e028c060930f2bce52a43d5844f1c12133c0b240c180ce028c363821701531d6c1ec80b881471b1c10b875b2d020bb417380a301520c6c26281088177057c5f5969c8107027400a80470106057ca318a7104f215bc12680092d1e12441864083806a019c36384eb0b8a085c2168480806b11f4226858302be518c76d80c1006a0136140831a808f53fc04e803100121d7c02682930176019c363859301063f7c1f280090ef216ec02340bb809a0a4c00a94ff013a00c416280090ebe518c1d08a7101ba11dc2c9827901760fec90382df1d3e0f3477f40bb8eb602741b7862b2aa9013602683c300cd02e626287aa809b1ce402686c724e101361d080150eb61ce404e804d05c20b6405c85092a5610fc13440b98c561314104404da9fe0944a7f9681002a3b6c3ad809d01ae1b042624015a9fe02740188009017600540af80b9009a0864175911f06060c5c244836707b2035c2b7811901563b4c18741198e7e1d9446c88df0f220464110851482331bb408c813187220bca08cc1d726462c12026c0b9002a14e4a7f809d0062002403386c7042e12241df83d902320c5c88787ab1da601342b78131049613743a090d6826304c41c883f91802292c5da819717f504c61fc8b0e809b01349bf969c82331b1c10b815f05da0b9c05180a9278a1decad4840b2cce3b4c3c383ed08924c7a05cc01502be1d7405d94ff0ebe0934a3183a11db604fc2b7843b223e43b490395a90816061c38e8412802b02ec04e94ff006200243af85930232060c10c80b9002a0c5c09883670c9e4dcc0b58b11278a054a0c1c0bb0ebe51fc04e8009023253fc01883e500ce1b1c39f876511b221c40f58303030609ec13641eba8fe164c7ef82c508320bb417380ef278a3a7c80182f1097504663af80bb0b2651fc04e82c5001209340f581a70232481c16f94f283d71d7ca3f843a827f3b6c09f41318a2a0e441c7401581720c0c00494ff0e7e02ec149876511be1e4410c86ed09a607ac36385c90c9e02ac9b98015042e072c9e28131035e1eac23290e683d7002439f82930eca237c3c894b30d960a4c0049617057a0e440f540b9a9fe02ec149809d00620024a6980b9077e0f5c166426d94562b3c59984311651060e004873f05261d9446f879129661b2c39f82930eca) (ReplayFast.packedGroup 6 0x3563ab8005217e15bc860803721721cc406a81bf04660a0408a82171775045686082810eae1da434090bf0ade09541c68c9d0e6e537c62e8129065a324408a8e0d14dd08ce0df80d50bd609ea0dfc757000a42fc01b90b90e6e0c6497c968102ff088c0b880d704e2129a06ac757000a42fc2b790c10bd600dc39880d504d22b1457b8b1f076606fa06ac757217e15bc860948125f20efc0bd8b0501f62c1a002d0c10bd60014122826d046609fc06a817f04a252120bfc17f05032f2c1c68c9482ff1cc410b8bbb04aa1cc410b89a31776269c2e9874929be317484b94f702fe434c20e91ad22be0f54212842101d618a426a81250da2444213fc26d04f72f241c68c9284db2c1413682778ae22c1a136c73104d32c1c10b8af2800b07bc2f5803700be2c2c66b90d10ade3f9434085eb006e2f3c12a825d18da447c10883ad062e1eac0f080051991017e868856f04da09dc02f8bd519d21cc413c405fa1a215bc7f286810e6209a45e58ba726be018c33581210432017c9b9952284ef43442b7827684d343442b78fe50d021cc412a827904d20eb4635426984d25cdc060427980c60d149af427797921cc46698063075a31a2136cb050e622c1c9af8063068a2b0210bc13107ce4da2097c6910e8e1b2c09788c30dd60a8415141d18766059203bc9272982565a02fd323112e1cdc36086731f862f1c02f8bcc80c7174c3a494f7231e457a01bc0370eae42fc1988757048e114a01bc03701e201cc86090b90eae1da434090bf0ade074410b873100ee018c1c681311795074624581d1161501ce3ab90c100e642fa128c38d290501ce03982459616085e64c838d179d01ce2b7821700e608ce34880d597aa0e3464f407380e60e345aa83b52cae225c47c80d5179501ce64f8b73061201dc398965720ba4cbc11888c1056e55e431186eb00e6324210bc48b03a31cc45798131160d021e283843f0aa5018e1198c9c806f1d5c39b8fe521a21a042b790c121be021c88f93e304220efc10b803721721be47e1800704a100de1df800702b21f64122803719ae1cc40e8867300c509168608245000e430407d866f04d3425c21186731989091600382450e621e3c47c918119a5094633787310595021e043821721a21d5c86f90c10ade09447f2425d9502338c5e78c6d0a52335a128c0070d0209441d482310e1e335c1898a8102562f3a128c0070752001c34082312cae1c3c47c83fd077e46045e58a7d026a334a10bc00701e308543e84087a1a21d5c39b8213044605c404390b904e203c203dd0b900f503c699c87b30d7a1acc19782f720c21c0c08f8376810f43440bd8223042607f400382650eae437c860856f1fca0f9400783550d46092c1fb80d701e20ea40f8865f0cb2418410b86bb08e2021c115c025045503c6132839b10561e743e88005085e03c40eb8ee501b639aa125c22306460fea11ac14b04a60a84153825516ba1744746407b8eae1cdc03d837684573f341568e7284433c741568e44842f1cc40a5825304aa53dc5ad421584a609545aa420985420a9c72341f38a7a39ca0f8c1f103e507e67ce829b1cbd07ce29583511ccd07c6150828f054e39da000c42f28120004297841083df1a8c7f241ed8d8207b413b824d05da0b9c04982b703724bdc91f41ed902e20748b287db247e06e415b80930ff907ae5c88a3916e207e45c740cb8d7e032c23384e5093504a6398812883cb1d2419d418399d6341cae984ff03050786398909711da0d1c451887309e10716b8b8b65075e2ee20e1c4ff026906fe398813083630ce451980ab132e11ac11581c08357095c118419789fe1d340c141878ba609fa0c1c625038905fe27f951d083905963a386cb11a20b1c2ee41638d96246a06ac5d301aa46020abc68319f10556315812d2aa905468ac819482631d242e9957f29ed042639881090846135cac88cad1a3a0fac0e741099a16329468680fb07d653da06ed0970466027e666842319b500462dc8010811f179463a408d8d86070c06b8437093500fe984814f00465a7c16081f30b4100a66868d1118f62a2c81c8d0e802b341c39888d1114a1f149ac40118a1206aa007c015018a022c00d808f00560044004875f04ce00a4948849302aa21dc03389390646003a014c011002a006c015826700124a44084803f003600a4015826700ce253c0f89617026211fa01fc1090022005400d802b04ce00fc9488155011a022c004821913ca072c09085bd013e037423f4109807e0054066808b073a11d422f8011002a006c015826725220024084815082ab248c1c8894a8213253c39881092c2d054649b839112dd00fe0088015003600ac13380cd09261f7c1ef931b007d04262ba89a1140207e448e40a38e6243fa037c7ed0181005600a800700de005400880a3027e1164084413f844e026415880790b1a130407f815b0bf1028e03780a300220994033816302320426084842b0722085208cc58d05a501be051806f0022099403380090ebe04241d4811928f604c639888e7110a595c47c8761072203741f78347212e08c428f86230e1e2c8c35f825c8233004414983a902be1d743b0856f04ca019c39885690b9a46b48ae86c9077e58f40a7406f802201e4051826500ce002408487610f960e440378ab30aea2ac2037c39107fe095c03781210181)))) (q (q (ReplayFast.packedGroup 6 0xd04387841f0d82030c1c68cad08460fa405581cd132e32da061cb0115e2030c80940cda9b653641268255165602940f084df08460fa2063c03f0286005a048c03f002e024400780050432031c5a88c8f04aa0eb484b80c1299a0572063c0c7075a00140078c74818f003c0028219014a095484b80c102424dcc2bc40a58e622cac57883ad09661dc40f088c1103e107c2118b1d07e2051c9b94091843211d42428ac7014a00d409d8005001e5bb43549231020613cca5a8f31068e3f6a01ad0552c69005e00b8035000a003ca58805900a709545894035800a005c57d800f29b2003c00280351b9d00b62c1802c806b001400794b10e621dc441b878f11f200d412a838d0182425c6328121083e106c24782c3187500d6002800f16022bc406a832d0476404c2228b4f18760adc0c780530b062cf401a8283064a0aaa014c12b0839005e002800f0052023c00b8b51274a09540604017800a003c0148a89000a003c398808f11a222943c788f906aa02442ca809b04aa208c060909726b21c2438786270c5204ac09381231a4a27c44fa80170f0a1b3c42a885f0f82118c0638d1d2ea2057c354857908da3d8a063c8f910f6174c8c092bd0882152204dc005001e2c4a048c73111a6222c46888a50122095441180c10e1e04ac6928c81006e3482048cb4516562cf41e58af0805300fc002800f0122023c3989657018208c484b88d310f6230447c81210c461c24387841f1116106c24780130836123c68c8029018d004e54e8a971532004c3608495208d00a620d848f1a32234c445915f077e031404d8555005259748668ceb0ade0dc2062cc8904c6351204dc3030026457c37283bf25e61822049c39b128a251c5169739104d024600283e5001e0d5412a8343068e2d441cd8a2d104e20a48a987a515e2203c3988771106e1f743c788c104aa2d144a3894504b20b14048932f0dd6155426a84d90da2452c04d81ff031606d2048c2550606093416286c127060bb491f8093241e06e201fc005001e00fc6088091034e00140078b6515a20d5409781c504a61cc4b2b88d1212e201c05b4091800a003c01f8c0515a22d941298c1106121cc4527943f2cae230437584ef0d922f7c35f8091178a19844684091800a003c568835507ca0e5c412882b025e44543ce80c4807f001400782652b9e00fc0484059818209acaef838d025628b201fc03f000a003c02c81c5001e001410c83e52b9e0d540669657034e1cc406088d10462425c47688d30242012440386230c4e18a431288731116033c05b8d531a62057428f85c927f208340498d490fd6519a05bc8c10ff60c2416886ed05ae48f494487a7016e0ad2067c39b128a251c5958827024a1e12066c005001e2e2202cc03f001e00141f2835500b1022ea1f953e80b3573c39881c50182022c118862300b24e944688791100e0b4418480cd056e1bac364938b09c101665c6812b147100fe002800f04ca00fc6088ad116ca0c2412980cf06420162067c00f000a00fc5688b6504a63044602830904ca0d541f28397104a20ac09791150f3a031484985c7027611d410c8bf70392174c35480ef1fc63f3c0de81590bed03165b2825306121cc4527943f13c2425c997905d0ff6380c76e82b4807f001400782652b9e00fc048c321061601663548fce807f003c00295cf04ca024484985c7027611d410c81c90d5203bc0be8447037a0694b1a848f00b2474c28c8fdb007e040a048c00f000a071413280c50121031e0638c8e819b0c2427782971539031e55182631a910316ae786a9021e553c090841f091e106c2f78d191fc50246ae787310182425c090841f0836123c0f5408bab9e0e6c4a28947157228b4413954f018208c402481230c4e18a43c240738d8a0c64a4c845d0d4901be340807f0eb640c48308ff680831d6c020405f8772043a01bc5d104c500b60379096804f2f7c0a78bfc800b1d5c85f8027000a001c3ab90c302da195430b4027800a031400d802b1db6009c0168037217241ec14281f11dd240d201bc027000a3b6c17293c701e201ca016c005218224dc0028027125617ac49a892512c600b485c8115127900b601380051db64f1c062832705ca59bc4b88072804f17ac0028edb278e258c06780cd018a0244045802d003600ac7f290c120f610d44998027121a42e414281f10dfa127410a85f703e627f49ac88a710ea27444e489c52b2e2702013d3c7000a00dc01381070eee385a013c0050122006c01680c5019e3f9435190c11266114483d8edb004e07c432f80c6806f00142f593c7218224cc01b805f13a100de06680cf0be2006c062907b1db6009c11a822a800b4f1c0024025a1223e42002c0370eae001401290bf21864a4400380df006604f409981210dce43543ab856f0b1205b430b81d1077e067c11c8c99150210a467142398e62346c6548a8d1a3e0edca72422f8eae42e485f816d03a100963ab90bf006e001494880df0066430c09e813302421d5c0b681790c2e07441df819f0b1215bc00386e721aa08e43988245042e29f4012822e848b1cc45e1822f14f508e664980fb192908ce0e8816d0d461db210bd34d07d643120e8c331047106fe2b88216832f108c0f041158766065a06ac73103a1001601b85eb000a03541228757217e15bc8608319223e2c2c5e7825504b9) (q (ReplayFast.packedGroup 6 0x4e2c593fc80232b2c5138b3f165e50cc592400f84120882005c7330e6a2f92002c011001600ac00d929104ce250c005802b000a003c507801100364a441338949025e284448686550105002e008800b0046037c12d80050022004c011800f1016001c86a833321860504948824d002d008e0058011000e0cc4123836a802f15e40f19096801700440098005001e0094016800b2186050412690d50e7641641998016801700b4012801121aa004c002873b001e0084023813d0282103c11f9425023a008412680230d7a06a408282370a86002a011c2410d16008c2e080cb0dba4e2a011d0970462189468a401780fe0372009c011004a004c861929104c2097c00b811301be057c98d9693089a23a498e40178022004c948825f04c2430c0908005004a003c00b90d5026605040cf8b530e620ccc47388ed110a21cc011947f0a45005e00890c302420094002800f002e050401386871c0232fc6a882171a5d005e0089291218604840028025001e43540a0824d002d00d614a90268027004404e8013008200d4002807e806b004404e80050022003c0128013005a093486a80410069009e5a28b011656085c59a40138022004c00cc3310e76027486180df026604f494885110f6e5a4a009c00503c6004486a800500220094007801921860484948824d04c2097c01c81330282067c3dc8b531a321cc419980272cae239c476823111f2221443987090026008c1a983cb018900e60089291049a430c0028025001e050409080178666005a00cc00500220094198800f04820c2c016824d023a00e43ad804d00b6050412394250f720de4a8b816b03ea0efc39895fd0462425c384801902ba0dcc997915f0bfa0422026c025005a00e40088331009a014c028805d06de32ea029d20100b901360088331004a0014007830b064200b401c875b0c8e0de4962920120c2015c3548ef11e4a402480a8f87073e06b45364047a186004201cc02d049a00940078005006b090439888e70462413c3128cbf1aa2350411d8c74805b4a44008402799121034632813119050096003801080472a441a68c80802f1cc411888ed0e1e18944398d2f066a148a008c00f000a2774002800f17ae009c0088005001e089c00b92f90eea438c1fe831707b200940f186a9005a008c17082df009900b697c8255014a2d42012c011044e005c1fe83d9000a003c04790e30eea089c97c81e30d52014c01183a122aa0b84023808a804737bc82c802c802f004411383e50bf6001400782652b9e005c8a7930b0422169c0748a0b00461b7c18e87830e2a178c2638ec70162121c05384770d8610d4aea820f0492100c6f38df11bbe190c17d885c8047069c0f186a902b20c8c7d0802d0fb2036405080b508ee39d477387e10072384200bc011000a003c0118459002e573c132803500820092011c00503c6004422c800f000a00440e2826507ca0d5401a80590eb6008a024c2ef2d01008eae786a9005a170439880cb025a1afc2288fd70c56055433e90610d92008c0f596572a9e043c11888c11a12101402486292b0a024a02cc18319bd00d6113858d01320ac407f84c102b611a42fc8119087100963528025005b15e42178fd4804b37bc0824011800a003c0088bd6802f1a0403f875b2062009422e4011800a0044007801716250046002801103c608f403740278136005e002800f00690046007800500222f5a00ac3c70ba20f2c0c78206802300b400a8005004e005c00794db0022424c02c83e9032e57a202cc0ab0b920a1ca9b815f2632579c19b833903620a140e0845d026e1e32008c02d002a001457d8017001e1cc461d874900b20e34578805f065a0f1c47c88312142404c0c482b720622d3c31288cd09fe140c5958b3d0276110c0084059802a001461d800f29b600b46328005002a003c4dd89b715f6174c3a480170dbe1cc402c8cad0ae213fc8af91ad219e549486983d307aa03ac93e4059804e0f8400b402d801e001400a94b1004e01cc02c800f000a005c00a802700e6373ca5886c5005a2bea03ac32d0e92063c281918720721b24444888d116a20dc31194e2805b1cc43c7877111a6425c01680c1046223e441b888b083e30ec09083410186123c1c6835f18c901ce57d8dcf29621cc412a834716022bc410183c703da0c0c4214027800a005400b800f004e2b445b28b9d04a62f14183873117720f1c35e96570462417447c814c80bf2c0411d8af0804f00540028017001e2e7435e800f000a009cae787312cae017c3b8823111f20d0441b80c3006b0e34650402795720e345bb4015802e0014007801500e62b445b28253004e447c1088035063a1c340e28090804f2d946028731149e50fc46982311116188c3878625181e117481886d508b60adc4ca8075004d005600b8005001e005410c911f04224be418e870d2b9e071401a80918d7a1ecc03e8467011715e484b4035a23e0c7410c92f90b8e04ec23a80b903921b0c01a93bd2a61005600b8005001e0054039c31925f200c4b40803f844601cc06b4015802a022cae780c10462425c312803f0af2117481886d508ce418426481af0ef500fe697812b1541005604595cf005a022c0208014802f003c00b800517ad005e0028091002e00fc00780c729b61cc43c7877111a623e441b888b019a030411890970242) (ReplayFast.packedGroup 6 0xac0038c9e806700cc6848001011100ce01b803919f64304014918111f234043988033193e001c5ea84b318e500e62c882b90d461dba01bc00118660f446394033800230cc015c02b07022f52015c0071622327c0008387186500a60158029179500ae0158b06805b1b04b8496af07c500ae0008383185100a60008b07000e32541c38c28804f009c010c0010041009e1c880010709008e0008b9e804306cc61a401f853a0acc73c401b81c646ea00cc2f1051a4f72006c0010019005e0a894ac80230ef4008821f20b9004e3888095048500461de8010801703241934009961a2c4456b8af3161e0f24b3d40058776005a000c001000a274a000c00900320002004c001002600e4099813d0f7200843ad80090066555a004c0010e76004c3ad80050016006ca83803902820cc486a8121007e0c04099813d0f72008430a821d003e19d400486c9197a34f40208d4703420792010c0010016004c198836b000a000400580130036541c86a8331069e0504090803f08de1a04123854d0081007e00280010016004c00d9507028243540908027007e103c9488021006e010200dc001007204cc009813d0f721d6c198873b0036037c00f80230d525512011c001007205040058121003e00fc0028027026604f4009801b01be00cc0cf92910cb6008c25b86a903c600ac1128d028047050409080050ade58c427e81e319b25244681401f800200e4009875b06621cec00f951702da42043b6401f8026000401c800b25221d6c85f865b000a4f1c0a090d50ade05b432383bf003e2a0c66c8ce506d233da00fccb1195603ec65c401b800a000401c81410242006c013800b0642004c19886a9048e007ca8b401b800200e4009875b0662008c00d95168047091c000401380024354009401f82d64e5200dc16d217d004e00080050016004c016801b003e430c090803f004e139c0208009072600a40118caa8083139c54f8d3d1a8e154432b8c8c803f006c009800b000a00e40908027008600140008013003600e40908027001600fc00f83010e762a7c65e83070082093414b8d130b824842020d2910001009e5a58009004d00fe002803f0082010e0048036808334f465e8d2b042e353201fcafd165e2cfc10b8b248073430c000402d8002004c00580050d16430c0908141004e00b401bc39319625a54655402d8002430c0a083010d16001454f8d57197a35641db81648057408c1568e9e80530e4c2874027965e076c5a5401f96ea2ad41c98b9680371b9c00040138002004c861822f2521004e0008757218608cc948400b800e00060028001278e007a000c001000a430400f4001800a004c00d800b0002001400f80050e6e42e4868856f27c60efc7068cf719ca08140e7401b800a004c0058001000a006c00fc0291a05006e7f283750d45005e2e881fa80170014009800b000252041ec803125f200fca4083d906324be439b8757217205fc868400b800a006c0058561218213da005c01b000a002c00f90c103c65224002851b002d002e002801b0056009c005402b816643046a6400b800a43040f19489000a002c28d96171a8e323454f8d2b0a0200da013c01b08be160c06482130175006e0028029004e00140098757000200147f290d10d0215bc86f800b0a3600b40178cf70f1e23e401c81fd08020ff418183bf0036434c01591811a7500e6867860b00561752017c5bb0d6100b63ab90d121be15bc002802f005a34da017c51b001633646998a83026a018c5e5402d97fe2a6c0e18d228057135c6654017ac2e340a000c005005615840008459000200ac0048017020209940338005078200b200bc02b001200040248017057e453c985856f077e02a200bc00500560004132800900ce00bc1128016805f046409f402d844a0e9418f402b80024f1c013402987462c32000c001000a33da000c00500022f4439f8b8307720024a0d8cd900f2142c67240018002009e0028d02804b16ec23682288047066c65a401f8e7216e404393ba802f0e94b0b4013961a1fe464d4011a79e5612007c7330e6a2f22000d0c1000a00042f58cf7000a002c66c8ce5037e326a000c005000243443ab83a521be002c85c90c10c8615bc7f2868106aa00440d393e3077e003c6918d371a96052c59f8b9309fe1e3c3b893cb101202da007c00b001d00468688757000a00041d290df001643042b7801100260efc0074013a172092c1fe40119a462ffc54d80291a6d003e3c788f923023392000c26521a215bc7f287570e6e00140f780010422430486f8219223e4f8c3c186f90dfa1bcc7e18f132a8e004c0ec800f01de05e40e3400f92aa003c0138b3e801f255403e845b098e003c01181610c02005a007cb2503ae42dc59c40018eae07bc8688fe5000a430486f8025001e0ff420083d90df21bf4379870d01e600440bc817326fe0df42cd800080230044238807c80233c4c00f400f83de1d5c86f800521a243040bb817102f601ec1df811f002250d4007402583de3f94361802507fa10041ec86f3017e1c3200fc005077e0044013828506de007c0178f4e804f008c0b080170c02034a012c75721be43040f790d10e6e0014109822302e205ec03d83bf023e004404681f10b76004a011c1f9051e0a9c730401b8896175200bc1f30a7a010a009c0130509000600080451505))) (q (ReplayFast.packedGroup 6 0x11450e8ac10776093456b832b0032014c1c0834915e6048401e864b2901014e312881b102e2294251863d0a06107c99d8b088033006400d402d809a099400d8ac10ed200c43ab802c80a32b5c0268ac1143a09341dd812b06560d2440f801b21724304587802909fe077c022404d80022b5c0038003143a2bcc126804500721d2c35e800715e61cc41db85dd0f1e23b436488411146014402695050e01014600d86810d3a1a62026c00715e6006c10193631615006e00d8007004e2b0200fc01f1d260a6c7f94045809601145e8404b800230bc0038b0d070e326a022c001185e0e0c5864043a8020a2c241403da1be163c07b87210a6500deb5790ef05cd006e01b8b12801704e41ee8043008a2b4c7f7801b1d2205d40b5804b1f5e14fc7ad8ad5142e080c0998adb007a06740d1800b09ce468201ecf8b27b247e43f7900a80370f74021804515a63fbc032803d20220bc4072805120923ebc56a89290a7e0d849628f8b03a6006c3cb879d0f3e22743f2881304160c542eb84d521b900f60228ad302420f740218303007a07f40b481bb0a7e3d6c7c58ad5094a285c88c83f5213621043ce87d701b606e201ec07107ba010c0228ad31fde0cf47d7803d009a1d7c3088185258a4f62026c04515a60f7419e80431fde3ebc01e8ef701b61e74415804d0a7e0e62026cad307ba3bdc96293d9009a025c99482c52342496a01ed1552a723f4c16280af0079014607282f102d206ec7ad91671f15012e1ee804302ea05ac824853f15a901161ee8043008a1f540284045809e41fc02983dd008605ac29f897b12f2304c027817502420cf402580d120d601541e983d500b23fa47fe8fa31e9a03b40a08c1f00ae12a425584af1ff601147fa4059809603444bd897902420cf414a8fa71eaa407c0758141183e015c25484ab095e407480c8045a0ee011202bcbb7113a5a54412839680ab3fbc14a901080a70f7402180530a9605d48244053a0fa0f74021805107d604cc029816902720fac029967500aa015c74082b3236a400a02bc29d053646d474f405587d6014c07e8057051e0a7414d8e711cba3a7c8aa91a300aa390202bc3eb00a603f41c38ffd1d023dfc7a680e700c20acc04281dd2232400c89891a312ee401202ac1dd010a0e1c17e829b1d42393c74d84af0216038489440539f460a6c73140519fde0a6c748404d87ba184460d93d880970abc14e8fe880934ca483d801d009e011e3258180808b401414a90248087156415c8288807f00fc5e44041870600ee0008c3480730f2456b4037800200ea019d329005100b6579838115ad004614881d480130ed41dc8c1d000e2e7a001c0090002000a004c009000e000401580330d0200445cf80430ea60ae42b7874b2182437c4da802917922f3c27f85d3005a00dc46188bf10fa413c2a3835d230100b60038001158243043a9896906060c245aa81b7005900de2aa86eb178e1b2431586bf079d004600890c1005100460048011057215bc2c8858f006e00fc39a8278806f00046168383161500662c78b04802300ac02080090066006439a8007006e004466d954900aa020463840118bf61cd40084037806601042fd80090056006439a8681006e00e466c80118ae2004201cc02b0e6a552454183bb26cd00de1f286250ea20e0c19587350ba655ec3658037030e00e4b7588fb113e22fc27f84d709b222ac0ca94750dd60ca412b825904ea01a2021c6a3006501060158009006600641c18b0f0056002401980190ea21b2c00480330d0200ac39a80430efe0efc1fd83030dd623043c783bb07fa089c02040438e6a23e447e878f0f220eec375830321c61004020c21915010066340800112fe260c6188041003230ba020d4ad2af617342ed8c2d1856089c2c8851280331b2c312874d0e6a23e447d88fd114222ac3c8947527b6194c375833f049e096421e8019119a14143f8403380121da43aa80290e7a1dbc2b78953000e0004015955d26c6003c0198b9f17a62f245e786cb09fe174cabd95bf11f20d64466862517a100fe0008c2707062c12019c009000e557400793630ed21d54014876f0ade254c015803319b2336c66b806d0686018a019c0072aba003c9b187690eaa00a43b7856f12a60046008827919ed004627f800104f230b40ab8cf90656189401c4009801200440008033183a0e0c57940378d961d2c82788a9006e44ca01cc6cb0e9622d446588fb06b644ca01bc35b065100ce0008381071a2b5a008c00117762e7c1c38ac080130004004803b186a307456b8011185a00ac6178731025e00cc15c8c30806700042c78589184e06fc01440118002002401d803918690026000803b00220e1c589800900722c2a004c011070e00cc587802b27ae23f43c888fb115623e441888a10d960f243a7892d00022c3400481910c4a267412681e706521bac18293db080a012caf284d501da0d5c1168ae1143a130c2224033800200ec008838716261d4c85f858f0b122c140148733037d0046000803b00562bcc6508c9b0e6204bc3488c9d0ea626d464c803316e6094c184862b217e15bc2c480290ba6149c26b8c910d7e004430c40338056326c3988af3025e327434880010faa31744d4803b19421d4c3a590c1005200b404086c90db6183413e87a10272135c9b98c90805700040198c3317aa) (q (ReplayFast.packedGroup 6 0x3e0258004801b001402590b900120e1c64e90bf0b1200a40048005006a0e1c6498625001242fc2b78005136a1da4340838708f63264648954714de009c5b98499007a045c62e40058012005c1c38bbb00221a0400b800d002a1a9439b801b001e001402280190d7a3f0c00e88a5092d00761d488d08033005c008800d002a1a9400d8045000a107c1009547132e42b4378801c800b002400b8011002a1a9400d80050b22430400686810002520497c83190d8a00bc02180210426088c2a78171007211cc217824d005600b48bf877b06b20d8ca4c85b509fa008c5f2801917e1008e051809e802b00241c580148043000418c86c508c200dc07781f0802300241c58011002b42e4010401180020a240048387002e2eec01186c504ca054cb6b80f920f6013c95b80ef0d86002400b838b001a123c08d8011002a341c603803316c6027c0b989de8023054cb6b800907ee05bc00882a900d5008e004801707160e1c5dd800d004200c413296d702a64adc18e907b009e123c0778737000a43049b18fc302f62f3c00a8bf3180e292c5b18be7031a009200ac273002a1a1c022401584ca3f247758f212e923e92004c00900760e4c0008c1d000e008a004c001004600d461380090006551c52a8007183a42e4618873b008a009c5b38499007a04146168015182900260118001006a00fc0018007184a011461390b9183a430461880290d0e04a40df8009076e30b45b396b114a900fe39887331879008e01180178722005a005c00b069d00d69a390de802f010419e80350006006c00690c1217200142b783830002011401f8c3100521a1c312801708f62d9c0178c24806b0e3400083831839006e2c78004801b0034002801a801b00f4000856f001a006c8608591006a30b4340800300022e7c00090b90052173c0228c310e9a005c5b392f9028a520201ac01b0b22163c00690c10d0215bc01e8003005242e41c18bcf008a00fc5e9862508f62f1c3398a3f022e2e9a00dc01b00022e7c1c58020801b0034010803d000243042c889531e26011c00082890069011e08883830ba2176c6234035808e0a7414780351fc5011e80382a905660abc7e38e83240e3faa01ec047070600f40038bcc807b00f4023c001185500f61c38c96806b02f48039207006900e6362968d0531009e1de8026804b15c4a85401d8992053c0568725003a0092013c6250d0e0e5200bc3b9004d0016009876f0006001c00280390d02434400b80f5008a18945aa83a90729001602290d10ede1a04002803900260954312829f0706305201cc013006600143b786810572434401c8c5904aa305c1d680c080730e0c019c2b9000e2f4a00cc40107f6438c0fe83bf26a62f3a002d0bf0e4604841a78005007e048401c4005800a048499490d1044e105400c85b707fa10042568048800b00140194017a652434401e4005802e00141c18012807b08649f1853b080203e40244017a17e1c8c090834f179e174c2b884ff000a42fc090873d0572434400b96f30a8e0efc43e889925dd005e0a4818103fa4d441b2828926b500168688047009a1cb40238017000a013401e90d11882295c1dd8c3d0e6a341412a8ad8808f04840234017800a013409082b921a230fc095804714b500160268735007a048485f872105724ca486895b7062248ec9938533083e00146248a5b1872316c62a8c4f0776135c27c87d2800b42fc39081210a621ddc868932724760c4429995b7009a00f439e876f265230b420f8735000a312c52e8c5100ea3062002c681000a30dc2e9801700890016365873509ae058c00290aa809b048486890bf0e460d3c5cf403da17e1c8c090834f21a22e7c090804d007342fc390923b0a665adc99490d1007a07a40b78038809b4344613932921a20134014876f0d020ae48688c31025629540228c25057e189403b8c2c809b04acaa38a54808f43449f1821926d6060201cd0d1008e0ff2016c02d052a0a6c726402d9c960ab47a5402b80563a2414d8fe680570a5436640278c4a06aa00dc33d004d00662c28591278e188430d82cf20d603fc00e81f702cd004e00d80132a920062009c02b1616004c5608ae1075a01440148735160a09dc0868e0f00c62bca015c0190436014400c801b278e12e42c8802b269616449e385c3039603bc167402b80a24de407f40138006001c5798013000200e2009c01915c2064c0038af307560114026802b049a00b40eb87710f1e0d2c41b88f90d7a004a026c01b2a8e0062015c01b009a00ac00c929115ae1d2c0038af3007200b435e95dd2d1a2c2c58494ef07562b82026c6df000500b63988044803300640008ad68033014c50e804d161600b45798019003604341ed83810ade09bc560405380520146860801a809b00b4579801b278e2b5c02683811581013600d8591003209ba016c01b005a1644016801b009a1624014404d961628740038ac1009a2c14095802d0ade0434978934c809b00b42c7801a805b001c560801b21a22b5c195874b21820ae43b78029161e1a040018045005a089c97c80f1014613fc2818b0503322c22016c01b05722c3c3b78003008a189434090c10052434456b874b000e2b0450e83bb0e6a04348af8231077e52043e840198006006400080508033000400d8b050b0200a4016869d161e1a04026826528c6) (ReplayFast.packedGroup 2 0x26000c002800700120e2c1c38ca1000a0034391800b0ede2fd485c800b00020a241ee87d5003d002e0068767000a1c8c3aa803500120e1c0008c93001e3264a42800a801f003c85c8009070e3274312800d0eaa00a40028035192613fc3408723069e048417a869b1921)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38621 : (runProg 6 (evenMask 217) (s38621,get4 s38621 0) p38621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h84 h87 h93 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7627,(R u1 Z4 1)⟩,⟨Z768,Z4624,Z768,Z768⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5398,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2463,Z6446,Z2463,Z2463⟩⟩,⟨⟨Z194,Z3729,Z194,Z194⟩,⟨Z958,(R (R Z4995 u36 36) u100 100),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5549 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2666,Z6814,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),Z3886,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5125 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2926 u128 128),Z7034,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4322 u36 36) u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1395 28),(R (R Z5251 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2271,Z6030,Z2271,Z2271⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7329,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3574,Z7725,(R u65 Z23 65)⟩,⟨Z800,(R Z4911 u84 84),Z800,Z800⟩,⟨Z1720,Z5434,Z1720,Z1720⟩,⟨(R Z2506 u128 128),Z6638,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z288,Z3776,Z288,Z288⟩,⟨(R u28 Z981 28),Z5049,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1974,(R (R Z5596 u36 36) u100 100),Z1974,Z1974⟩,⟨(R (R Z2714 u84 84) u114 114),Z6880,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5149 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2157 u46 46),Z5766,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2956 121),Z7105,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4396 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1469 u61 61),Z5317,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2325,Z6098,Z2325,Z2325⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7851,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4941,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),Z5470,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2586 u54 54),Z6727,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),Z3827,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5076 u36 36) u84 84) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z5650,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6899,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4179 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1291 28),(R Z5173 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2200,Z5809,Z2200,Z2200⟩,⟨(R u57 Z3020 57),Z7200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,(R (R Z4472 u36 36) u100 100),Z683,Z683⟩,⟨Z1554,Z5343,Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z6206,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7492,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R (R (R Z4967 u36 36) u93 93) u100 100),Z907,Z907⟩,⟨(R Z1895 u53 53),(R Z5512 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2647,Z6780,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1115,(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),Z1115,Z1115⟩,⟨(R Z2055 u36 36),(R (R Z5672 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2884,Z6944,Z2884,Z2884⟩⟩,⟨⟨Z531,Z4256,Z531,Z531⟩,⟨(R u28 Z1350 28),(R Z5202 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2235,Z5966,Z2235,Z2235⟩,⟨(R u28 Z3081 28),Z7270,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z722 7),Z4548,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5373,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2428,Z6366,Z2428,Z2428⟩,⟨Z3470,Z7563,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7641,(R u1 Z11 1)⟩,⟨(R Z781 u12 12),(R Z4688 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5405 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6518,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5000 u36 36) u100 100),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1952,(R Z5570 u93 93),Z1952,Z1952⟩,⟨Z2671,Z6831,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),(R Z4052 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R (R (R Z5130 u36 36) u84 84) u100 100),Z1195,Z1195⟩,⟨(R u121 Z2115 121),(R (R Z5705 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z7055,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4330,Z599,Z599⟩,⟨(R u28 Z1401 28),(R (R Z5256 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2278 76),Z6046,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,Z7772,(R u65 Z28 65)⟩,⟨Z808,(R Z4916 u84 84),Z808,Z808⟩,⟨(R Z1735 u36 36),(R (R Z5445 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2516 57),Z6658,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z292,Z3784,Z292,Z292⟩,⟨(R u28 Z985 28),(R Z5060 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1981 7),Z5610,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z6886,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z458,(R Z4139 u84 84),Z458,Z458⟩,⟨Z1235,(R Z5154 u84 84),Z1235,Z1235⟩,⟨Z2164,(R Z5776 u114 114),Z2164,Z2164⟩,⟨(R u121 Z2963 121),Z7141,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R (R Z4424 u36 36) u100 100),Z653,Z653⟩,⟨(R Z1473 u61 61),(R Z5329 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨Z3376,Z7441,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4946 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,Z5476,Z1802,Z1802⟩,⟨Z2620,Z6750,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z3831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1078,(R Z5081 u84 84),Z1078,Z1078⟩,⟨(R u71 Z2019 71),(R (R Z5656 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6915,Z2825,Z2825⟩⟩,⟨⟨Z493,(R Z4184 u84 84),Z493,Z493⟩,⟨Z1313,(R (R Z5180 u84 84) u114 114),Z1313,Z1313⟩,⟨Z2215,Z5835,Z2215,Z2215⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7213,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4480 u36 36) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 Z1560 63),(R (R Z5353 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2394 126),Z6234,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7499,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z4973 u93 93) u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1902,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1902,Z1902⟩,⟨Z2652,Z6795,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z5108 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2064,(R (R Z5677 u36 36) u100 100),Z2064,Z2064⟩,⟨(R (R Z2899 u54 54) u64 64),Z6968,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4268 u36 36) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1378,Z1378⟩,⟨Z2239,Z5982,Z2239,Z2239⟩,⟨(R (R Z3119 u92 92) u128 128),Z7288,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4562,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u28 Z1611 28),Z5379,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2434,Z6382,Z2434,Z2434⟩,⟨Z3488,Z7584,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,Z7701,(R u1 Z15 1)⟩,⟨Z787,Z4724,Z787,Z787⟩,⟨(R u65 Z1694 65),Z5415,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6582,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3753,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z973,Z5019,Z973,Z973⟩,⟨Z1957,(R (R Z5587 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2679,Z6852,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),Z4072,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1204,(R (R (R Z5135 u36 36) u84 84) u100 100),Z1204,Z1204⟩,⟨(R u121 Z2123 121),Z5736,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z7066,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,Z4344,Z615,Z615⟩,⟨(R u28 Z1409 28),Z5290,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u76 Z2287 76),Z6066,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3335,Z7379,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7812,(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z4922,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u100 100),(R (R Z5449 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6686,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z296,Z3799,Z296,Z296⟩,⟨Z989,(R Z5064 u84 84),Z989,Z989⟩,⟨(R u7 Z1990 7),(R Z5619 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2764 117),Z6890,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4143 u36 36) u84 84) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),(R Z5160 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2185,Z5786,Z2185,Z2185⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7165,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z664,Z4441,Z664,Z664⟩,⟨(R u62 Z1510 62),(R Z5333 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2345 u125 125),Z6162,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z875,(R Z4952 u93 93),Z875,Z875⟩,⟨(R Z1813 u100 100),Z5485,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2634,Z6761,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z327 71),Z3839,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1098 u54 54),(R Z5086 u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2024,(R (R Z5661 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u63 Z2834 63),Z6920,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4208 u36 36) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5190 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2223,Z5845,Z2223,Z2223⟩,⟨(R u57 Z3034 57),Z7225,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,(R (R Z4488 u36 36) u100 100),Z705,Z705⟩,⟨(R u63 Z1566 63),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),Z6294,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3446,Z7534,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z924,Z4981,Z924,Z924⟩,⟨(R u117 Z1911 117),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,Z6802,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R (R Z5682 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2910,Z6990,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z579 76),Z4284,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,(R Z5233 u93 93),Z1385,Z1385⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7294,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4581,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1618 28),(R Z5384 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2449,Z6398,Z2449,Z2449⟩,⟨Z3500,Z7602,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7714,(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R Z4907 u84 84) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R Z5428 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u128 128),Z6610,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z269,Z3760,Z269,Z269⟩,⟨Z977,Z5034,Z977,Z977⟩,⟨Z1965,(R (R Z5591 u36 36) u100 100),Z1965,Z1965⟩,⟨(R Z2690 u36 36),Z6867,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u65 Z428 65),Z4086,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R Z5143 u84 84),Z1223,Z1223⟩,⟨Z2131,Z5753,Z2131,Z2131⟩,⟨(R u121 Z2951 121),Z7074,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z629,Z4362,Z629,Z629⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5310,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6082,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7394,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,Z7827,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5459,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2581 u54 54),Z6710,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5632 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6895,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4164 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),(R (R Z5166 u84 84) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7172,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4462,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1518 62),(R Z5338 u93 93),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2380 126),Z6182,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z7484,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z884,Z4957,Z884,Z884⟩,⟨Z1817,(R Z5494 u114 114),Z1817,Z1817⟩,⟨Z2643,Z6766,Z2643,Z2643⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨Z1103,(R Z5092 u84 84),Z1103,Z1103⟩,⟨Z2050,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2050,Z2050⟩,⟨Z2857,Z6932,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z523 76),Z4228,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1344 28),Z5198,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2230,(R Z5860 u114 114),Z2230,Z2230⟩,⟨(R u121 Z3058 121),Z7246,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4504 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R Z5367 u114 114),Z1585,Z1585⟩,⟨(R u63 Z2411 63),Z6338,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3454,Z7555,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3716,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z940,(R (R Z4991 u36 36) u100 100),Z940,Z940⟩,⟨Z1925,(R Z5539 u93 93),Z1925,Z1925⟩,⟨Z2662,Z6809,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5118 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),(R (R Z5688 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2917,Z7006,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z587 76),Z4317,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1389 u92 92),(R (R Z5247 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6018,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7303,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4590,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5390,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2453 u127 127),Z6426,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3506,Z7616,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7628,(R u1 Z5 1)⟩,⟨Z774,Z4644,Z774,Z774⟩,⟨Z1659,Z5400,Z1659,Z1659⟩,⟨Z2472,Z6458,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3732,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4996 u36 36) u100 100) u114 114),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5557 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2667,Z6815,Z2667,Z2667⟩⟩,⟨⟨Z386,Z3914,Z386,Z386⟩,⟨Z1182,(R (R (R Z5127 u36 36) u84 84) u100 100),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u128 128),Z7051,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4323 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u76 Z2272 76),Z6034,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3318,Z7330,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7728,(R u65 Z25 65)⟩,⟨(R u76 Z801 76),(R Z4912 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1729,Z5441,Z1729,Z1729⟩,⟨Z2507,Z6646,Z2507,Z2507⟩⟩,⟨⟨Z289,Z3778,Z289,Z289⟩,⟨Z982,Z5054,Z982,Z982⟩,⟨Z1975,Z5605,Z1975,Z1975⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6881,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z446,(R Z4124 u84 84),Z446,Z446⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5150 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2159 u46 46),(R Z5768 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2957 121),Z7116,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4421 u36 36) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1470 u61 61),Z5318,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2326,Z6102,Z2326,Z2326⟩,⟨Z3372,Z7419,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4942,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u36 36),Z5471,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2613,Z6729,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z3828,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5077 u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2013 71),(R (R Z5653 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2812 126),Z6900,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z483,(R Z4180 u84 84),Z483,Z483⟩,⟨(R u28 Z1299 28),(R Z5175 u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2206,(R Z5817 u114 114),Z2206,Z2206⟩,⟨(R u57 Z3021 57),Z7202,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,(R (R Z4474 u36 36) u100 100),Z689,Z689⟩,⟨Z1555,Z5345,Z1555,Z1555⟩,⟨(R u126 Z2390 126),Z6214,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7493,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z911 u84 84),(R Z4969 u93 93),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1897 u53 53),(R (R Z5515 u93 93) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2648,Z6789,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R (R Z5104 u84 84) u93 93),Z1118,Z1118⟩,⟨(R Z2056 u36 36),(R (R Z5673 u36 36) u100 100),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2885,Z6950,Z2885,Z2885⟩⟩,⟨⟨Z535,(R Z4260 u93 93),Z535,Z535⟩,⟨(R u28 Z1351 28),Z5203,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2236,Z5970,Z2236,Z2236⟩,⟨(R u28 Z3091 28),Z7281,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z723 7),Z4554,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5375,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2429,Z6370,Z2429,Z2429⟩,⟨Z3471,Z7564,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z7656,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z4700,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5406 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6526,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u87 87),Z5010,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1954,(R (R Z5574 u93 93) u114 114),Z1954,Z1954⟩,⟨Z2673,Z6835,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R (R Z5131 u36 36) u84 84) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z7059,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z602,Z4332,Z602,Z602⟩,⟨(R u28 Z1403 28),Z5266,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2280,Z6050,Z2280,Z2280⟩,⟨Z3327,Z7366,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7774,(R u65 Z29 65)⟩,⟨Z811,(R Z4918 u84 84),Z811,Z811⟩,⟨Z1743,(R (R Z5446 u36 36) u100 100),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6674,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z293,Z3787,Z293,Z293⟩,⟨Z986,(R (R (R Z5061 u36 36) u84 84) u100 100),Z986,Z986⟩,⟨(R u7 Z1984 7),(R Z5611 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2757 117),Z6887,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z459,(R Z4140 u84 84),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5155 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2173,(R Z5777 u114 114),Z2173,Z2173⟩,⟨(R (R u121 Z2964 121) u125 125),Z7142,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z654,Z4428,Z654,Z654⟩,⟨(R u62 Z1504 62),(R Z5330 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2339,Z6133,Z2339,Z2339⟩,⟨Z3380,Z7442,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z4947,Z859,Z859⟩,⟨Z1803,Z5478,Z1803,Z1803⟩,⟨Z2621,Z6751,Z2621,Z2621⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R (R Z5082 u84 84) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2830 63),Z6917,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4192,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,(R (R Z5181 u84 84) u114 114),Z1322,Z1322⟩,⟨Z2217,(R Z5840 u114 114),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7216,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4484 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1563 63),(R (R Z5354 u36 36) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2396,Z6238,Z2396,Z2396⟩,⟨Z3441,Z7510,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u114 114),(R Z4976 u93 93),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u117 Z1903 117),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2655,Z6798,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5109 u84 84) u93 93) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,(R (R Z5678 u36 36) u100 100),Z2070,Z2070⟩,⟨(R (R Z2900 u54 54) u64 64),Z6969,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4276,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,(R Z5225 u93 93),Z1379,Z1379⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨(R (R Z3120 u92 92) u128 128),Z7290,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4564,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u28 Z1612 28),Z5380,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2438,Z6386,Z2438,Z2438⟩,⟨Z3489,Z7585,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7702,(R u1 Z16 1)⟩,⟨(R u76 Z790 76),(R Z4904 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),(R Z5418 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6586,Z2489,Z2489⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z974,Z5021,Z974,Z974⟩,⟨Z1961,(R (R Z5588 u36 36) u100 100),Z1961,Z1961⟩,⟨Z2681,Z6854,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4074 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R Z5741 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4348 u114 114),Z620,Z620⟩,⟨(R u28 Z1412 28),(R Z5292 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2289 u100 100),Z6070,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3337,Z7384,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7813,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4924,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5451 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6690,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z297,Z3800,Z297,Z297⟩,⟨(R u28 Z990 28),(R Z5066 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1992 7),Z5623,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6892,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4144 u36 36) u84 84) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),(R Z5162 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R Z5790 u114 114),Z2186,Z2186⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7167,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z675 u46 46),Z4443,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1513 62),(R (R Z5334 u93 93) u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2346 u125 125),Z6170,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7459,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z877,Z4953,Z877,Z877⟩,⟨(R Z1814 u100 100),Z5486,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2635,Z6762,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),Z3841,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1100 u54 54),(R (R Z5088 u84 84) u93 93),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2030,(R (R Z5663 u36 36) u100 100),Z2030,Z2030⟩,⟨(R Z2848 u53 53),Z6923,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z519,Z4212,Z519,Z519⟩,⟨(R (R Z1340 u92 92) u94 94),Z5195,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2224,Z5850,Z2224,Z2224⟩,⟨(R u121 Z3046 121),Z7235,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1568 63),(R (R Z5358 u36 36) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2407 63),Z6318,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3449,Z7535,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R u117 Z1914 117),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6803,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),(R (R Z5684 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2911,Z7001,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z581 76),Z4288,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,(R (R Z5235 u36 36) u100 100),Z1386,Z1386⟩,⟨Z2245,Z6006,Z2245,Z2245⟩,⟨(R u126 Z3204 126),Z7298,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1623 28),Z5385,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2450 u127 127),Z6414,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3501,Z7603,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z7718,(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R Z4908 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z5429 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u128 128),Z6614,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨(R u28 Z978 28),(R Z5036 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1971,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1971,Z1971⟩,⟨(R Z2691 u36 36),Z6874,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u65 Z430 65),Z4092,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5145 u84 84),Z1224,Z1224⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z7080,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,Z4364,Z632,Z632⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5313 u93 93),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6086,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7395,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,Z7838,(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4937,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5464,Z1765,Z1765⟩,⟨(R Z2582 u54 54),Z6713,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1046 u53 53),(R Z5073 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z5636,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6896,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4168 u84 84) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1282 u93 93),(R Z5167 u84 84),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2194,(R Z5804 u114 114),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7179,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z679,Z4463,Z679,Z679⟩,⟨(R u62 Z1519 62),(R (R Z5340 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2382 126),Z6190,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z7486,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z885,Z4961,Z885,Z885⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨Z2644,Z6770,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z335 7),Z3860,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5095 u84 84),Z1105,Z1105⟩,⟨(R Z2052 u36 36),(R (R Z5667 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2863 117),Z6933,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4232 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1346 28),Z5199,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z5954,Z2232,Z2232⟩,⟨(R u121 Z3059 121),Z7261,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4506 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5368,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u63 Z2413 63),Z6342,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3456,Z7559,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3718,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z941,(R (R Z4992 u36 36) u100 100),Z941,Z941⟩,⟨Z1928,(R Z5540 u93 93),Z1928,Z1928⟩,⟨Z2663,Z6810,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z367 71),Z3883,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5120 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),(R (R Z5690 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2920,Z7014,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z590 76),Z4319,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1390 u92 92),(R (R Z5248 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6022,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3231 63),Z7304,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z754,Z4594,Z754,Z754⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5392,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3509,Z7619,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,Z7629,(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z4656,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),Z5401,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6474,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4997 u36 36) u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5567 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2668,Z6816,Z2668,Z2668⟩⟩,⟨⟨Z387,Z3922,Z387,Z387⟩,⟨Z1191,(R (R (R Z5128 u36 36) u84 84) u100 100),Z1191,Z1191⟩,⟨(R u57 Z2099 57),(R (R Z5699 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2929 u128 128),Z7053,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4324 u36 36) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1398 28),(R (R Z5253 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2274,Z6038,Z2274,Z2274⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,Z7729,(R u65 Z26 65)⟩,⟨(R u76 Z802 76),(R Z4914 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1732,(R (R Z5443 u36 36) u100 100),Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6650,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,⟨Z983,(R Z5057 u84 84),Z983,Z983⟩,⟨Z1976,Z5606,Z1976,Z1976⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6884,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z450,(R Z4128 u84 84),Z450,Z450⟩,⟨(R Z1232 u87 87),(R (R Z5151 u84 84) u114 114),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2161 u46 46),Z5772,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2961 121),Z7126,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4422 u36 36) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1471 u61 61),Z5325,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨Z3373,Z7421,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z4943,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u36 36),Z5473,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2616,Z6734,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z318 71),Z3829,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z5078 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R (R Z5654 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z6901,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z485,(R Z4181 u84 84),Z485,Z485⟩,⟨(R u28 Z1300 28),(R Z5176 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2207,Z5821,Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z7206,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z696,(R (R Z4476 u36 36) u100 100),Z696,Z696⟩,⟨Z1556,Z5350,Z1556,Z1556⟩,⟨(R u126 Z2391 126),Z6226,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7496,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z4970 u93 93),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1899,(R Z5519 u93 93),Z1899,Z1899⟩,⟨Z2649,Z6791,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R (R Z5105 u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2058,Z2058⟩,⟨Z2888,Z6951,Z2888,Z2888⟩⟩,⟨⟨Z538,Z4264,Z538,Z538⟩,⟨Z1358,Z5206,Z1358,Z1358⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨(R Z3092 u64 64),Z7285,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4556,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z5376 u114 114),Z1606,Z1606⟩,⟨Z2431,Z6374,Z2431,Z2431⟩,⟨Z3472,Z7576,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,Z7683,(R u1 Z13 1)⟩,⟨(R Z784 u12 12),Z4702,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1689 65),Z5409,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6530,Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3741,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z5014,Z971,Z971⟩,⟨Z1955,(R (R Z5575 u93 93) u114 114),Z1955,Z1955⟩,⟨Z2675,Z6836,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z415 65),Z4060,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,(R (R (R (R Z5132 u36 36) u84 84) u100 100) u114 114),Z1200,Z1200⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z7060,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z605,Z4334,Z605,Z605⟩,⟨(R u28 Z1405 28),Z5275,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u76 Z2281 76),Z6054,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3328,Z7367,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z7789,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4919 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R (R Z5447 u36 36) u100 100),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6678,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3789,Z294,Z294⟩,⟨(R u28 Z987 28),(R Z5062 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z5615,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2758 117),Z6888,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4141 u36 36) u84 84) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5158 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z5780,Z2177,Z2177⟩,⟨Z2965,Z7150,Z2965,Z2965⟩⟩,⟨⟨Z657,Z4432,Z657,Z657⟩,⟨(R u62 Z1507 62),(R Z5331 u93 93),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2342 u125 125),Z6138,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7453,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z4949,Z864,Z864⟩,⟨Z1805,Z5479,Z1805,Z1805⟩,⟨Z2623,Z6753,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z3835,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5083 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5658 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2832,Z6918,Z2832,Z2832⟩⟩,⟨⟨(R Z515 u12 12),Z4196,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5184 u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2220,(R Z5841 u114 114),Z2220,Z2220⟩,⟨(R u57 Z3032 57),Z7223,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4486 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1564,(R (R Z5355 u36 36) u100 100),Z1564,Z1564⟩,⟨Z2401,Z6257,Z2401,Z2401⟩,⟨Z3443,Z7519,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z4977 u93 93),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u117 Z1905 117),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2656,Z6800,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R (R Z5110 u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,(R (R Z5680 u36 36) u100 100),Z2071,Z2071⟩,⟨(R (R Z2904 u54 54) u64 64),Z6980,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4278,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1381,(R Z5228 u93 93),Z1381,Z1381⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R Z3121 u92 92),Z7292,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4568 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,Z5382,Z1614,Z1614⟩,⟨Z2440,Z6390,Z2440,Z2440⟩,⟨Z3495,Z7586,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,Z7703,(R u1 Z17 1)⟩,⟨(R u76 Z791 76),(R Z4905 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6598,Z2495,Z2495⟩⟩,⟨⟨Z267,Z3758,Z267,Z267⟩,⟨(R u28 Z975 28),Z5022,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1962,(R (R Z5589 u36 36) u100 100),Z1962,Z1962⟩,⟨Z2684,Z6861,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4076 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1207,(R Z5139 u84 84),Z1207,Z1207⟩,⟨(R u121 Z2126 121),Z5745,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7069,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z621,Z4352,Z621,Z621⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5296,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2295,Z6074,Z2295,Z2295⟩,⟨Z3341,Z7392,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7814,(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R Z4925 u36 36) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5452 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2563,Z6694,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z304 7),Z3818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z993,(R (R Z5067 u84 84) u114 114),Z993,Z993⟩,⟨(R u7 Z1993 7),(R Z5626 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6893,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4152 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),(R Z5163 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z5794,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7168,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z676 u46 46),Z4444,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1515 62),(R Z5335 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2347 u125 125),Z6174,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7466,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z879,(R (R Z4954 u36 36) u100 100),Z879,Z879⟩,⟨(R Z1815 u100 100),Z5489,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2640,Z6764,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1101 u54 54),(R Z5089 u84 84),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2038,(R (R Z5664 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u117 Z2852 117),Z6924,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z520 76),Z4216,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1341,(R (R Z5196 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2226,(R Z5854 u114 114),Z2226,Z2226⟩,⟨(R u121 Z3047 121),Z7244,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4494 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1569 63),(R (R Z5360 u36 36) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2408,Z6330,Z2408,Z2408⟩,⟨Z3451,Z7544,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3713,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z935,(R Z4985 u114 114),Z935,Z935⟩,⟨Z1919,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1919,Z1919⟩,⟨Z2660,Z6804,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z364 71),Z3880,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5116 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),(R (R Z5685 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2914,Z7003,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z583 76),(R Z4292 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1387,(R Z5241 u114 114),Z1387,Z1387⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨(R u126 Z3205 126),Z7299,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4583,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1630 u64 64),Z5387,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2451 u127 127),Z6418,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,Z7614,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7719,(R u65 Z21 65)⟩,⟨Z798,(R (R (R Z4909 u36 36) u84 84) u100 100),Z798,Z798⟩,⟨(R u65 Z1704 65),(R (R Z5431 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u128 128),Z6622,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨(R u28 Z979 28),Z5040,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1972,(R (R Z5593 u36 36) u100 100),Z1972,Z1972⟩,⟨Z2697,Z6878,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),Z4096,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5146 u84 84),Z1228,Z1228⟩,⟨Z2145,Z5759,Z2145,Z2145⟩,⟨(R u121 Z2953 121),Z7084,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4374 u36 36) u93 93) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5314,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6090,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,Z7844,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z4939,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z5467 u114 114),Z1779,Z1779⟩,⟨Z2584,Z6717,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1047 u53 53),(R (R Z5074 u84 84) u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2007 71),(R Z5641 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6897,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4172 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,(R Z5170 u84 84),Z1288,Z1288⟩,⟨Z2196,(R Z5805 u114 114),Z2196,Z2196⟩,⟨Z3018,Z7185,Z3018,Z3018⟩⟩,⟨⟨Z680,Z4464,Z680,Z680⟩,⟨(R u62 Z1520 62),Z5341,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),Z6198,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,Z7488,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z887,Z4963,Z887,Z887⟩,⟨Z1893,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1893,Z1893⟩,⟨Z2645,Z6775,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1106,(R Z5100 u84 84),Z1106,Z1106⟩,⟨(R Z2053 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6937,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z526 76),Z4248,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1347 28),Z5200,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u121 Z3060 121),Z7262,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4508 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5370,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u63 Z2417 63),Z6350,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3458,Z7561,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3719,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z942,(R (R Z4993 u36 36) u100 100),Z942,Z942⟩,⟨Z1931,(R Z5542 u93 93),Z1931,Z1931⟩,⟨Z2664,Z6811,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),Z3884,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z5121 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R (R Z5691 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2923,Z7031,Z2923,Z2923⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4320,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1391 u92 92),(R (R Z5249 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6026,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5395,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2459,Z6438,Z2459,Z2459⟩,⟨Z3517,Z7623,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7630,(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z4666,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5403 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6486,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4999 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1951,(R Z5569 u93 93),Z1951,Z1951⟩,⟨Z2670,Z6827,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3927 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R (R (R Z5129 u36 36) u84 84) u100 100),Z1193,Z1193⟩,⟨(R u121 Z2112 121),(R (R Z5700 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2930 u128 128),Z7054,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4328,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1399 28),(R (R Z5255 u36 36) u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u76 Z2275 76),Z6042,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3322,Z7351,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,Z7730,(R u65 Z27 65)⟩,⟨(R u76 Z803 76),(R (R Z4915 u84 84) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1734 u36 36),(R (R Z5444 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2515 57),Z6654,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z291,Z3782,Z291,Z291⟩,⟨(R u28 Z984 28),(R (R Z5059 u84 84) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1977,Z5608,Z1977,Z1977⟩,⟨(R (R Z2717 u84 84) u100 100),Z6885,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z457,(R Z4132 u84 84),Z457,Z457⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5152 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2162 u46 46),(R Z5774 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2962 121),Z7139,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R (R Z4423 u36 36) u100 100),Z652,Z652⟩,⟨(R Z1472 u61 61),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨Z3375,Z7440,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z4945,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5474,Z1791,Z1791⟩,⟨Z2619,Z6737,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5079 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5655 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z6914,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z491,(R Z4183 u84 84),Z491,Z491⟩,⟨(R u28 Z1302 28),(R (R Z5178 u84 84) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,(R Z5826 u114 114),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7207,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4478 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1557 63),(R (R Z5352 u36 36) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2393 126),Z6230,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7498,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4972 u93 93),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1900 117),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2651,Z6793,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z341 7),Z3873,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R (R Z5106 u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2059,(R (R Z5675 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2897,Z6957,Z2897,Z2897⟩⟩,⟨⟨Z545,(R (R Z4266 u36 36) u100 100),Z545,Z545⟩,⟨Z1367,(R (R Z5210 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨Z3105,Z7287,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z733 71),Z4560,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1607 28),Z5377,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2432,Z6378,Z2432,Z2432⟩,⟨Z3473,Z7580,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7700,(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z4704,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1692 65),Z5410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6578,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3750,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z972 28),Z5016,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1956,(R Z5584 u93 93),Z1956,Z1956⟩,⟨Z2677,Z6837,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),Z4064,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1203,Z1203⟩,⟨(R u121 Z2121 121),Z5730,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z7064,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4340,Z609,Z609⟩,⟨(R u28 Z1407 28),Z5283,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2284 76),Z6065,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7792,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4921,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z5448 u36 36) u100 100) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),Z6682,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,Z3795,Z295,Z295⟩,⟨(R u28 Z988 28),(R Z5063 u84 84),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1987 7),Z5618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2761 117),Z6889,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4142 u36 36) u84 84) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5159 u84 84) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z5781,Z2183,Z2183⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7158,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z663,Z4440,Z663,Z663⟩,⟨(R u62 Z1509 62),(R Z5332 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2344 u125 125),Z6150,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7457,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,Z4950,Z873,Z873⟩,⟨Z1808,Z5483,Z1808,Z1808⟩,⟨Z2632,Z6760,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R Z5085 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5660 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2833 63),Z6919,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4200 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5185 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2222,Z5844,Z2222,Z2222⟩,⟨(R u57 Z3033 57),Z7224,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4487 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1565,(R (R Z5356 u36 36) u100 100),Z1565,Z1565⟩,⟨Z2402,Z6258,Z2402,Z2402⟩,⟨Z3445,Z7520,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4979 u36 36) u100 100),Z917,Z917⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2657,Z6801,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5112 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R (R (R Z5681 u36 36) u100 100) u114 114),Z2072,Z2072⟩,⟨Z2905,Z6983,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z577 76),Z4280,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1384,(R (R Z5229 u93 93) u114 114),Z1384,Z1384⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R (R Z3123 u92 92) u128 128),Z7293,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u28 Z1617 28),Z5383,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2448 u127 127),Z6394,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3498,Z7601,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7710,(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R Z4906 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),(R Z5426 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6602,Z2498,Z2498⟩⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨Z976,Z5027,Z976,Z976⟩,⟨Z1963,(R (R Z5590 u36 36) u100 100),Z1963,Z1963⟩,⟨(R Z2689 u36 36),Z6866,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u65 Z427 65),Z4084,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R Z5141 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z5750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z7073,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z625,Z4360,Z625,Z625⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5301 u114 114),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2310,Z6078,Z2310,Z2310⟩,⟨Z3351,Z7393,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7825,Z35⟩,⟨(R u1 Z827 1),(R Z4931 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1763 u114 114),Z5455,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2576,Z6698,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3821,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R Z5070 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6894,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4156 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5165 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,(R Z5796 u114 114),Z2188,Z2188⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7170,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4461,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1516 62),(R Z5337 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2377 126),Z6178,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7481,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,Z4956,Z882,Z882⟩,⟨(R Z1816 u100 100),Z5492,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2642,Z6765,Z2642,Z2642⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3858,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1102 u54 54),(R (R (R Z5090 u36 36) u84 84) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2044,(R (R Z5665 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u117 Z2854 117),Z6928,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z522 76),Z4224,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1343 28),Z5197,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2228,(R Z5855 u114 114),Z2228,Z2228⟩,⟨(R u121 Z3048 121),Z7245,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4496 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R (R Z5361 u36 36) u100 100),Z1574,Z1574⟩,⟨(R u63 Z2409 63),Z6334,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3452,Z7550,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3715,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z938,Z4989,Z938,Z938⟩,⟨Z1924,(R Z5533 u93 93),Z1924,Z1924⟩,⟨Z2661,Z6807,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5117 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2916,Z7005,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z585 76),Z4308,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1388 u92 92),Z5245,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2254,Z6014,Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z7301,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4584,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z5388,Z1640,Z1640⟩,⟨(R Z2452 u127 127),Z6422,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,Z7615,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7723,(R u65 Z22 65)⟩,⟨Z799,(R Z4910 u84 84),Z799,Z799⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z6634,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z287,Z3775,Z287,Z287⟩,⟨Z980,(R Z5045 u114 114),Z980,Z980⟩,⟨Z1973,(R (R Z5595 u36 36) u100 100),Z1973,Z1973⟩,⟨(R (R Z2713 u100 100) u114 114),Z6879,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z436,Z4114,Z436,Z436⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5148 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2151,Z5761,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z7093,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,(R (R (R Z4376 u36 36) u93 93) u100 100),Z647,Z647⟩,⟨Z1461,(R (R Z5315 u36 36) u100 100),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6094,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7402,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7848,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z4940 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u36 36),Z5468,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2585 u54 54),Z6718,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u53 53),(R Z5075 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2010 71),Z5645,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6898,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4177 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1290 28),(R (R Z5172 u84 84) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2198,Z5808,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7186,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z682,(R (R Z4469 u36 36) u100 100),Z682,Z682⟩,⟨Z1553,Z5342,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6202,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7490,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,Z4964,Z895,Z895⟩,⟨(R Z1894 u53 53),(R Z5511 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2646,Z6779,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R (R Z5102 u84 84) u93 93),Z1114,Z1114⟩,⟨Z2054,(R (R Z5670 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2878,Z6938,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z529 76),Z4254,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1349 28),Z5201,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z5962,Z2234,Z2234⟩,⟨Z3071,Z7263,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5371,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2423,Z6354,Z2423,Z2423⟩,⟨Z3469,Z7562,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3722,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z943,(R (R Z4994 u36 36) u100 100),Z943,Z943⟩,⟨Z1937,(R Z5548 u93 93),Z1937,Z1937⟩,⟨Z2665,Z6813,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z5122 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2925 u128 128),Z7032,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4321 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1392 u92 92),(R (R Z5250 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,Z6029,Z2269,Z2269⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7328,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z762,Z4614,Z762,Z762⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5397 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2461,Z6442,Z2461,Z2461⟩,⟨Z3519,Z7625,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38621 ok38621)
