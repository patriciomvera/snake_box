import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s31910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755296490422283) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 891803993939427366) (lf 48933703852103) (lf 48933703852103)) (node (lf 974931) (lf 828755800259641370) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 837769595577647158) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 8412616117599299239990) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698586323) (lf 101165136265224) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 891803991053746214) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 1117012563684425818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 981901273039814740) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 122052099571720) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244331)) (node (node (lf 15944730714125) (lf 13422362664) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1103469879568367636) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 6051252713483388846100) (lf 6913024035) (lf 6913024035)) (lf 3178845))) (node (node (node (lf 1597573) (lf 105562176487464) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 12885606464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328519692063694858) (lf 16443179088) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1859763) (lf 828753601639006240) (lf 1859763) (lf 1859763))) (node (node (lf 11611119757) (lf 102263910219834) (lf 11611119757) (lf 11611119757)) (node (lf 12684992677) (lf 8412580091001303466042) (lf 12684992677) (lf 12684992677)) (node (lf 119311307530389) (lf 101165807435784) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 108863999836230) (lf 3195149) (lf 3195149))) (node (node (lf 47830836371475) (lf 94568469331996) (lf 47830836371475) (lf 47830836371475)) (node (lf 136352328261814) (lf 1035951066443415638) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366271999406669852) (lf 7969660049559096819724) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3473723)) (node (node (lf 103914386137229) (lf 116554004594728) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 1103475377260806166) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382180388) (lf 972878684514615316) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 1053936880133685292) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 119860995244116) (lf 56628540153895) (lf 56628540153895)) (node (lf 13557596300) (lf 134703462858822) (lf 13557596300) (lf 13557596300)) (node (lf 2040055) (lf 6272640672762163413028) (lf 2040055) (lf 2040055))) (node (node (lf 1433739) (lf 981894675969933319) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 954868679890862144) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 91264834125832) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 972885277557784644) (lf 3162391) (lf 3162391))) (node (node (lf 12416458903) (lf 7379517370382741323804) (lf 12416458903) (lf 12416458903)) (node (lf 855787295844221082) (lf 134700912082952) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321435) (lf 6272613637970259607564) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 6375596055) (lf 136350985551916) (lf 6375596055) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 1103489671180615706) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108012517094375590) (lf 7010483406417541988374) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315))) (node (node (node (lf 581639) (lf 1106006) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 972854491231649800) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 972867685371740196) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 1117009264881107028) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150539933640156676168) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493385) (lf 891817184522125320) (lf 123709622493385) (lf 123709622493385)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 8265096193911231774748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 1103463281961631756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12986944728738600452128) (lf 882782498147827724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293521)) (node (node (lf 10625612834976808796176) (lf 8043735273822407524396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47834058006599) (lf 1103475378200330276) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288167125515646877738) (lf 882787995705966614) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506557)))) (node (node (node (node (lf 548869) (lf 981870490002604060) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 999890384996515878) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007667) (lf 101165405175834) (lf 1007667) (lf 1007667))) (node (node (lf 24740957921293) (lf 100064886964278) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 8412670160794827784246) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 972859988789870600) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 909828291207708714) (lf 3350935) (lf 3350935))) (node (node (lf 1243008891726479364) (lf 1053965467167572064) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 1053958868151484500) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (lf 3375405)) (node (node (lf 10478164982626875768844) (lf 15033172008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421881) (lf 134702523645972) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 3408225))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504387) (lf 1103490773108179006) (lf 14698504387) (lf 14698504387)) (node (lf 958565) (lf 855785095008075808) (lf 958565) (lf 958565))) (node (node (lf 385035) (lf 1026922978950807610) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 1026922976333447226) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 909815090625380360) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 111063023091786) (lf 3326221) (lf 3326221))) (node (node (lf 10256777031044682629126) (lf 100066027552796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909018) (lf 8634085152666482901082) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 828744804203675660) (lf 14832853149) (lf 14832853149)) (lf 3277119)) (node (node (lf 8117414157133615939724) (lf 1117019159478976552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 1103490770423824406) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 891794095449096212) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 128657088397396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 16442572880) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 7969759141945038684196) (lf 2023607) (lf 2023607))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 1695879) (lf 1695879)) (node (lf 1581231) (lf 1008911876090413120) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 101166478606344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 8191327255104513048646) (lf 3293463) (lf 3293463))) (node (node (lf 14563942549) (lf 8412535038512355262492) (lf 14563942549) (lf 14563942549)) (node (lf 12953559227) (lf 134701583253512) (lf 12953559227) (lf 12953559227)) (node (lf 14967070927) (lf 720652911562194956) (lf 14967070927) (lf 14967070927)) (lf 3293511)) (node (node (lf 12819112095) (lf 7084387488397454164012) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 1103472079396962336) (lf 15369543875) (lf 15369543875)) (node (lf 2040039) (lf 738672807629848598) (lf 2040039) (lf 2040039)) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 14630871130) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 136354475212896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513262256791076936) (lf 720657306387382280) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007229) (lf 7453250308979743342630) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 123154362794070) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 1053952271081717832) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 107757508788232) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 120407060603027) (lf 1026906483659030556) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 1103472078054785036) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 972854491232206860) (lf 123710025212065) (lf 123710025212065)) (lf 3424597)) (node (node (lf 123705863954589) (lf 1026915279752052780) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 1103490771363348516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772237994) (lf 909809593470238742) (lf 15772237994) (lf 15772237994)) (lf 9060024331)))) (node (node (node (node (lf 286739) (lf 1053928083772227612) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1103490771766001706) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 891797393983979546) (lf 2023669) (lf 2023669))) (node (node (lf 9887652997285959254020) (lf 1026920777309929483) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1351139264859291684) (lf 1026920777310191670) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 46734814781461) (lf 101165404733448) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 891806192090267690) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 1117015862219309152) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8634058127770183745620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 121506840682651) (lf 900819985864507432) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575585) (lf 1103492969312894996) (lf 12953575585) (lf 12953575585)) (node (lf 15772442819) (lf 738671708118220820) (lf 15772442819) (lf 15772442819)) (lf 3539297))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 13422477384) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1103490773510832196) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007253) (lf 7305793446681575456800) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 1116994971498381370) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8634103149472806371386) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 101166075904008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 12348932176) (lf 3260687) (lf 3260687))) (node (node (lf 10671546515) (lf 116558702215196) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559979) (lf 9150639022727563657306) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810645) (lf 6125012663782550487052) (lf 1810645) (lf 1810645)) (lf 3408193)) (node (node (lf 2214846491) (lf 109962706092076) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1103469879971020826) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 972858889278717972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 15301640278) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 720652908340805640) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161204) (lf 972878685588357156) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 116557292945492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581201) (lf 8486529200181396406336) (lf 1581201) (lf 1581201)) (node (lf 66526426882133) (lf 104465953177608) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 118757994446996) (lf 7822320292945868685340) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953559197) (lf 108859503460360) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 828753600296828940) (lf 53332690018385) (lf 53332690018385)) (lf 3162443)) (node (node (lf 14966579355) (lf 7822320301741961707564) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 134702523744288) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876169) (lf 8191102048734865047574) (lf 1876169) (lf 1876169)) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 15301640203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129204227498147) (lf 128658296356966) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502259728) (lf 891794094777597960) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2015454) (lf 882806693175001126) (lf 2015454) (lf 2015454))) (node (node (lf 10403094675) (lf 128652189450326) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 8634058121173113978952) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 909835981346619400) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 6862900449933387776138) (lf 8634058096983858167836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309487) (lf 1103489670241091596) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976714764448) (lf 675621313334919188) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408215)) (node (node (lf 10805813393) (lf 9150638997438796218412) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 134701181157412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 6272613645666841002010) (lf 7315742765) (lf 7315742765)) (lf 123154362793995)))) (node (node (node (node (lf 1106053) (lf 1105960) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303684) (lf 134702926594110) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023651) (lf 6272631663363885400096) (lf 2023651) (lf 2023651))) (node (node (lf 11611021453) (lf 1116992772206690358) (lf 11611021453) (lf 11611021453)) (node (lf 12684992683) (lf 8486511180285328752694) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726248130400632900) (lf 972862187813158920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3260681) (lf 107764488208452) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 1117021359777448042) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 9150639019429028773972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 7231790286609372577804) (lf 6241869853) (lf 6241869853)) (lf 3473719)) (node (node (lf 103914386186381) (lf 109956934729768) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526433) (lf 1103466581167652886) (lf 12953526433) (lf 12953526433)) (node (lf 59930162274341) (lf 7305676346494193844244) (lf 59930162274341) (lf 59930162274341)) (lf 3457381))) (node (node (node (lf 872488965) (lf 11543863340) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 126457259802696) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832722061) (lf 134703462613062) (lf 14832722061) (lf 14832722061)) (node (lf 8121147447) (lf 891800692518862880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1035933476740448320) (lf 1302673) (lf 1302673)) (node (lf 1433771) (lf 8265042170506912530496) (lf 1433771) (lf 1433771)) (node (lf 52232641470487) (lf 101166210138120) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195157) (lf 7969885257028256448574) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 125354795368476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 134699569741832) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 7305604284502109274124) (lf 53332690034775) (lf 53332690034775)) (lf 3522881)) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 765696606900404250) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 828747003898052630) (lf 15504007335) (lf 15504007335)) (lf 3391859))) (node (node (node (lf 1105927) (lf 13422362635) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 123159932829786) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 855760899175186440) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 891802891542118436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 8265096218100487585864) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332425) (lf 12348686344) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 16442327048) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332555735073) (lf 855785093665898508) (lf 53332555735073) (lf 53332555735073)) (lf 3178833)) (node (node (lf 1318945) (lf 8412616112101741101100) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 134700912476192) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 101165136740374) (lf 1925227) (lf 1925227)) (lf 3391869))) (node (node (node (lf 221195) (lf 15704612970) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 7822320307239519846454) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107603027) (lf 999880487445102600) (lf 6107603027) (lf 6107603027)) (node (lf 16510599358) (lf 972878685722574886) (lf 16510599358) (lf 16510599358))) (node (node (lf 12013723795) (lf 1008926172627337306) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 9150593976835685220424) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 108859033698312) (lf 52232909840411) (lf 52232909840411)) (lf 3457321)) (node (node (lf 1286173) (lf 11543085096) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1103503963892465676) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 828747003763834900) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 123705863938193) (lf 116560447045686) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 101166210834470) (lf 1646665) (lf 1646665)) (node (lf 1648378493358686254) (lf 720660608143589402) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 10470088732))))) (node (node (node (node (node (lf 90117) (lf 954848891969896476) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 134701315129382) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 7453250302382673575962) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 900819990092513334) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 8486403093894271664182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916739) (lf 882787994900283400) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 1026943869403299936) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1008922871206690900) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 7382630408) (lf 122610379350171) (lf 122610379350171)) (lf 3260715)) (node (node (lf 18143888187405) (lf 14227767336) (lf 18143888187405) (lf 18143888187405)) (node (lf 21475369022) (lf 1103472078591655956) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 6272613642368306118676) (lf 15504023779) (lf 15504023779)) (lf 3162463))) (node (node (node (lf 1204359) (lf 109960223064104) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 134704671424600) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 7305658338692754096160) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 981886982677020730) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611185293) (lf 7822320309438543102010) (lf 11611185293) (lf 11611185293)) (node (lf 121510330785989) (lf 855771894291628040) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244301) (lf 972886383511928902) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 7379472334386467536924) (lf 47832446984211) (lf 47832446984211)) (node (lf 1531963) (lf 1117015860944044118) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 8191020978444014092300) (lf 15101305051) (lf 15101305051)) (lf 3506491)) (node (node (lf 6936696433977169445004) (lf 1008922871206674472) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 134702523662358) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 7305793440084505690132) (lf 15369789637) (lf 15369789637)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199971) (lf 123159530176596) (lf 30239724199971) (lf 30239724199971)) (node (lf 14765605004) (lf 134703731048522) (lf 14765605004) (lf 14765605004)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 981894678989979720) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 8043735284817523802176) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 972868784883023880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 999906875724660804) (lf 3211543) (lf 3211543))) (node (node (lf 14563942551) (lf 7822239228152575868956) (lf 14563942551) (lf 14563942551)) (node (lf 855787295844155546) (lf 134701180551176) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195679) (lf 828750301761896460) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)) (node (node (lf 6375858207) (lf 7379517379178834346028) (lf 6375858207) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 1103490770692259866) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 7305631311597431685142) (lf 1892581) (lf 1892581)) (lf 3252619))) (node (node (node (lf 1237127) (lf 704523) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 76973196017672) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 972867686848200740) (lf 893021) (lf 893021))) (node (node (lf 1187981) (lf 1117009265149542484) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 1008916274136924232) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930389) (lf 104458973855752) (lf 136904298930389) (lf 136904298930389)) (lf 3277089)) (node (node (lf 102815008792731) (lf 8412670146501176623132) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 1103464381473275916) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 891789697402585100) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342673)) (node (node (lf 10625756950164884652048) (lf 8265096202707324796972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687899719) (lf 134702523777060) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 891795194960723990) (lf 129207851638955) (lf 129207851638955)) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 1008892087498440732) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 109963645616186) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 134701315375142) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 999900282681540634) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 981884783653765174) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 8486457137089800208438) (lf 59926403964941) (lf 59926403964941)) (node (lf 981901281160872082) (lf 999881586956746760) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3449251) (lf 101166478917674) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 1053965467436007520) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 1117009263874195540) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 5682263784414951669772) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391789)) (node (node (lf 88521223397525) (lf 15435874344) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575613) (lf 1103486372243030036) (lf 12953575613) (lf 12953575613)) (node (lf 15772475619) (lf 720657309608706068) (lf 15772475619) (lf 15772475619)) (lf 3440993))) (node (node (node (lf 1335435) (lf 125353386082344) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 128655746220096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246211) (lf 134702925742142) (lf 15772246211) (lf 15772246211)) (node (lf 958549) (lf 891813892027105312) (lf 958549) (lf 958549))) (node (node (lf 647179) (lf 1035930178205564986) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 8412697184591615311930) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 87966299193352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 111063023337546) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044238822162438) (lf 102265050841116) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957843482) (lf 9150593986731289870426) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305045) (lf 7305586270103599759372) (lf 15101305045) (lf 15101305045)) (lf 3309887)) (node (node (lf 8117414155484147122316) (lf 100067101294636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 134700241387542) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7969885233938512265236) (lf 1892455) (lf 1892455)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 666609712007053320) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 882806693040783396) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 1433759) (lf 1433759)) (node (lf 12953428113) (lf 1026926274868330560) (lf 12953428113) (lf 12953428113)) (node (lf 1777753) (lf 855777391849848840) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 999910174259544138) (lf 3326231) (lf 3326231))) (node (node (lf 14564139157) (lf 7379562406379015110684) (lf 14564139157) (lf 14564139157)) (node (lf 12685107373) (lf 16443179016) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 6272631652368769122316) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 14966595743) (lf 7379562415175108132908) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 1103473178908606496) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892553) (lf 6272640665065582018582) (lf 1892553) (lf 1892553)) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 15033491552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502259728) (lf 747678904554258440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1810621) (lf 765703201487142950) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 123154631229526) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 8265123239698251857992) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 972885277557686280) (lf 16711885013) (lf 16711885013)) (lf 3326245)) (node (node (lf 120409073885339) (lf 8265123215508996046876) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575607) (lf 1103473177566429196) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179297) (lf 76973196574732) (lf 123710025179297) (lf 123710025179297)) (lf 3473749)) (node (node (lf 12953329823) (lf 8412724198492798189612) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768226848774) (lf 1103492970386636836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207784521898) (lf 972859988790345750) (lf 129207784521898) (lf 129207784521898)) (lf 1105931)))) (node (node (node (node (lf 548883) (lf 1053928084040663068) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 134701583564842) (lf 13490512069) (lf 13490512069)) (node (lf 2007267) (lf 7969885237237047148570) (lf 2007267) (lf 2007267))) (node (node (lf 9731940485) (lf 1026920779927552054) (lf 9731940485) (lf 9731940485)) (node (lf 1351139264859291660) (lf 1035927976699150390) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51133264076869) (lf 891797393312530440) (lf 51133264076869) (lf 51133264076869)) (node (lf 3178761) (lf 891817192172601406) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1035953267681312868) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 8412724220483030745172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 6272559594774731063308) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 86322065875085) (lf 864793387331960872) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559225) (lf 134700107169812) (lf 12953559225) (lf 12953559225)) (node (lf 15772442787) (lf 828753600833699860) (lf 15772442787) (lf 15772442787)) (lf 3375461))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 119860189937736) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478159274122) (lf 134703328395332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 882793493264105504) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 105562176667712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 7822320312737077985344) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 891802890870751240) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 118759604731992) (lf 3293455) (lf 3293455))) (node (node (lf 12282159251) (lf 10469687324) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559963) (lf 8634103170363527299168) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 6272586616372495335436) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1103472078994309146) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 999880487445594132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 15435874390) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 747674506507681800) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 101166076510244) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 116554004594699) (lf 1187857) (lf 1187857)) (node (lf 105564794618000) (lf 8634112159970596012096) (lf 105564794618000) (lf 105564794618000)) (node (lf 53332287348809) (lf 107764488110088) (lf 53332287348809) (lf 53332287348809)) (lf 3277083)) (node (node (lf 118759605059732) (lf 8043681221830785957916) (lf 118759605059732) (lf 118759605059732)) (node (lf 12684992669) (lf 134703462531080) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 747674509326467084) (lf 53332690018337) (lf 53332690018337)) (lf 3195211)) (node (node (lf 12819095703) (lf 900814489246040108) (lf 12819095703) (lf 12819095703)) (node (lf 15369674949) (lf 1103486373048336416) (lf 15369674949) (lf 15369674949)) (node (lf 16711983305) (lf 828755799991205910) (lf 16711983305) (lf 16711983305)) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 15436144742) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 136354877866086) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256791027728) (lf 909808493555515400) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2015422) (lf 891813892429758502) (lf 2015422) (lf 2015422))) (node (node (lf 12013707411) (lf 136348502523990) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 9150566955237920948296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 108857020432392) (lf 16711885001) (lf 16711885001)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 9150566931048665137180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309471) (lf 1103490769752735756) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709958095008) (lf 6051225691885624573972) (lf 123709958095008) (lf 123709958095008)) (lf 3424599)) (node (node (lf 12953329821) (lf 102266795671606) (lf 12953329821) (lf 12953329821)) (node (lf 1035937878814244998) (lf 1103475378334548006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 828750302701420570) (lf 7315693613) (lf 7315693613)) (lf 126452897726475)))) (node (node (node (node (lf 1138821) (lf 327691) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 134703329247300) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7305649331493499338784) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 900822189115768890) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234445) (lf 8486529194683838267446) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632852) (lf 738678302235164680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293449) (lf 972885284000301124) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 10469310492) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 1026940568519524438) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 7305577262904345001996) (lf 6510321749) (lf 6510321749)) (lf 3522871)) (node (node (lf 121506572230797) (lf 981894675969933352) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118368) (lf 1103469879702585366) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604257418382426180) (lf 765693305882492948) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 837764098019508268) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 128656283091016) (lf 30239321546787) (lf 30239321546787)) (node (lf 14832672909) (lf 972886379015635014) (lf 14832672909) (lf 14832672909)) (node (lf 7986798679) (lf 7969885240535582031904) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 1116998269764829248) (lf 1433745) (lf 1433745)) (node (lf 1433767) (lf 8412616123096857378880) (lf 1433767) (lf 1433767)) (node (lf 47834326425623) (lf 855775192826560520) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 891820483728162884) (lf 3227925) (lf 3227925))) (node (node (lf 10805764245) (lf 126454307012636) (lf 10805764245) (lf 10805764245)) (node (lf 105015911211163) (lf 134700106678280) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 7453178237092054122508) (lf 53332690001999) (lf 53332690001999)) (lf 3547567)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 46734143692867) (lf 1103475377529241626) (lf 46734143692867) (lf 46734143692867)) (node (lf 16577781959) (lf 7010456384819777716246) (lf 16577781959) (lf 16577781959)) (lf 3424627))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 125358956118106) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 882782497342062600) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 7969885242734605287460) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 1008922874092453972) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8412670170690432434248) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 118759604551688) (lf 66526963769429) (lf 66526963769429)) (lf 3522845)) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 134704670638088) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 891813890684928012) (lf 53332287299617) (lf 53332287299617)) (lf 3211601)) (node (node (lf 35736342749213) (lf 8486403088396713525292) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670170696942895236) (lf 1103500666699710496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 972878684648833046) (lf 61030211084331) (lf 61030211084331)) (lf 3416479))) (node (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 900819986804178998) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 81371242594312) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 999900283486847014) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 1026940571136852058) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 8634103157169387765832) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 111056043720712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522857)) (node (node (lf 18143888236565) (lf 12214255656) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292335) (lf 134699570544652) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 7010456383720266088468) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 123708011454621) (lf 12214517814) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 855775196920397862) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 6272631660065350516762) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10469212171))))) (node (node (node (node (node (lf 155653) (lf 85770967367708) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 128655075131446) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 91267720151078) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007715) (lf 855785094605422618) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 954863185889493046) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 954863182332723254) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916691) (lf 891795194289242120) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 8191246172719034187814) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509587) (lf 1026943869671735392) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 1026937269984608340) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 999917870841004040) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 10478164982626875818004) (lf 704552) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028256) (lf 1103473178103300116) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772459235) (lf 828750302298767380) (lf 15772459235) (lf 15772459235)) (lf 3318163))) (node (node (node (lf 1335431) (lf 116557292929064) (lf 1335431) (lf 1335431)) (node (lf 24741763391493) (lf 123158187999296) (lf 24741763391493) (lf 24741763391493)) (node (lf 14698537163) (lf 134705074077790) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 747685504442744864) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 139275) (lf 1008908580172857402) (lf 139275) (lf 139275)) (node (lf 12684992653) (lf 9150485882748046737466) (lf 12684992653) (lf 12684992653)) (node (lf 121510599237829) (lf 882793492458504200) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 999907981276201030) (lf 3260685) (lf 3260685))) (node (node (lf 47832447049751) (lf 7822194192156302082076) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 1117021358502264918) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 666609718046916620) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 8117288054694580748428) (lf 123151745466408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 1103486372377247766) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 882786896194338836) (lf 15369789605) (lf 15369789605)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (node (lf 120959836651660) (lf 134704670638160) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130743) (lf 7969741127546529169444) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 981894675969933323) (lf 1302663) (lf 1302663)) (node (lf 12953444525) (lf 8265096213702441074752) (lf 12953444525) (lf 12953444525)) (node (lf 103367511432038939215151126) (lf 999890383049900040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 8191327254005001420868) (lf 3227927) (lf 3227927))) (node (node (lf 14564139159) (lf 819740899860201500) (lf 14564139159) (lf 14564139159)) (node (lf 846779546229620890) (lf 134701314785288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321423) (lf 7010483400919983849484) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 10805829787) (lf 8412535047308448284716) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 134700509823002) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711999717) (lf 720658409120333846) (lf 16711999717) (lf 16711999717)) (lf 3375481))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 126458870415456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 675621309442588680) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711434936395595868) (lf 828755801064947750) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1319057) (lf 119855827861590) (lf 1319057) (lf 1319057)) (node (lf 837769598262853778) (lf 1026930672914841672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272277) (lf 972881979022753800) (lf 15101272277) (lf 15101272277)) (lf 3326241)) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 1103466580496564236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944727638820388896) (lf 7969885229540465754124) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375445)) (node (node (lf 10625756967207516225552) (lf 8634031084182186917932) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687883331) (lf 1103486373316771876) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772434634) (lf 7969885235038023893014) (lf 15772434634) (lf 15772434634)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 1008892087766876188) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 116560715481146) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 91267720396838) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 101165405421594) (lf 679987) (lf 679987))) (node (node (lf 9887580933094851559428) (lf 1008906381149601846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 981884780365398070) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 720660604922314760) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 891806190077001770) (lf 3514795) (lf 3514795))) (node (node (lf 1243039678052057092) (lf 1117015861950873696) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322663) (lf 8265123246295321624660) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867162) (lf 5903624713299868942348) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 88521223397517) (lf 15704342568) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575609) (lf 1103489670777962516) (lf 12953575609) (lf 12953575609)) (node (lf 15504007363) (lf 8191075026037589147668) (lf 15504007363) (lf 15504007363)) (lf 3490145))) (node (node (node (lf 1597579) (lf 126452897726504) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772377291) (lf 1103500668712976446) (lf 15772377291) (lf 15772377291)) (node (lf 2040053) (lf 101165807829024) (lf 2040053) (lf 2040053))) (node (node (lf 385055) (lf 1053944576715079738) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8634058113476532584506) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 972865486348091400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 118759604551760) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 105563585773596) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104749883086422042) (lf 8486529214475047567450) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843421) (lf 675616915288408076) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 102266124582956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 1103500666028621846) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 8191246162823429537812) (lf 61029808365639) (lf 61029808365639)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 12482723851) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 14630469718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 675616911396012040) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 891813892295540772) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 1026930675532202056) (lf 1695903) (lf 1695903)) (node (lf 1581229) (lf 8412724209487914467392) (lf 1581229) (lf 1581229)) (node (lf 53332287348821) (lf 891806189405683720) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 999917870841004112) (lf 3162395) (lf 3162395))) (node (node (lf 14564139169) (lf 8412580074508629049372) (lf 14564139169) (lf 14564139169)) (node (lf 12685107357) (lf 134702925594632) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 738667310071709708) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457353)) (node (node (lf 10671579287) (lf 864785692227010604) (lf 10671579287) (lf 10671579287)) (node (lf 14295834821) (lf 747685507328426016) (lf 14295834821) (lf 14295834821)) (node (lf 16711999689) (lf 828753600967917590) (lf 16711999689) (lf 16711999689)) (lf 3473785))) (node (node (node (lf 9740205138888510980100) (lf 15033524320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513254010252492816) (lf 101165002031112) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16376365244) (lf 765703203500408870) (lf 16376365244) (lf 16376365244))) (node (node (lf 1812127763) (lf 125353654517846) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 8412697192288196706376) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 999906875724562440) (lf 136904298930377) (lf 136904298930377)) (lf 3162407)) (node (node (lf 120409073901723) (lf 8412697168098940895260) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 1103475376589717516) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961569) (lf 5682272796012252938260) (lf 123709890961569) (lf 123709890961569)) (lf 3490133)) (node (node (lf 15100813471) (lf 9150593961442522431532) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 134701180911652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 6051252716781923729434) (lf 129207784521898) (lf 129207784521898)) (lf 100064618266635)))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 1103500667370799146) (lf 14564270279) (lf 14564270279)) (node (lf 2007251) (lf 8191246166121964421146) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351139264859242508) (lf 8412697182392592056374) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48933972254741) (lf 909811792090447880) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 104465953570878) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 1053967666459263076) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 9150593983432754987092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 828743704692031500) (lf 6510321755) (lf 6510321755)) (lf 3408183)) (node (node (lf 103914386186389) (lf 1008908577555300392) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1103500665894404116) (lf 106115557171361) (lf 106115557171361)) (node (lf 8634112179769926238370) (lf 7305658332095684329492) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 123158724870216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832722117) (lf 1103500669115629636) (lf 14832722117) (lf 14832722117)) (node (lf 8121147495) (lf 7969876233336327274528) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1008911878707740736) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 900825484362317888) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 90165322481672) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326223) (lf 7305793463174249873470) (lf 3326223) (lf 3326223))) (node (node (lf 12282224791) (lf 119857237147676) (lf 12282224791) (lf 12282224791)) (node (lf 103916399583387) (lf 9150639028225121796196) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 828747003226963980) (lf 1810589) (lf 1810589)) (lf 3473729)) (node (node (lf 4228128799) (lf 11543429164) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1103473178505953306) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 81371243085844) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 12886040640) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 15704342614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 765688905285599240) (lf 6375989323) (lf 6375989323)) (node (lf 206716307144792) (lf 7305766427282834440228) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1140957193) (lf 116557561380948) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 954873077937373256) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 108863999754248) (lf 66526963769431) (lf 66526963769431)) (lf 3375389)) (node (node (lf 118759605141654) (lf 8265042150715703230492) (lf 118759605141654) (lf 118759605141654)) (node (lf 864795044787617948) (lf 108859906113544) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332689952801) (lf 828755799320117260) (lf 53332689952801) (lf 53332689952801)) (lf 3244363)) (node (node (lf 14966579351) (lf 8043681230626878980140) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 1103489671583268896) (lf 14295801989) (lf 14295801989)) (node (lf 2040009) (lf 855785094336987158) (lf 2040009) (lf 2040009)) (lf 3219847))) (node (node (node (lf 1138699) (lf 15435874315) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 81369229328392) (lf 1728595) (lf 1728595)) (node (lf 16510599358) (lf 909828290939273254) (lf 16510599358) (lf 16510599358))) (node (node (lf 14161191059) (lf 136348770959446) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8412724213885960978504) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 972886377069330440) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309863)) (node (node (lf 8043618172539944263818) (lf 8412724189696705167388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 134699570298892) (lf 12819325111) (lf 12819325111)) (node (lf 123709958062240) (lf 6125012668180596998164) (lf 123709958062240) (lf 123709958062240)) (lf 3490135)) (node (node (lf 15100813469) (lf 105565330604086) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278150) (lf 101166210785318) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503516619794991923246) (lf 7010483408616565243930) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770966990876)))) (node (node (node (node (lf 1204357) (lf 100064618266664) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 134703463465030) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 738678305187987488) (lf 2023603) (lf 2023603))) (node (node (lf 10537246853) (lf 954865384912748602) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 8634103147273783115830) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 747685501624123400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326217) (lf 107764488454212) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 837755296490520604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 1053962166686400598) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 7453151215494289850380) (lf 6510321693) (lf 6510321693)) (lf 3359035)) (node (node (lf 88521223348365) (lf 1035937872303685672) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1103472078725873686) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 891813891221798932) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 900814492802809900) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 136352864600136) (lf 30239724216359) (lf 30239724216359)) (node (lf 14765605060) (lf 1103500669249847366) (lf 14765605060) (lf 14765605060)) (node (lf 7986798647) (lf 8191246169420499304480) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 1564847) (lf 8486403099391829803072) (lf 1564847) (lf 1564847)) (node (lf 52232641372183) (lf 882796790993436680) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 7969885260326791331908) (lf 3277077) (lf 3277077))) (node (node (lf 12416376981) (lf 128653330300956) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 134700240912392) (lf 102816351084699) (lf 102816351084699)) (node (lf 105784551419033653416149022) (lf 693631313797922828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195205)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 55530236715075) (lf 134702523695130) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781927) (lf 693636811356061718) (lf 16577781927) (lf 16577781927)) (lf 3473779))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 126458467762266) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 891789696731021320) (lf 7449862223) (lf 7449862223)) (node (lf 1007707) (lf 8191246171619522560036) (lf 1007707) (lf 1007707))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 8486457146985404858440) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 122058139484168) (lf 66526426865737) (lf 66526426865737)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 954848888681562140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 134705073340424) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 101164465651724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244369)) (node (node (lf 53328528793629) (lf 8633977040986658373676) (lf 53328528793629) (lf 53328528793629)) (node (lf 47833655337027) (lf 134700912721952) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 8043681236124437119030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151171) (lf 720658405899026440) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 101166210727974) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1053962168901124186) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 9150611991234194735176) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 972888576092618760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162411)) (node (node (lf 18143888236557) (lf 12482723880) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292319) (lf 1103464382010146836) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 7305604288900155785236) (lf 7181475939) (lf 7181475939)) (lf 3490139)) (node (node (lf 15100813457) (lf 119858981978166) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007735) (lf 6272640667264605274138) (lf 1007735) (lf 1007735)) (lf 10470121500))))) (node (node (node (node (node (lf 286725) (lf 981870489734168604) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 1103500667102363686) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007699) (lf 891813891624452122) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 100064618528822) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8043735279319965663286) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 82468740972552) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 972868784883367974) (lf 3326211) (lf 3326211))) (node (node (lf 46731190509573) (lf 1035951068658057312) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 1035944469373567060) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 118754638495752) (lf 122610245066907) (lf 122610245066907)) (lf 3326251)) (node (node (lf 10478164982626875817996) (lf 14630469672) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 21475368992) (lf 1103475377126588436) (lf 21475368992) (lf 21475368992)) (node (lf 15369789635) (lf 7010483405318030360596) (lf 15369789635) (lf 15369789635)) (lf 3375457))) (node (node (node (lf 1597575) (lf 9060401192) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (node (lf 15772278987) (lf 16443179118) (lf 15772278987) (lf 15772278987)) (node (lf 991349) (lf 7305676353091263610912) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 1008908580441292858) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 8412670162993851039802) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 891800691847462920) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 108864000081990) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 8043555121041219354652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 8412724223781565628506) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810651) (lf 5682272791614206427148) (lf 1810651) (lf 1810651)) (lf 3244351)) (node (node (lf 8117414157133615939732) (lf 1026940568519524392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1103489670912180246) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 7453376399873705295892) (lf 15369543845) (lf 15369543845)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (node (lf 14765555852) (lf 134705073340496) (lf 14765555852) (lf 14765555852)) (node (lf 2023655) (lf 7010528450110397169700) (lf 2023655) (lf 2023655))) (node (node (lf 1433735) (lf 981894679258415176) (lf 1433735) (lf 1433735)) (node (lf 1433773) (lf 981890277923536960) (lf 1433773) (lf 1433773)) (node (lf 103367511405016791359471638) (lf 91266847391752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 972886377069412422) (lf 3277079) (lf 3277079))) (node (node (lf 12416458901) (lf 8043600157037493141532) (lf 12416458901) (lf 12416458901)) (node (lf 855786745484361882) (lf 91267719806984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321375) (lf 7305631306099873546252) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 10805829783) (lf 8633895976193365557292) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 1103500666297057306) (lf 14295802051) (lf 14295802051)) (node (lf 15504023753) (lf 6272631657866327261206) (lf 15504023753) (lf 15504023753)) (lf 3408249))) (node (node (node (lf 1630343) (lf 14630469643) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 128657893703776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 693635708220506120) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007261) (lf 7010528451209908797478) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 119856096297046) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1035937872303800392) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 891820483057057800) (lf 136903762026697) (lf 136903762026697)) (lf 3195173)) (node (node (lf 102814874558611) (lf 981870486714236956) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 1103469879031496716) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025212121) (lf 8191246158425383026700) (lf 123710025212121) (lf 123710025212121)) (lf 3391829)) (node (node (lf 10805829789) (lf 9150539918246993887276) (lf 10805829789) (lf 10805829789)) (node (lf 98530627489893313900199942) (lf 1103489671851704356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772434602) (lf 8191246163922941165590) (lf 15772434602) (lf 15772434602)) (lf 85770966892555)))) (node (node (node (node (lf 548875) (lf 1026906486007955484) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 12482953274) (lf 11208532131) (lf 11208532131)) (node (lf 12101460469257547055112) (lf 134702523826218) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 111830139851395718072385586) (lf 7305793443383040573466) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887652990688889487364) (lf 1008906381418037302) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351104630041640972) (lf 1008906378532274230) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132995625029) (lf 765696601867108360) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 7969885246033140170794) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 1117015860944044043) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 8412697198885266473044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506477)) (node (node (lf 103914654638235) (lf 16643981352) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389089) (lf 1103490770289606676) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 7305649324896429572116) (lf 15504007331) (lf 15504007331)) (lf 3514795))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 116561655005256) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 134702925987902) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007269) (lf 7305766425083811184672) (lf 2007269) (lf 2007269))) (node (node (lf 647199) (lf 1116994971229945914) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8412724206189379584058) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 999887084514967560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 122058139484240) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559987) (lf 8634103167064992415834) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101304989) (lf 6051225687487578062860) (lf 15101304989) (lf 15101304989)) (lf 3375425)) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 134700241633302) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 891794097462362132) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 12483387450) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 15033172054) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 693631310173929480) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583256) (lf 101166076264484) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 1695919) (lf 1695919)) (node (lf 1417361) (lf 8634085138372831739968) (lf 1417361) (lf 1417361)) (node (lf 48934106603593) (lf 972870983906312200) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 118754638495824) (lf 3195163) (lf 3195163))) (node (node (lf 101165808402580) (lf 8486367050803601473564) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953559213) (lf 134703328296968) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 6272640659568023879692) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 12819095707) (lf 8486367059599694495788) (lf 12819095707) (lf 12819095707)) (node (lf 15369576645) (lf 1103475377931894816) (lf 15369576645) (lf 15369576645)) (node (lf 2040037) (lf 747680006884605974) (lf 2040037) (lf 2040037)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 136354743648356) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513262256791076880) (lf 882786895388639240) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577716415) (lf 855785095410728998) (lf 16577716415) (lf 16577716415))) (node (node (lf 10134659219) (lf 126452897726550) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8486484168583169130568) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 107759522054152) (lf 15101272265) (lf 15101272265)) (lf 3211559)) (node (node (lf 120409073868947) (lf 8486484144393913319452) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 134702523580428) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 7305586274501646270484) (lf 123709958095064) (lf 123709958095064)) (lf 3359063)) (node (node (lf 123708011454623) (lf 9150611975841031946284) (lf 123708011454623) (lf 123708011454623)) (node (lf 927851487757353094) (lf 1103500666968145956) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742821) (lf 6125039693076896153626) (lf 7315742821) (lf 7315742821)) (lf 9060401163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 134701583810602) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 972862187813601306) (lf 2007219) (lf 2007219))) (node (node (lf 10537279629) (lf 1053942377691824182) (lf 10537279629) (lf 10537279629)) (node (lf 11611234469) (lf 8412724203990356328502) (lf 11611234469) (lf 11611234469)) (node (lf 51132995510293) (lf 84667764260872) (lf 51132995510293) (lf 51132995510293)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 1117019160485757030) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 8634103163766457532500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 7010429357724455305228) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 121506572230805) (lf 900825483422728232) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559201) (lf 134700107415572) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 747678907372978196) (lf 1876069) (lf 1876069)) (lf 3424613))) (node (node (node (lf 1089541) (lf 11543085067) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 125357748158536) (lf 125355399856260) (lf 125355399856260)) (node (lf 13624713357) (lf 134703328641092) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 8191237162221244547104) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 1026926277485690944) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 8043681241621995257920) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 972867685371379720) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178773) (lf 891817185193279550) (lf 3178773) (lf 3178773))) (node (node (lf 100615985488019) (lf 123155772080156) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276715) (lf 134704670924888) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 7010456379322219577356) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 6375612447) (lf 119858310889516) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 747682208793542682) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 5903651740395191353366) (lf 15504007367) (lf 15504007367)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 16643981398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 101164465094664) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 882795692287361060) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214731789) (lf 981901276328181844) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8043735289215570313288) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 111063023042568) (lf 66526426882121) (lf 66526426882121)) (lf 3391773)) (node (node (lf 118759605141652) (lf 8412616103305648078876) (lf 118759605141652) (lf 118759605141652)) (node (lf 1564735) (lf 134703730999304) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 7453250294686092181516) (lf 53332555800609) (lf 53332555800609)) (lf 3342667)) (node (node (lf 14966841503) (lf 8265042159511796252716) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 1103490771094913056) (lf 15369543813) (lf 15369543813)) (node (lf 136354878750920) (lf 891813891356016662) (lf 136354878750920) (lf 136354878750920)) (lf 3375485))) (node (node (node (lf 106507) (lf 15704580202) (lf 106507) (lf 106507)) (node (lf 129204361715875) (lf 8412580088802280210486) (lf 129204361715875) (lf 129204361715875)) (node (lf 5839167571) (lf 972858889278226440) (lf 5839167571) (lf 5839167571)) (node (lf 1818814) (lf 101166210482214) (lf 1818814) (lf 1818814))) (node (node (lf 10403111059) (lf 1008926172358901850) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8486511190180933402696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 999907975236206600) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 8043618172539877081226) (lf 9150593952646429409308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1103500665357533196) (lf 12819325103) (lf 12819325103)) (node (lf 123709823844512) (lf 6272586620770541846548) (lf 123709823844512) (lf 123709823844512)) (lf 3359067)) (node (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 134702523793446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648378493627121710) (lf 7305631313796454940698) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 85771235426332)))) (node (node (node (node (lf 1335429) (lf 102263909990440) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 134703731900490) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859795) (lf 6272640670563140157472) (lf 1859795) (lf 1859795))) (node (node (lf 11610988677) (lf 102263641784378) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059277) (lf 8265006138411358617658) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 765699900402040840) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 909835988728627270) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 900805692213231644) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1026943867054456918) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 666609716033650700) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 103914654638221) (lf 1117002666804314152) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 1103473178237517846) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 101165002522644) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 1035922481624170540) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 14227783764) (lf 56628003282983) (lf 56628003282983)) (node (lf 120959836651660) (lf 972886379418288198) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986667575) (lf 972865486348484640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 109960223178824) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9150485886046581620800) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907479) (lf 891803990382395400) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326229) (lf 8191246189211708604484) (lf 3326229) (lf 3326229))) (node (node (lf 14563860629) (lf 136349911810076) (lf 14563860629) (lf 14563860629)) (node (lf 855787295844221098) (lf 134700509380616) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195727) (lf 6051252709085342334988) (lf 123710025195727) (lf 123710025195727)) (lf 3342661)) (node (node (lf 4228112407) (lf 128654404042796) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1103486372645683226) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 6125039690877872898070) (lf 15503777959) (lf 15503777959)) (lf 3506547))) (node (node (node (lf 319495) (lf 14227767307) (lf 319495) (lf 319495)) (node (lf 162730472685604) (lf 128657491050586) (lf 162730472685604) (lf 162730472685604)) (node (lf 13893198023) (lf 76971182751752) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 7969903257133114802212) (lf 1007675) (lf 1007675))) (node (node (lf 5436088337) (lf 1053958870366240852) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 8634031099575349706824) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 12348932104) (lf 66526963769417) (lf 66526963769417)) (lf 3211553)) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 16442572808) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517664) (lf 972878683977744396) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260753)) (node (node (lf 53330676293661) (lf 9150485875051465343020) (lf 53330676293661) (lf 53330676293661)) (node (lf 56629748359235) (lf 1103473179177041956) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609002) (lf 101165136986134) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473789))) (node (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 8265042165009354391606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 765694402843820040) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 882796791798988838) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 1117012563415990362) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 9150639012831959007304) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 118753162035208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195179)) (node (node (lf 51129505521691) (lf 12885426216) (lf 51129505521691) (lf 51129505521691)) (node (lf 7084410014100092207262) (lf 1103466581033435156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 693635711844433940) (lf 7181492323) (lf 7181492323)) (lf 3539291)) (node (node (lf 15101075617) (lf 123157516910646) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 1103490771497566246) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947)) (lf 819740903416971292))))))
set_option maxRecDepth 524288 in
private def p31910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6423743f780ce0fda393cfad0e4d1b4e7ea86d28e571e1439547578e5a1d5a366c7d30d9940b60748126a057156c2355029838e0342358c133020102ce35880b29feb017c7fa4fff89de15da376c0d90dd91b16344808e8d7b1ebc35e46af80b602cc02d86af0f861b147ff8126a04f0bbc34150259f3e1a4a342c05b00fa1a147b350239e3e1702810c07f010a110a7c2c2ad1f09407e3ac8470a03b1d0c3a9c7d50ea5406e04182b901a1406616780d0a02f016c80b4fab81663eac094501780da00241f34433810a10ca80ac06505760342809c40908d5403e0dd8079201d400e02d9002a0230bbc34d500f81da0bbc7de500d8072023a805c5af0bf1402618c814106211ace05986b3200f1e143d885f88e031a5c3804f678896016c1d18f66a00b016c7b3c40307d11aae0598f670d55400e004806c8d6b1ad4059500180b604a27ffc2e704a53bf62aa8efc8e833d9c3a04ffd8d2e1d727fdc6ab01653fe62e182329f0f3e1c12547b98fb61ee43074fb18a9e11c27cac05b04ba00f403546f58aaa11c234dc05b0d361e1437a82490022001c7ca469b80b61a6c3648fb08e531ebc3944ff7850e0b4a7fac0ed037201ec19282ef02ba3f8c7f9cfad0da13e6e00b80b31f3619fa382c7850e091d2e396874a8d131a240594ff1842208c2356c6ad01653e7619280b31f3a057277ec0b308e23bf43554fef8076016c06d817b00da1ae635c81089fdb3f2c1c34feb81c60b4a7f4cfbf03c13f9e02d80d5011601b47f2c6970d453f8e076812684cb0c941324fe18a2a11ec29c84fc9eff01947bf4fdf81420aa27eec07b04c93f6e08184cb02a11c7e3ed871e9fb3016c06d81b303c2049c7ebcfad0dc13f563d787029fa71d8c39686a89fa31c143c286a69f9f038c15182d29f7301fc07182a31f713f360ff85769f971f243994fc98576094a7e3c6511f8b19943e387db0fb11be63da86f88d1b1a343b64f7f85763dfa7afcf290abd1de63ed87788e3b3d7c38e47c98f961f227e1c6b301651d9e3ed87668d230e0c348871c9f4f03847d346b98d721f5434a4f81817202fc7c046ff81663e6c37f46fd8fa61bf27e0c2090b5e093a378c7c30de13efe37086978f861a5a7dec05d01663eac0974fbb8fca1c72350c7d50d413bb630786651dda1eda7c5c60f1f161e4a7dcc04f01453ed63ea86fe9f53017c7da46ed836205f4059808d0d131aac3e9869e8d0b1d2c05986890d6919f637686f50cfa1a1434987491f513ede35780b29f533ea403747458f861d127dac20904953ece07686829f6301ac00281269f5f3eac05946838d0602ca7d6c7c30d893eae36287c30d5d1a0e34186b09f5300241f44fa780fe06747c046c18fa61b027d2c05d007a036c7c1c06b01663e0c34946c78f5e1b4a341c6830d8e049a7c8cf910dd93e8e0dc81269f431f4c37646cf8faa1b3a7cfc7d30e813e763678f9b8faa1ab27ccc6dd03c505d604081749f2f02e416946f38d8e1ebc3794f95824e01ac7c9c6c11f231f4c3494f8f8dbe3e363ea86b89f171f943db4239810608e2785c0851e153e2634286f48f4b1f6c3d24f878dea02cc34286b284730b0414042338466007c11c4f85841209227c1c7d30d553e0602680a29eff083c1294f7d80ce0e941f94f7b804200cc11847d78fae19920bbc08102ed1c6e31883cd0a6212aa347c68f0e353de610c821b0c493ce61a885351e713dde3208f7589d63dce316831f0cb11a3634687ce9ee30d447b7c6310cd93db604b84469ed718d43274f6982b606127a3cf470e391a2e3e4868b0e660e0a7b3c67d0eb211b27b2c63b07c6130a7b1c6451ec318b418e86588e5f1cdc1c246918d221cba7afc6910e5e0e127aec38505ea3d6e39787138fca1c4a7acc5330cd93d5e1a68ef09eab0d343168ef09ea714a43364f5183be0e124f4c4d513d13d3e293866c9e9b090417947bb8f76183a3b4c7cb0ed11dde3bb87e50da93d2e32086728e471df43c787229e931f943bb4f478fca1f127a2c0e505a53d0e27e860f0ef61f2c3dd476589861d943b7c7e50edd3d0679e86249e7f0b4416480d09e7b00bc01885949e7714d404b81f903513ce60fb8f37812e06a2779c6131de53cd61a8866c9e670b0413e4f31857e09fa797c53107a610f2796c527085a10f2795c55d1e531f243e5878a9e4f18ac267847709313c96109821106893c8e2318f069e430da41a04f1f810a117c1d684329e3b0d2c1a24f1b817202f42a64f1988c607542a64f17869e19b21f7c06707dd000600480050002113420084b707ce04a43a38f158f5e1b1a789c3f11e2316dc2dd86249e1f19943cb87cb0fb9085610982150c493c36033845f07dd3c2e23084329e1314b42214f07839615323c1c7d30f053c1629684469e0702dc06282009e0318b432086589dff11ac3a08efd8fa61d6277dc66507061f643ed87309df3185477bc5351deb0d4c3364ef386a23bc629a866c9ddf13ec33287771ddb1f943eb4eeb842e09f2774c6270ca21674773c7c70f2b1f6c3ca4ee58c2a3b8e296866c9dc3145427e4edf81fe05ca329c6270c72194a76ec483090a00d276dc65f05ae0d641934ed9842e0afc12d4ed78a2a197429c847b09f53b5676a84d509ae2ae276acab509be2b22769ced314f6137c5474ed389aa135c53f4ed18482097a327c6270c9d) (ReplayFast.packedGroup 6 0x1f62887c5150abd443629284810959442e3b387950b36182c24c5109890212ba883c48107a612ba1e8c3d1096144163df87a90bc1440e1e985a8a20309cc78e50ff8a6e143287ec5850bc943ee30b866ca1ef14a487b50f98f12157287bc16b0a1943d63e7864ea1e71da424d50f1823612ba2c3c5890b0e00d2869c51d21a543be26d84990772111a876c4810a1540661639018a1d70d2c33650cb8a2e432a874c6370c9e439e7e5838483f307e40f480d0a1cb13942b750e3822e12b2870c3330cd9437e26890d4a1bb0d5c1c250db84e6179a86cc273067d435e1b48672a1ab3f1432750d380f201dc868c1df030d433e7f0877b0f92193a866c57d0bc1432e23c8500a19301f422b878ea18f01fc07080d0a18b007411850c38cd610f2860c5270a2142fe1d2841107dd1e062d987a30f0142f621983a71e0942ee0298236a1730fa4812806ea16f010402e80d721661f0c85ac6c10d3d42ce0c1808aa16318bc11b50af8b161792856c52f035942ae01f83ff07d242a6812806ca14f141c76f5073811641cc0f150a5837e0bbc09350a381b2011404750a18d2601ba84fc03d00dd1c362c9870ca10700e48414f8584ba3e121d8c6490ce10ebe1d883af0c493e7603d82af1f393f8e296843c84930bbc7f186f304910e5e1cb866ca13b0af4072839105a5426e29c81e2a13308147ca90979f22092284ac4511d55424e20983f0a1230e4c336508f80721024842508d881a422e03684718d3a1d8c2384f5b9eb60e0a7ccc6c11f3142260e982bd071a0bfc1bf50878a2a1ef2814c063205142167c3806ca1071a7c04647058e0a1a9c3da508183ae0dfa83fc3250376057283ec2a50cd941ee2c585eaa0f30d4c154507781de04e283ac1e3011a41ce35086dea0e30ea41ed506f88c60fda836c46307e941ae2c285eaa0d31aec35150679f1a042a832cfbf03c5418e23183eea0c31a8c046505f85ce0dfa82ec5310959416e0198236a0b3156c0f1505788260fba82ac2a70cd9414e7dd87d6a0a30e941f7504f85ce0c82826cffd08e5412e2068072a09318b4336504782521b0435b5045897a04ba821c78f1f31183e392860ea0831254085503f82f2047281ec025046140ee2d583f6a07314c433650378d2e01ba81ac3a508260f6a816c04f01c20a9c809c19f0145403e2d383da8f6f1dd43db500d81da06c4351869f0d4a3eb436686e3024e05740f082e706460e041bf5005881a40062ad84729ff70e941ed4fef8cca1ce41c243ab8a5a08021d4c3ab075218927f3c06b1f833e4c7d14fa588a211b27c3c6950d420232789c5351dc3067c336430f861e187418b46af80ca1aba3f2c45d0bf11b1603b86c48fc7017c7c347e180ce3c4a342c4530d0919f6030867c8fbf06cc7d2426580f609923eec0dd20251bd622786f48fb70acc80747d580c23f023e9c0eb1fdd1f2e03b8fe68f8706cc81647c1836640023ddc44d20091ed603b900c8f67014c118406f80b601ba035c05b00d501c602d807080db016c036407380b601ca2f0c65b0bc1177e32d85de89ff197427f44fb8cba13ea2cfc6290b3d057603c815c8493017c124408f80ee023a048c0770121099e03d826682bf01e40af416180f205821f4c06107d1022e03b808a883f01f420f43e780c20f9a1f6c06107d90fae03083ea849b017c126424f80be093a125c05f049504be02e812e82530174094412b80ba04aa096c05d0259049e02e8126883b01f420e442180fa1082046c07701191276315849c893718ac24d426980f609a2328c6270ca10c9e32f83268a03197428044fd8cba13f23d8c65d1dc10cb632f832c8657197c19543298cbe0ca232ac6270ca9126631584988b4318a42d0459b8c52166a2cec6290b391ebe3e587ba8f431f2c3d047738f961dca38bc7cb0e2d1e5e3e587968f571f6c3e0470b8fb61c2a36bc7db0dad1a063e186808d771f0c35d478f8fa63fea33dc7d30cf51d463e987aa8e771f4c3a847398e761ce2392c73b0e491c4639d87108df71cec37d46db8e761b6a3c6c78f0f191df63c7877c8eeb1e3c3ba476d8f1e1db23a7c78f0e9d1b663c786d88f531ed43d447a38f6a1e8a3a6c7b50e991e663da87988d0f1f94343479f8fca1e7a396c72d0f651d8e39687628e7f1cb439f47858f0a1ec2374c7850dd11b8e3d786e28cff1f5433f473d8faa1cf2373c7d50dcd19963f186648fb31f8433247c18fb219923dfc7df0cc91ef63ee86648c1f1f0430747b78f7e183a3c0c7bd0c1d1a1e3db860e8a431e0429040178d0e005a340c681002d19fe33f80168cf719ec00b4fe981b6016c7f44f8580be3e127d1c0ed00ba3e8a817c1b1205d3f260328fc89fc319747f04f3181063cc2799c0831e65094e032825284b7019412d425780ca095a12ac06504a909660328258850b020c142427d810609f213fc08304fd0a0604182809dd7020c775428381060a0a256c63109590fc603383f08273018c09c40a380fe028a2d4c62f0b5112c631884b0895718c425544af8c6212ba32cc62d0cb13b7e0408ede82e702040b94171810205c21f9c06707e50fd603383f49e1b0eb47864ed980ca3b62819c6e103c13fa67f4806aa0630a1c118502f80f203ac0bd815c8e1b164401a41a58f6a1c320d1c1a50cd6068a7ebc1bb1fc63f5c0f04fe38376017c1778fe29fab)) (q (ReplayFast.packedGroup 6 0x110a044c0890cb2238c488851b10862124042807f0886149c29a8901102e056c3fe8d871231235e1ab88978c8e19ca447c2270b41222629a83512091196632082250cb213ac444488b87463e6a444c5d5010a01fc016801b0b9e0f6c2204885818200ac129483985ca1892406d13f0abd0a2e278865881130224145888f0fff14b4810428b9bde089441c80891aea2214829880d05161ffc47c428b8c4e030403f80830056020428c815b05ae197c7008d351b720a2c332872506520bbc1298dfe901b1ffc4064885a04220e40448d750a5a144c16b86390c4e197c0428083101a236c29388f908f2056c3fe890b20d617ac48285790be63bb23fec2d70be2360a2b0c76d0931022604485608c0714cc7b845619aea1ff21aec5350885022641c86270cbe1474301808922f622143eb90531e92222c0ad8fe111110226301851d1072189c32f82251bde02242f987ab0f8e0d7432984d511a90d766f782251072180c313851d0cbe02242f987ab0f8e199439282d720a60d74194815b0ca61354473435d86ae414c6f782251072180c1ae854f018602fc04280830a9a19d430c85ea86bb189c28e865f011217cc3eb8f4905ae18e40bc854f06ba414c2b088fd1c523f84478456185ae030c05f8d5906ae11562a6867686bb197c2f987d7010a020446f82630afa2ee4343815b08ea430446b40898c721474313865f010a01fc03a80830102225c3ec87ab0f1a1f1c32784d5011223c483588ec81130b5c28e82631ab238046e98d551d120d741ad808902fa3b1422584550ac1225e042807f010617c448a906b11be14c41e984448c07147441c86270cbe136c30188970c72193c3e387ab0be217cc48acd871229225e26d851d0c4e45ec3d587c70c9e18dc444460389b61474042808320d6189c32f8d3722f6225c3d587c70c9e18cc3018d591a830d5c3394d37810a020c83586270cbe194c3e38e050f55349e6c28d7902fa3452112c225059a20e2665c07f0036020c01582370551213e27084aa844b08944274c8f80fe02042998117035531fe1a8807f01023902450c65309aa2282409c085010617c42f988ad20d622a23ffc52b20411fde3c28fc28ddb36040be8d0e844b37bc6ba8dc7102608943fb83991a6e3502112c02b050e006c1188225050e02040418dfb018200ac129838d22ca352a112c0c10056094c143808500fe01d40418225191e1ffc6e58e691a9e01741c691651cda399c70f8e6b08ae0adc37647ff818201fc041825d18fe31541c691651996327c177817d0ffd323e04180811bfa097464748139b8e37bc6ba80c10056094c14380850106098c1c691650bd2225c4098e471a4e34de29891809a4f01fc0408d271a6d391e2938e289b8f0e646e34e198c5e19b26e3cd751c31352e6e38d4b0ffd38661c98e469b07098c5dc4d778afa16726a0c0831aee35040be81811b0535066bb807f0106344c0bd8d409a9701fc0418d4b02fa3862723c085010219b430a917f0a221ff4434807f0102056c5b28b7f03062ec2714ce291025390629781fb0351371e7238dc705de39028c3c4790935414e04280810a4a414a6bac5351ae9414e24085109aeb0d4403f808103e606a26b6c07f01060aa2693cd7505de35b46db81831a4d37be05f8029027135d603f80811bde35d40c18d309773197c0418081065a2ee482947a9a1620aa2390c7a90e4137c63df87990b3535de03f8083010234cc6f881831aed4616154916d803600ac11b4e2982b623f2702c8390be221e26c3c085010617a26acc65f22d935166ac8e049a6f01fc0408d451a6d0bd631c82f49a8b38a46c381811a89460e38f87149a6f34dc6fa42f585ea193c347c68f0fa14606014801b023945ee04280830be217cc8bd8896a2ff00a400d8631023945f601c806d1fca1ed28bdd06b112545e60f9839aa2ef01fc040852f03ea06a2888c68d093534f60c1817b1a7943ce87987bc9af7444424c4d379af6060c69b4e2982f605f468b4d599ab205f47145175857e085c12a51739f26049a8b8c2bb22d145be2ff860b098545b62f882630fae3eec193421d843a087c312516b9dae135429c87790f12157a8b4c20f04a9459e02f82050cf5424e1d29092a2cb03941cc82d2a2c716bc1f54ec581da3eaa71bc07d08aa1e3a680c5530ab6340271ace350aa2156c71b4e359d8a155471a5161839e0cec0b8515f81ca0724068515d81ca456e0e580d0a2b30ae42f2827ea2af0ae414b9155842209f28a9c1c9228545467158e93229f072415e839106fd453607681b900ba1ab47db8fbd0cfe1bc41f2824ea2973b9c3285149a27603440408344a28f3f1432950a9a1520f9a8a2c03901193f46104808b1fa23f720aec1b901da05728a1c2bd06fd450615e82d29ffb3ff4236513f8f1a1f62820c049208144f62ee85f6a277020c16080d0a27303a40768d0aa26f19fc34a4fab80ba3eaa89ac0e903023fce0dc815d1fe604a2380c7011fb944ce02b91318b4e08da897c057006944b60e680f70271445622f91149f5f06cc7d7812ca257073c19d82c106fd44a619d8f32a24f146c2ae87890f161d9c3e4849b0c02193a892c36705b60cfa891c535014206b2890c57b0b39447e23b84cd0935447629584aaa23703c40b8511989021c6a88bc481095544561d683f0a22718b477a51118eda) (ReplayFast.packedGroup 6 0x32fa735c06700c632140d980e900ca32fc7d58caf856a33e2651c06716a601f403c8cf11926142446f4c9f8142111a62cc31709e91a261fd840308020c5c06480c50d1233ac6698ced18b215342408525029612ba62cc3fb0806100467583f909e9208e1d1841c8d130fe418b868909ea208a46fc0c5004605cc7ab8176912b04740a7488b8a4e031401190c1088606640b84823804e00641fc868907b6170c201840108ca119c18b80651986018c6448e6b11ba1fcc48b88950caa06cc3e7878d1d9d1a26201840108ca119c18b80c9018a018c3188689103a322466d854d221a149433688231116232c46f8c9900f206e444ac065198601646838e6b056a1aca445c0651986018c6448147195a222c67283890641222e1ab82ef1116225c1f1889490470194661806319121924323866f1cd6208c672488b80b20bbc15987ed1f5d1a2625284a70d12100c318846508ce19b4744888b06a6031c05b82d29117129c2528e890c6219b43fc80c5016e0804253802311160d2c0b88ee1054a313a445c0b70032028c062806500c6016401183551dc2313c199833502e6222c6298c4d18aa314462c80e900f60abc0d9902691170194031805900ee01040c18caf193a31f464f8ca30a1203a41578209037e222c6544ee198d2077c4284e898c6219b406280b70046006444e8395069e0d4405181710ff2319e6278c69189605f46334c4f989e31440c08c8c989f060c0bd8c4e8d130fec201863108ca119c06280b700ca018c02c8023003232e46408cd3094e12946368dd11d121ff444e866d069e0d44051817118ae32440208181011a06e43444e8988ce018c6408c6d01d218c4246814f1e0605e47708c570082380604690690215374603b807d18ae10dc66b47fd856a337a18bc3170ffa195c74484eb07f2019c01380191ba2380466a4dd187f2009c00c840307f63742776c88319a93b3e28d855e9d93005400390b89d8b07640a74e898ffa13cc42b4e41807e01b41e1873d0d29223e2f9888e9c3f11dc7b24e01880610242e783db1d2d37466e88cd298df019c63784030812368a637c06718e20fec6374d058b923802441c40308123a5a411c2ef112920760338d0508063b223fec7fd062e019c780831d1c3e209c40e85cf104617544418cf49047037441388290fd2019c032806300b2006401282371c8217544118465080637942e48125105a3a0c123cf950d26091c3c74e6988ee1262720c0671cb6100c7204e1f80ce019400c80251c3e39a42018e830b9e097411b8e5a9cd3019466185c91cd1387e2ea88568ffb3a243fe88c9863e3c023fecf630baa232418b862d018e031405b8067004e00642e787fd080210342038ce707b614c4169866d1e960d2c1bf48c99d8a23226e8c5cf07b536fe1cf90aa9193175418b8e05019203140338065119222f42ad8dbf1ce63a1470f8e229b7f0324062806500c622fc25b8dcd1ba236fc70fc54d028e4432702c06700ca10042068cbe862f387c18e83171d12226c2ea806700ca018c6608dcf1c0a3a0274ece9d1d9d3b162ea8ec51d9f232426788e89d8b175474ec4cd09b222fa744c8291c82399e26988269137226c2e48e6709a6380244dc5c90baa226a734c845048221ca18bc3171cd139b63fa81df1c7539a60328e87003200942e782370b9239a4730825d19fd39a6734882c9cd7019c68385af19e939a60338ec70b5e3b3a733c88d0482241a725c3511e9d220e2e4882307c620b23fec8830b921ff2723c88d120e09044144e418baa208a645c06700c6341464584b719ed38a632086709c3f0c5c7804e05880a12dc45f4e0191de221c1208826825f093c379812e9bfb144c3364dfb86a6448a489c29705a5233e2a6867491970194031837505b60c6244dc8830ffb09044674317899613cc27586571bf619042e485cf119637bc013801907b6226c18b88cf11ba244c1df8cd304ba392a18bc02700320f6c12087fd062d226e0338cd504ba39323fec5af0ff90c5e032806311360c5c44147fd80ce1ff2465c02700320f6c033882710462094416882b07c60efc74b489b80ca018c45f88bd1192233c465863b0c5611dc28d82410af6220c1ba831511360b5432f87b921f137ee0328e769bdf006401282368f6f18ec3db8f649ba70194031836b061d1ea633487a89b971a643a38403202d19f633e824a9b8f06e40dd8f5c9b0b0d2c1a04d83873e0ff41f34d79840a35d615a824a9ab311ac6aad0370eb9353e2df91689a9703941c882010ad6054a69bc6490ce5141e283817697733d5c051491989f2058248ac05d03823f0a485c0e1031a028a480c2ad049d23c627b81790646056c0ba8c9691db099c383872d0be91fde3fb85f491cf439c32a48df832a446a458c0f102ed22b60fc8842915742f478448a982b20ca2453c3492249228e3e387950b35228628c865d05ae056c7a147778eee061a44ec3490cd92216323867091030efc424c57d0b35210e2978572907719241b58674903f10b422248178be6089c14a4813810a020c83d47fd9d3a337c1ff8ea6844b0b34044c089044a22c431388811076204c3ff88a711421ff43e387ab0cb6361c45647fd8a36145444e905311450896044883b1102089400d802b110a172445585cf115208d440f82270482390a044c7ff0112021403f86598a62))) (q (q (ReplayFast.packedGroup 6 0x3816201814b1d5d38068328f949bef334c1fd8cd89b5b019c0a588349b37100c7604d9999ea3af42048ec69b23019c0a58cd49b1f1af44354c7b85de3ada61fcd4b18f61272373c06700ca3a0c7028e80893b396c2068e5888fb1af424e806718e236a46ce840d1b56195c373890d0fe2102406e8c6f00ca365402c8c3f07a623a423e8902987f019c6388c6f00ca36541fc880f18f6363a373c49d00ce31c46d4840d1b5603746378b8f1b5a018c6b780651b2a1af41fc80b7004e00642b585671b1206cc272880f07b6363c3368597007a081412e8f950d2a1a6437386e30452078c0f2828702f20e041aa80a31a3605f41448d7d066a366223ec6370c9e1f1c3e287950ede45bc261859f08fa11fc01e8205226e3e5224ec49d0d7a30fc1ff84031b4a366c2ac8d909b3701946cb8c7b84ba20a261fc3f9093a0ffc61f840508061af405b806500c6009c00c8db31ae2365c6d28db10ad6159c6c580db0366139440783db1b2219b42cb803d040a09747ca86950d321b9c371822903c6079414381790702028c1aa8d1f02fa0a246bf83351b3531ae1a6866c911705f4445420d80ca31ac15a8c7a84170834105868698f3193c63bc6870f891276636849d18d20534477cc77080231d224ec06518d6018c63283f900ce009c00c81d902a2132c63c84f109ca31d463783fb07b6168c63d85af093a237632385c0893b245c46e88ef0976130424e8de78d1a193a63cc4cb00c631940328c790d7a0fe406480c500ce0c5c474854d121a13d41f184c10902149448384af0c8e193c3e38795121317043dbc3b90af2168c2c58903121217bc2cd46bd8a9e119c35e87b718e937963a387451e2a3edc00581288f6f153c3db4833848220ca6b3c57d0bde16723dbc6bd0f6d1d3e3a787ce9a7320540ef88ba9877225c2eb47b788ce0c5c61d87b719fd30ee23387e98296336235ec6bd0fd2052c61d47e98d7a119c01287e9080a34e489386550f9e1f443c687390ac6157428985150a3a359c6a58865222e21726b3c0651946359606d806500c637ac7438e61036600f47f483830566404269cc7e9080a0ffc35e8467062e01940128ec11a72352e2d390ba9a7320cc651ce6104ba3a1a3f4c3170f6e119c0338ec68d7b119c0338da908ce0ffc2028da50d7a0f4c3f48def1b211fa60328d9700c635c418b825d0fd220cc32a87cf1b6a1e3422d82b50fbe158a35ec40507f20ffc6d280651b2e0c5c4078d9104ba1af261fc027003218c431783db171930ee2338d9f187605242338ead062e1eda61dc06302aa0fe418b84f5094e019c23388359d4220761ff8e98901f009c00c900e8d7b20cc8938824893f008c00c81950239119e1fc831700ce1a2424f8cd5081a220c75184671b3a129c27a4467893e019c3448cd5081a3a8c4418ea500c6375c0328e7308ce0fe418b80c5020600ec07486bd0d261a543608f8d214a3a4c0a78d4b02f2042c24684f48d7b019c66a80651ce63e5472685598b4e37ba24fc68900ce018c2ac849f1ade203c6f3449f87f20c5c2338689048a156440e84f5029a119406480c500ce1af46378dad1b12127c252854d09ee20d461f8013000a03b46be85091b4e10743aa87570d2e1aa461d808d1a3530fe0338d89036601946ca80591116346c61d84f7036601940338d9500b21a4c366815f1afa14246d78da7056a432261dc06500ce365400c80251f2a363c459c5a7054608d2445c07700720234351869f0d2e3eb43c7806b047a049a41ac63100ce05e441a8d1b02fa35f42848442906b031405b80230032028c21b90c121d605c235ec3f9062e119c34482450ab2207427a848d029a10240628067004600ec074880f1c7a3afc0d9849f094a20d46b386bd02f205ec70a84370a1605ca35ec06500ce3a1401d80c702161aec35e86e10d3207847ca83811f9e397241ac1831c01203e12283f9062e119c3448559103a13d4318814d0812103406480c50a9a149433684810a4a12bc05b801907a620d4407843701460d2c445480f80ce110c284842d101e20464088df70302351a408c18302f634e2407c815101e204432a857d0bde228a41ac34d1116142421b81a2903b102420683f901920314033806500c6009c00c8c3d103a3af46f28e831b5605442a6803b01d2443429383db0b4e396c7ca86930d2a1b0435090a51d720e3c781866d02f2067c0468d648ab3051c1228409081a1a24232846707f20c5c033806500c60164013801902963af46f28e831c76156461d88350fde33c46518eb907b60e2408b88b303be201261dc0c9018a0914206814b103a153434480670a4e30f4336483580ce052c61f8c3b1d7a20d43e3886f8caa21ea41ac7670f563c9c42e811707a61fe443781df0be621441a788349d1f10ec83e4e89885a1792735c2a505a533c617782b31f5d328e03180671bca06cc0328e83004a165c2d38e5b04ba00f47ca82050d261a5436086e70f8204b4114800b01da0bbc14387df1c263ae415691291d1d091618b82450f6f137c26988f2848b1a240338cf719462d440328cbf16aa018c642846508ce0fe418b80c9018a016467a814b029a31c465380e9036639ac27a854d09ee120429284af195e1a0c7db86ad0d6a0bb43a9872d19f217dc2fc857f048a1edc23e8681083a0104678843718b932be0328067195e) (ReplayFast.packedGroup 6 0x16425f8c9300f21d3c1bf82e70a8232bc67c88af08a2067c34180d918b922be18e88ff102a056c457474f80ce018c64280e916a602dc00c832306962ee462e80410302057408586bb0da112fe0628023097d15d60338063190a031401181bf0372338464984bf831e0ccc0b843bb80ce2d4c77140ab841a019c66a820b09ca0534055424780ce018c64281b301d2019465f80c7018a016412381e30dc21b7c7d686cf0f8642941738ce107120dfc1918333205e324a123c067048d02ae0338ca70a5a02ac2b9424783060eec62e40ab80ce2d4c296866d00c632140d98cf30a9e03a40328cbf07f2016425f8ce7088e091c1dd80ab040a37bc65943bb818a02dc0338023003205e40bd8d91014502ae02480df03c61b8437286bb0ec6042c23783bb01561a0225fc0df00ce018c64281b3101e32cc02384b918ba060c83a44b980ce2d4c36242478a5a03240138447087a091c2d485850a8210ca123c019004a4154118423f8c3e12ba105c06719aa018c642824719ea195c0338cf3041a33540318c85048e33d40a68ca70e9e155422784b9097e037c0d980e900ca32fc5aa8b51121a15d4024864f0f8a082c3f8805918e6240c2e189071c8e20a4173823f0d0531ce1de846f0ec6005a3a7c06700c632141238cf5041a040c1fc80c9018a33dc18b84670a9a13d448684810a4a18dc25783b90aeb193c3a7840e848f12d426984d7062e2432106c247041a019c2ba8df719a915d610682470ae931c60338c6d994a32ac1fd8ca68aeb31b42ba4c6f87f6330262dcc5f07f6316a634c06319060fec643457598de31d224fc535095d091e2ba8409048e127c0338ea1029636a22bac067041a091c74b849f0296368a23ec7cd0ca9091e201820d00ce20d424f820d07fe100c0a58da4841b091c24f814b041a11f46388459048e0fe435e849f00c631d46b881c10aea347c632c43b0d8b031c05b909120fa0b4a2bac3f90d7a00e406a8575212201946cb80c7016e016416982871b6a0ad4362457580ca365c0318d71018a016401185350a4e05340b98d8b0aea35fa106cc710806091c24f847d08b23244106806318ca070402c814d18d2037c23787591c6e1e3c6398077086e312a648c49f048e31c4201847d0aaa05346344c71848e127c23e8067192236a46388555029a3622682c4a50cd931c60338c711a96018c6b781c1089e037402c8d051c09363e3b1846e9a9701940338d95056a36ba682c06700ee01f468d84371b4d32461238c6d8296127a61fc2631db523de3468654911703140118177069a05ca2bac0db0ae9091e24f8067048e129c6368d9d0806367a123c49f08fa0fe4032806300b223dc22c888b1b3e33646ec8e77038212f440781491c9e38b401e825d01b601ac3498f9f0d8204b43e0800b0026091c1f6488b88fa23dc445849f0a6e100c6368149194215542b980631a02320247bc49f08fa019c6ce8ea1029238ac2aa806719aa3ae4715488b87f21af424f847d00ce14b4293843511be30fc4458d9d1d423a7c70384f9029223dc2aa8e2a987f1af429388df086a14b466c8c6d19ae324427c814911ee1554650488b8032127c25285350046100c08e8d9e8fd30f8c74147b38c6e193a2bac0ed1115127e3d9847d0a6e019c0128e850fd215d40a38d05093e1b9c6a58ec71c7610242aa8c3f1d79352e1fc806700c63a74205840d1d76378c25484b511a1341629b8575028e0fe46828e9d080a100425983fd11a212a46744d0580ca018c0128d8f07fe100c7608e871bd6352c25e8e6104ba209a2bac1470ae923be5ad866c904323cc18e8d048f671ecc3f4c0670fd220846d5840d1b51208620284031b611fa603388ef18e11ece23e8537004a1fa4742856f0f66051c410849f1b1e12cc20088e90aa632aa410c06500c6208420284031bd6328c25e882690430e4c06380b700ce1b9c24e825d05a6209c410882906a6134c7364e8580ce3a147a18405201f100c7564f439d463b862068ea08fd30fe4033866d0d7a1fa475f840307fe10147604ebf987210246184d8f80c632b467f8c890aaa340625e88e8893f14dc0338063194e33d46808c85096a23a223ecd8f0a5a3d0c7708405080611f46c7849f1d7e3ab27d4c2090fc53dc635e8c349dc311f46c7849f1e86019c7b8840d1dc23a827b8c0671dc23a8a7b1c2ad1f511ece15087b29ebb097484c4f43893e363c23e8e851dc314b475fc1470aed3a160338cd519b6100466c4d91992633261a581708fd3019c5ad8b5307fa2d3a35ec027003218c431783da893f127c23e86bd0296337235ec47d1b1e127c6c886bd018e02dc032856b0ace1fa40a58cb9169632843368e85055a0acc6648cd105320e2c1694e8587f6334c6e880df00c6320472ec1b3089a0164702c78f1fa91fa623e849f0fd1364624f8d9108f936b628b9186893f11f424f8409077236b224fcd8f08fa1af41fc806700ca018c02c8027003238142b585671cba036c0a584e51d0a0f6c317866d093e3ae47508dd91c1239dc03c80ed101e393c01e82051f2a1a4c360867b07ba1f0275cc01907f2036c033806500c6008c2018dd71ce606cc4078e4d1f2a1a64371903f03c53a164418e989caf036c03280631bc239fc72b81b31c013976033814b1c7b38b42018e2a9c2b38c42018e329c0b019c702814b1d49)) (q (ReplayFast.packedGroup 6 0xd7c1cc8067018e0eac336916505420534373849d04ba20621d5c0c5016e14d41d5435f8d7a3afa123c091041a019c1238e2b06be019c5eb86c5087614ea1afc0670076351c06a835f20c20d7c0338d4701aa018c6e180e900ca388c01d83f90d2e1aec7ca810b1c361234407853b9c62102471c435f80ce351c06a80631b8603a40328e23018e031405b802302f220440b883230da238bc0df82b305de429480886c904ba1cac70d835f07020b4c14382970a76389a368c023018a05c419180c7016e019c1c691611c4e3fdc29dc06500ce388c10482ad01aa1c147ee4247992614ec1068103018e02dc123838d0da115d62a78574848f0fe410680910e021f9c20482470a7622bc44580e9100e0e043ba48af80ce01945ff8ef09117019c0318ba91de1201e06d803b00ce06cc7ec81e11fd20bbc370825d1d6a1aec72a810b091a203a3f3c53b0e020244106806700ca018c7508e811bc603a43ba8381071a31ec7ec47758206031c05b86d19bf60b4a29dc701048e024410680db02060fe4033806500c61f9c0a7815111161dd47408de31c221b440ae83230a760e041c68fd71d6d14ee03180671bc60194740803b018e031402c88070d2614ec36082b319221f0a403c06300ce378c0328e8101b6031c06280b71f2a396416982a322ae0a1c6b18e8d01163fd48068eb68da303a401d86d10d7604223bac4cb0fce024410680db007601642048cbf0a9e139427887751006201440a81b7089e11dc31b81e30c9e1b8436e87c70f8a1a5c7d6878f0ece1dbc0358499098e145c3e18807047a240a445c7e70122083406d83f9018a016401181731116240c4578cbf0a9e1dd40db844f208522be062802302e6019c1598c2922c222ba614c06718523d3a445c023018a05c419187e700ce0194740888b05660ab475b91611d19222e03180671bc6019474080db00760064012853b1f2a3964118828705460a5c6b18fd11d1914ee0d980e901b600ec02c86930d2a1a64360878f1f1a1b8c3e0810b03c612342a7853b18b11c06048820d01b6031405b806700ca008c00c8179030605ec4458e811ac638440518171050e0c8c7dc829b1cb23a347ca8205055a1c0262ec43b0cd9240e03380650a4e2ffc336488b841a03140bc80230122102444581730306091c033890316e63d3a5e1c5270885240e12380911206031401181730a4e019c21b8ebf0cd9240e062802302e6149c1fc843d0d7a19b2445c17b00ce2f0c4088e0718ca383a123c20d00ce19a433582470ae6240c0bd888b10221b147034903848e19ac2bb85730a6e320c3ba488b911631cc2848f088eeb132c27284f11006201440a84770c6e130c3ba90f4848f0244106803b1926240c6578087030631746428575194a0a841234caf9926240c106810300ce32bc0d188111ac632fe2ba880a995f19ac33490910e9d329606d803b018e0314033806500c63a046f18e111cb206cc0bd825d1fd21fd47f38381069a0b9c177837f1d6d324e106810300c6053a481c0c50046320c0b8834b1205320e06380b706a6320a648d05f1d6d32160d980db018e02dc839880b050e320e1a882d298bb083403380631bae378c695857518b931ce06280b7004600640cc8cc9014531760c1880b06a6240a5aacfad01d21f0c11d868096a3413c85b49038cd619a405548af856a0ab4748474f818e02dc735446580ce006401290b117d1091e00c903c8157031c05b909105a50246033820d19aa02ac0488ca708ca33cc2a7806716a6037c1238ee288cb019c0318c85041a33540558091194e06cc07481291f5a1b8467980df0aea078c0bc818308ca31722bac55508cd119603380b70032028c14384650aea3332232c0df00ce018c64281b301d204a47d686e10d863ed40328cbf018a008c03d82ad04123eac7ee84650646078c0b8817b192515d605b80190536028a14fc183053d12e605b8019053a028a1ddc07b041219fa1b2c041053f035c046409180ce02440a68cf48123031405b829f09b213741dd8365012214b4100831f12190d960318fda8123019c5a9866d00ce018c64280e900ca32fc0628023072a15d409486c90e5602446498171097e0c8c67082b305de0d92048c06700c6321407481290d861a8400c80b70122317415280a28123010489a818101220c8c143835487770fe414f84d90a6a0eec25c806718ba040c65381ad01ae091a25cc1f51d390eee29a84b8853f019c03184cb02060314011820b053e31741dd8c9302e606340a843bb80ce040c105829f18ba2d4c05b80190776028c402874f11ca056c875889e8e9f019c21d8cf3080e339a1ddc06700c60a7c62e84cb020605440338b531e250a7e0338063190a03a414f8c930372411c481429f8082019c0318c8501d2031c062802302e605e408586b70d761b043518129014e06cc0458ca7050e4592105c4cb221a2342055c20d00ce018c64280e900ca32fc66a8b53018a02dc0118019041633cc0558cf5096a135c2678cf70a5a15dc1dd874f19c242943618f8d115e0a7c649888b02e214241a58bb91e110a7e0338063190a03a40328cbf214a1b0c7c688af1f6a0acc05b80191206317481680a3053e32cc1438ccd040a0992481c0410302042a457c06700c632140748179033e042c0208c5c8e9f15d41ca806700c6321407480c7018a) (q (ReplayFast.packedGroup 6 0x33b2122c2b50b5e116c1cf804916aa1eb42fc423b80ca31bc65e408b8122100c1ff820d031e011c0a683f9048a0bc412586c507fe100c25c808b0ab23582045c40307fe019404585591cfd022e0c1807701b600ec02c8019004a0eac035823b0d861a84818808a847706cc06d803b01d21f0c3e0823d04760f741f08f9a897303a425c80db080601946a98d4d04ba3e5434986c11f421f041f18d791ad512e632b83f907fe100c122866d072602ac1efc28716a10eae0c1803b01d21ae2125c3f907fe100c122803b01d2019c03280591c2a38943628d4900ee03542ac8e1d040a092c7ca83dd226d092e102825d00ee03547ca86930d823e848b3812907be02b412542f1841a0244023818f05e2063c02383f90cae14c427a42f18a5a13942a783f907fe100c122814d05e212e4719866d07561d3c6f78d610306395a25cc3f9004e0064233c3db0757170c1cac86107c621ca178d091048b1af4619420b891618920c7c20d008e024408183f900c6063c20283ff08063dc4105852d02a207d406380c500ca008c362866d22ca35a41a582a102e2328c70b81810fe9082e048820b097a2182105c091041609141fc818f080a0ffc7b8820d0806011c0818063062e05440ec85630f221ce41788399075619b2178c1d9072a0e1c45d4245921a340418b420b8122063c201840507fe3b040328e87041a040c1fc80c9018a082c25e84c11d9a193c2a687cf0fa244343c68739101e398412e882900ca3a1c730825d0ac6157428e8d64841708340c78091080600ec20280e90206018c474865502a21f3c0ec878d0ac615941af851b0a3a419c361418f812201940c78401096e330410588e909be011c47488f3063a226c733420b8122063c2008065198212dc02388210122063c200852d041a12dc08184dd0416040c06280b700c6008c00c88d111ca05440fa84ad100a05cc4788c97113e44d462f80a306963b920c7c20d0206018c0c78150832314b42bb418f808e02441068cff07f61134675853b031e14b40c882f108ce06fc1228ce488cf03a402c868300ee01f4630843719f90bc65ad80d90d8a3182122c18f0a5a06e464c84bf11dd0646023839900ca330c06380c505ce0bbc672837f031e14b40238399018e02dc169834b11dd063e02380910a7608340748cff089a0e6406480c7018a02dc02c820102f20bc425c8ce508ce063c173837f064606440598fab0d8e12f4645815d1e0e05ac64c4191808e33fc0c781c1024a0914474418f808e024467f820d01d211341cc8467018a02dc10082f1031e14ec5ad80590d0606e464c81910cd914ee0328cc3056a341a233cb5b08cd12e606280b7073208041788b5b00ca330c02c82b305de06fc341846781b231841d586c485e301dc03c8c61031a3262123c61b0c460c620c7c179089a019466180e9018e031402c8025033e063c1a9834d18c2326413e8077008203640dc8ccf055a08247ce914d20be3392023c091041a0064012824719b20fec66982f10082011c62b88b319610bc625c824707f208340318c8101d23a1466c8091089a0fec66982f1038212f423386c31f1a324c0328cb900b214ec4078cb1040a19fc1d18cd7086e315c06c87fd1f5514ee0318c8101d2019465c80c5016e1234085817909ca08041c8830f19a20bbc44344b9848e024466c83fb1ba2334a178cc93048e024466c83fb19a63a1426580651972019c0318cdd0ad61a24178888d061e19bc66f83150b5e18842e0890685e30c5c4868cdd00c632040328cb900ce0bbc1788cd10c9e1f1c337879519be16bc484890688cf324c123809119b20fec6698e85099608340318c8101d2019465c8067214a33441af8cdd0ad61a2418b890d0cde337c2d789070b8218843db83150f3222343e682f10c9d0eee020807701d206cc14f80d70d461a7c7d686810f1e090c0934247848e036c06a8091080602dc0338019106a30846ae8e3d087619b41529012848f0244201806700ca091c41a8e771f2a156472742478d261b0434a809108060834031824719263a146ec80e90776119c2b5835f1d5d119e106809108060fe435e86a1007603140118435086e3574046817903023c0c2338e0887770834048840300c6376407480651cee3a1434a8f8d0d2600ec1fc80591d5201f41d191670776393c745880f091a129408581790972110a24ec06302a50d7e0e084bd0251091e04883ff08063a62048c06701220d7c12388831d41119e44e8170848f019c1af809100ca39cc00c80251d42037412386931f2a44c4726424786be0244106806300ce375c0748247093a3a8406e84670ad63a940e0844f0a760d5c2b68c1d03b202dc00c86c10d9a049c1739151064619b425f834d0696381c051815d0302356a233c35f0122083403180671bae03a41fc8247093a3a8406e84671d4a0704227853b183a031c06280b7072208040bc86d1024e0b9c1bf834d1a0a009c00c83db0dcf173c27a46d181220d7c03383f9041a00ec0318dd71d42037407480651ce61b0c78a8f8d0d32042c7ca848d101e393229dc06300ce375c0328e7300b20c3c74982b305de1fb4341446786be019c12380631bae127475084cb00ca39cc29b831708ce243429d835705de0c3c446453b80ce0764749839111ce22d224ec20d00c60d7c081815286bf091c04883f900ce) (ReplayFast.packedGroup 6 0x28ac53a8a0511462d560ef8b51a1ce194a48cc22f0b5124260ff8572920f189c3158a4a92070714068490187ae111a474c05d1f5d232e00b8856917b005c45e418583be0612459c8b311d2232a478c4d9099a28c2477c217057e0a12474c0bb01720a14017817091cb190433a48df81e2047246cc32102a5232e21285270532232a468c1c5040122ce293834b067622ca465c085119622ce459866c91970b048b081cf0046034245dc65b0bde15f488248b59f8a1952459c6110ce92236265888d0aa2156c71a84951b1922364468ec30aa638ca457ca2b0bde289a452c65f0cb62862451c4db099a295a44fc3211845226e26c84db1479223624a8db30aa6362a445c4d521a9220606e8d58909f075409c410d8092043225cc0dd0971092e06d824a906b03746e5482d81b6078a124c2b304911a1606e86848cfb039433e45078c6e141a415c1bd123120a62f78880903f149c40f482588b6458a410c0d90119203e15e915e901703b47f94807808242ca3fec0d9211d099615782648deb037c37a47d585621f523e5c0390f951fd6295884e8f5b14a43d6468184321a0211ac05704690eae22583aa8fe707441ef429f80820a7a3f8c535193d1fbe28d911e8f8701743e147b581aa1ed22dcc3491e4112fe0e884be841b16e410647e783a2429a3dbc2bf1dd5158e2d785628f5b05ac287477588c642fa3a7c61d067d1cae270856e8e0b07ec4214701841e094a36ec2db06211b461b58d368d8b089c2f99120821b125408646bd805e007411b46b985760962344c0e120251a0617c82568cfb0e641004575841e095a2b6cf9300d9159e83b81568ac73b2433e45598412240229dc0530239141e2688477098d12fe07f8506897310348154235852e169c1088234894b1204286446783a2446a1f0c5191ed10f762c7803487570e8420e4365842e3cc2125c1b91f323e8a121c3b106fd08f62c8842b0bc908ee48d8921044e24e2106c6190c26187c7bc81e5857609520c7c051014502ae31a857b11461942048c09111b21354468409189b6134447440478b5e35d200bc0630122005c02380ab080a100c6f540ab80c632242008c86808f018c00b8047012202ac0c7814d18f9063e2018063029a3712055c0ab002e024410683f9047600ec1ff8403048608f433683f90486149c46f853107f20194031818f1b9e34b46de8435101e01dc14f80eb1bd207946e4423d847a10ec0c7423d87f20ffc121866c8477083400b8063047631340c181d9015608f40818245197e321a122c535035908ee00b8063167a02ac0488c5d031d02ae023823d029a018c00b8091041a08ec63e8c87002e011c10685750cd619a403186c5015631341a98183101508ee0a6866b0cd2018c032803b0806063c6e785591b92371406d823a8487018c35e8ba6847b005c048818f07f2009c00c84e508cd08ee7ca86950d420a7c3628d2c831f018c63483ff08063782054c531095d022e28b84790931005e0c7820d01d2011c04883f900ca0534045823b0d7a0d94122801700ee021c02080d9015214b42528527101e237c29a8c4f197e023464e8ca91936079634f83a322cd02a61b28017010e110a00bc047011608ec1fc86bd00ca005c6328c52802f011c0c7808b047605341d583f90476063c125820d0122011c0458365048a14b4221854f0d7a005c054807d00f23254639866c8153037c72e401781220834074818f0996011c045823b048a113412584f109ca07941ee80df0366153c02c80a907c21b2c37287c303c608f41218017020e20921f0c09101be153c2268d8e83cb037c0d9854f00b21fbc47981291f5a33c437081e507771a2c32a43ab87f21af41d5424b808e063c045823b07f21af40a6824b07573194628424b841a0244023818f011608ec122857511d20f8c25e84c101220834023818f011608ec12284cb0aea0c5c486864f0fa21ce43e3871f120e08340488047031e022c11d82450aea1fc406f81b3089a03a402c824b0c8e0eac0f18d8f0dc90eae15682b302f60cac45288cb111a08f4414424b81be06cc226824b0d0607941778382848b0534032805907563304655804100ee03a40d980d7048a0a7a1d5c3f90d7a319462f436587f2063c11d86bd0116011c0a6820d01d202440328059086a10dc1f084b90756330465581b30306035c1b282458d461a847d68245025202c41ee83ba875708341fc823b0d7a022c0c78047029a03640209091018e031405b80230cae19b4169828706a60d2c047832102e21a8c1738fad216e0eaa25cc08b031e011c0a6809100ca016462f8c5118a6113406f85750366381415a8c6287c3424406380b700f601dc62a866d05320b4a1efc50902e50eae7d18c8c85e308c42d442458d860914356424b8dc21b747d6878f048b0f84094423b8116063c023814d012208346388657047619a433583930e9e02ac1ef8c5a847702440458047031e0bc422d823b0b5e053463881b3048a33a45a780df0aea19b4125852d0fe1092e15a80590d650916048808b008e063c178823b029a31c41fd8b590cda092c2e183ab048a20ac1df853110490eae03b807d18be10e467d4245841a024402c824485e3340c1fd8cee84970244045820d008e063c11d814d18e206cc074805908b616bc15a87f3105a091467480df0aea3eac48384bd0ace))))) (q (q (q (ReplayFast.packedGroup 6 0x26fa6e1c5150cba17cc3eb8f491dae29526b1c423161a36a4298863121d6358a0c2c51d030932566e18423192a32a26e7c47b09f532a631885311b9e10cc1d98ca8992b370c21186310902149428686411929373e44e90eb19f9372e3228dc989d63d826e1c4231aba108c298863121d6370c5348b0d0cb627042f884231b52298428a841b1ac632943eb8f491dae295a6e2c64b1657163c3124977809a038c051497392e62cac28c897692e7145428e89729b87189c586865b084618c42988da91aba3d5c8758d631b56351c3d587c70ce218cc3284dbd86ca0cfa6dac6311ead368e30f861b1b4536ce298809d193536c61a28341058209fa6d7ced714a136ae6d589370a3229626d5c5150a3a24d26d4c6310a6222726d3c4df15c936962988117095d368e12885c09b3f189c86a4d9d83be316a6cbc621067d365626586549abb14c48724d539dce193a65fc6490c4932568708674990b135c5274b0d884614946a9472f8db21cba456c4e909592236292848100ae014c257442399da2234456862d1eae357452089310a32108c67e8c84915b33b44564961961a145428c8960961b2c3428e895e8d171a2c3284c6985b60d1a630c5ef22962122594c47b161522b64468a4b143e22b44468885148e340c3e887390cee0d5c2968c950ae522b64468a4b1aba290420d8a43110a291c68187c70ef23b5c51f488d9aba33b465f8e29111a33b4456852d0ae615bc0ec84cb0cee29d46348a2a915b357444288b3111a318459488ac9b2317cc3d54d758c3a0d1a456ca5f14da26fc53a8a71140a19742f98d04911b33b46ae888d0a5a31844564561877e15844244d2d877e20a42b0c5610f3522366ae888d19da32fe6308d62911b38a44464c8588660e9c0198c85010a19dc338837706f21874308827f01a23d5c65f834501c619ac223496b8a3e25aa446c88d19db0da433b488d9aea2232457c5351ed922366ae8433074e00840188d6918c222cc4428c85010a19c43088f57115e04746968921126e22346764d7599fa31861a58d7518c1363e78788489b1b094c2e048ad8ae633f44564b298a2e146c5944d7b89b20efc24c496b8a2e146c4b54d758a2614d4211490b8a5a43aa456cc85010a10cc85e802101c21a245dc890b0146185c1a288ad068135c62f887d89adf11e46834d6b844e3ba26b4c5170a3629626b2c52d0add358e1788cfd086516c61f184d70b6105b60b683790a1a358630d86749abb149c6a945b18c9e1f343d185b09ab715ec31a8ee89aa719dc338861b0c2243842864d4d844e26326a3c5ef0be226ea696c80f0ced33b62f8865b0c561eac3de87c70f2e33b45378a730d8a263a676c65319d922be32d851f0c5634b45168a25115e28a426d87ab0f8e3daa696c51f1a5a18ac32d851f0be21eac3e387311a8e29a46a5c1df070d351e32886550c6a34c626d8a649a5b196c4e089bb137a26ac2f78d04992332445894d2b89a213745714d078c5635ea644c0971911341631e86291f8d340e31a86508ae307fc2b84d0189a2136c58f42f1806600841784cfd819e33ee05e82d299f30d340b5850d19ef18543364cf586920b6c1b3834085e30ed41d382f099df077c7f74ced9ed6280a66bc4d1149d330e27a8e7898c70d5c1c148b386ea10e6324867488470d2c4598cd7059a33d4631852d08720aa41178cc3084603346768cef03a610cc018811d0b9e314a211c8b30696335c1668cf518c614b421c82a9045e330c11682cf190a021480c8201084600d42e782e31e3a237c07b837518a5330e19f834305b60b8c66188df02e6173c0e68c5299eb22cc66b834b18c610e415486bd06961d3c1bc81730ce218741a2474f8e9e19d2678c5ef0f5533be0e281c9068533b616d8373067d339632d857d0bde3386787859c99bb053418a4cd78a4e318a668c6110ce1333e03c807710ea45d42d78d30997f02e465f4ccd817a10ca664c55f1e52193a661c1c5040232fe0b980bd006210ca654c3a7195132f629883d521e132be1a79048995313ac2554ca58c4e18a45374ca386b22d4264fc5310c6243aa64ec4e90e35326e1ea8446993318dc44548bb89b622ec32a4c97805e05da1e7c3cf0fe132160138c84992b07641c248b391660d4c29a8c6099273fb43274c9189aa2c12646c5ef2199322e0f380d0991307c40d44c85819210ca641c62f1ded31ce1da8432917714d43e3876721dd22ce45988bb18e531f632d857f0c6a1ee462b4c7b8a5a2422639c67705820a140198433019a0b341214c718cea19245024c6f86360c42574c4d109ba2ba2634c35706ea2d445024c5d89a2295262bc7c70ca122ee459841b059a318c2968435052e38a445d4bff89aa137c56a48bb84c219c444286770c3219248ba83570b520c844838bff18ba22ec62b8935123624cc49d89290a72090473d4c6591e2133c5274c6386963186628867098bf442c3e348bb9176289a62ec93718ae289262dc3871f96194262cc5ef15991e1e7a4878698af22ec52d8a6314de29440ef916a98ab008411b4c538642053a628c6110cd922ce62888b2915b0b0445645678ace0552628cc530a4e3142629c085084a314c0b28c55050a0b0433b4c55804a4062629c52702d6314677c850c989f0efc79348b39166149c2868c4d8c3619c2614c057088d2ffe533893d1492) (ReplayFast.packedGroup 6 0x15ca7a1c1df0a3a157a798c5e70f6e1702795c07f010a11126b1c5171ac53ca636786949e4f0d440fd90ac9e43132c5744f1384c60a42559cab309a2137455a4d2b83b234aa778c3cb090612ba64bcc9704f93ae60428eb89dd7075c1a04ee78a361592772c0b501820b4a766c2b905013b2615c85e69d8f0ae413e4ec384c60c9a410c0cb1f2d011602288209d83073c0bb4ebd805e431275cc3a7006922f631186211179066e0cd866c9d6f0c440a283189d5f0b0c12a4e9f831a064c0ab4e9186320c8271ec4290879328671e8ca082cb05942864e6d8b5e36fa4d4c5af1351398e3258e490c49397e0ec838693a3275c26d89d09c930b7472449ed93be27b426c89e69caf07540aa4c7d8c4e31f2724c2df0069382673c8e5104ba336a6f5c8f1147e134c5174d6b835a06ac0f38176826b04d40a8435d81420d72172c2e50751322e07980f50c4907c60f88c8a98d714d42224b09804e132c4458ae98a5e35c2211c4231e112b7e5748adf09ae2c22559cab309ae2b02591c3bf1b1d279613089e4958f05ac28849e588361782013c0270c621b72461ce491cbe177473148bd876e0b8236ec88b0b1b14bc635402793ca009a21fc1f50a6e210a013c0271d3e10fc461858d14be197428b89bf0c5217cc8a38a048b1b10fc75a8e9f069a2c8c314865b0bde1b7428b858d11151b764db89fd0c7235ac4c3458d8b1a22f221fc88b069a14bc6f5864906ea1b740fa843e91870d345918e9f1d6a222c42e88bd9eae18447548e088f5b11e423b8ac6804f279401345cd9cae1f5a14ace910529108e23090bc876b13c47b942e3869a2c8c445816b1b623cec01280d1084a14fc3d640278846009c171851714950b8e74f8a60804f3a7c44582e3069a2c8c31686411cda3abc31283b5004a009c2ca85cd1186145c45e43b58c5a19043398377076a189275ac34d06f2058c1a04e098ce215140688097115510fe0a28576876b058c3168e9f069a2c8c44583b5087e38242ca801f07b63ad2704c52f09da35c60fa857698e7151433b4b2983ea3ffa211ceb7111618a42978c7313e2292c53a89c1165235c43be8d630772108a639c88b069a14bc824443f9116058c1a6858f1c120274338854503f231cc1228055087d2ca623c8b28876b0ea41da843e9d6f3a7c445834d0a5e41245304eb5887e38742194eaf82c6186c245802707520ecc21f8ea986ee19ca21fc52f087e063404b88430a8a034264cc62719313a9622882b1016516368a3884487bb16341ee4e6b879a10f26ecc3b91bb138d631c8d6a9b7b0f1c2574d778ec61b926b5c57d0bde35aa445cdb5111532262f78d76965f13547354423884610f429b8b13883613ea385c70b0e6127c62f985ef13e1279630b8f569117222c6e889e513d632245898b330be2196c3138e9f164e145c7198b1e93cb222c6e889bb191237444458a45069a3a7c5368b2f09b6146c31385f11b7a0dd43248d6f02b238cc86a860113ca2c6a6dec6270a3617c426d9147140132264458dd11eaa29ba598cfd308d527966b8877d1c6213f223ec79908f9222e4458a43166218a41a68a67149e196c2f789e51ade05ac6b48e3293cb222c5218a4f08ee2cc4268863714ce15f42f7865b0c5227fc32991470f8e35a44f287b896633d54534488b911617cc2f789be9117222c5988b151c2e3a7c70d84db0a3636f2598c88b1eaa0d3474f8b310a3618a44e08a5714c2228c53a8d710a721db43be880d0f621fbc0ec81590a6a38d24f2c2d51911222e7aa8a4b13ca3a7c58a8e8d11153a7e7ab8617191127962f985ef13c9222e314888a991305ac6444d778c9e3b9c6bb4dbd8c52435240bc087102d1b7616d8dbd0db90b8e1a6802f05c53a7604e8244911f223c4c64e998af61ee274bc11709d612b26c7c65b1b1d3a46388879c9d1b146c28a8a409d1713641df808a965f197432d8b2e8b6709042d94e87879a3782644c5351d0e0d345918db1068a0d0401282c106f232240684e878a9210942874e8588c215322b0c4d90ac139b66d88345005e39b2740cf490f2539fe1d783f69cdb00cc245821c99cb18a46724d718cb635c2735c637219d399e29b8e289cbb033c22a4e579e9213f272ac53706ae2392723c02f0066122a445ca4913f228fc32d888a9bef0da46fb4e358206069a719c63721bd38c629b86749c5f18743394e2d8a6e2212695c15903452ffe795864e8f6311e43d84b1586ea34da585c6011a0d230e00b88c295c3197432d8b10920314d404e890095b31924190489b95b2226c5ff8ae096070b8419f4ad995b234ac5854ad996062c5426b8ad8964702040158db096172be42678b228847108c21e4ae19616134c5704e2789aa28c2711c4d5149938762308e289c37197432d8a5e9c2f18e4708c63713f522d631388b49c1f020404183429c130d34170803505c7059c6d842e185c20b8c01a4e07810201fc0d54df78682187486b4b318cba196c5984def857209fa547c6370c722a3a6f5c2db06ea19246de83189bd3033c2a6410b82163e3c0f14de380ba3eca6f0c533022e13a42584dd988ea12aa6e8c62f1ead222e31c888a846308541184dc382b214026b7c2db06ea0d026b1c65d1add357626187730ef532a602680a2961b108c6ae8b0d192a108c318841b0a6232a46b18a5f14ce29b46528dc321d6)) (q (ReplayFast.packedGroup 6 0x41f6041808106920d0a83dc2990bcd41de299907586a23862839c53107a608fa595c647165541ae01884871bab43046ea850aa0d3354c42449198106021483543d987b22462833c589045a440a832c51d0f55410e31790429fcb3f943da506188062fa282fc4270bc9416e316863103fe13d282ccbab17522e9c06e8dbe820f041c823c62d0c62416451f503f839219d2815c5091e0d3a46333844691b3184430b862d101e0e6480a8e90849b081412e824c88d311342364107a08e07fc26581030c5a40ac46c82e72056411c0fa862d0c6228fc52b8933092a137408381051462153c2348b4f174e04ac78a869900da03746194469882611a481f8ba9187204ac06e856ca07f416c5d5812b0d963c543a5869904fa01b462180d5086e2dd2234cb5316b22cf4226812b0d961d8c234502ba08e07d42a7862d028240fc52b8933092a13740838a31169640ac60e8c2120b7113406e908aa0b3228c527504f9312298c11389b8a08f40fc26586670c5a228c2bb8a4ea08b015c82d83daa0870a8c119503f8c6228fa81ec6670aed40de3188a42a063075c89d502f881610346195025a04a01c2815c4131835409e06e8d909b1f17bc6c74f738c723dca048c09111e5405e31786311ff5404e0fe8576a023098c19645b38c7a16ca7fbc3691e953d6631883531eb13fd61138d6687670ecc282843288cf4304233850a996b32d42028e589fe714c41e984aa9fdb11848574eeb83a23baa7f4c5270a150bde12082f69fc318c4292866c821703a40d9810a905320a426e8d528ecb39a423b87649fb709cc1a1833f0c4203f43f985ea9faf162c2f34d359fb63f5c69a4fdd8cd2199c0d34fdb830634d22b1c45b0ac53f6631e82411f311a4676d83590d21362629884b09afb18ac28f87aa9a87346c6c4817d1af934d66a1817b1a693f5e0c08df29f97089c53746e99402089c4d546a78dd21a9a7d7c03d00d93dbe07681289e6714ac7b74f2986a206a20f0c1b303c13c0e10e8f329d9f0e2c3364dbb836a36ea741c03900d938c60ec8d838a56360a194c2d7065137560e881709b0713942bb4d3380f601e469942e5806600c41724d3982fa010c0464cc79ce60bbc7494cc581be416215fc217057e094a1d6c45f075a0fda65dc4012055302622e85fa976f10b48604b478a461504286453f8a7e15ba56cc539221d1a3634687b2922f112c236472b8a561caa47fc531088d1c8e16b851d21a20d6436a8fbb065113f639184fc84d709e4135888a917f07140b848a99ef2095a44cc03b01d605ec06d815f1e5201b2340c68107ee39fc019830304ad215e22684b71b0509f622983a307cd087e140827d043e17922a9c553036e20b2425c0f70fe520ce0e090448ff30a7c85a87c28abf16142f344a58a4a12921cac1d9072238c42af431784ba3eba091c0db0f8600ec2b640c7879a106200bc64110d6031c00b8123018e132c03183171e062b640aa4317818e186c47984cb10ae2382063c395018e0c5c43d40c7872a031c32088f2818f19041ca86490246191c48b861b06422264435853911fe14dc06380c500ce019403187f91bae39cc17788bf06fe43dc69c8f031c551fe60328063097a20cc6e64395824621441ca853710d618cc30d8649108a194c3e387d10e3e1ce4430853910ca22a41ac884b21ee1fe40ef8c9291532d1c87b85291096143416b88a8968f3d443fc48bf80ce018c6ea84bd1d250e563248395119511fe074847f09890e5643586330c9e1f3c3c68b471e8621843e387670246186c3fc88bf072a217245fc64d00c61fbc45f8ece968f048c42848bf8206076462948ad869a0d0242bc53321c51f4e13185e08b5b149c28643e582b63f8200bc4d5002d0e5629981171159005e00b88bf0c36132c38d80908247218443581231fae18cc32388730c92211429b8fd909aa193c3e287130cee0d5c1b4884b05ef0b5c17941239fae21ac43084d50c66019c0328fdb02463a0c46587b309d21f1442e876f08ee130a091c86b1fae3f6c32488450c8e21cc43084d50c4e18cc032864f0f8a1c4c3b782f7098a048c5a38cc50cde331c65d82eb8b5a0bac34342f78c1a12ec17b41238c663f5c435886109aa191c4398649108a0e5442b864f0f9e1e343e2876f0f8e1d9c1f28fdb0fd6186430e806500b2009426281231f96217428d8fdd0fde157c32e865f0cb630243e98865109621dc3378bb706920cfc86d850922b13f7628d84d50c4e1f1c3e287cf0ece1e34734855f007e036c03686930cf60b642c086869fb71924422864710e63f6612088189faf190443d41e181b607847df806c9fa314a48244fcb8c3632727e2c51b09b633227d9ccb90b5e33527d7c03d22ce42827ced1110c9d3e6e25e87c09f330b5c1ac82f29d2f318c69b490d8696436211fc23f0b51238604888e1099a243241ac44d106931ae0508c6a958f14a45634e6b8a663a5a4b5c5311cd525864b58960909317bc424480781ae201a322c525222d0a2e322831d05151f9615b87e48d0701743414dc78362371a7cbc44b2129380606d8e009bcb01746f24d91881200fc03647c1906a100c78a87c10026001485442cb8c523642162c2cb058a03427b0c5231ec13e4e29685729f1f151c2b94f73a1ce19427b8c4250a153db62a286709ed30dbc1b680d08ae313942b84f618a82) (ReplayFast.packedGroup 6 0x1b2c3b18bed01b64012095c0ad0262051c239889f0c6218bc3a8801d00620f6c33380ad0c5a0b34098814b028e15dc1fc832105ce03bc23980e7049a3ebc5a786930d3a1b043b1812b173640045d5475188e60b34316813106420b9c056814701e203bc44f824d0ea22f045d38fa31e2a1a648178fae913f037406d8bd88ea30b34316813106420b9c056814b028e03bc23980e70cce09342058faf0d261a7436087630aee2d3c0958b9b09732eac5d7845109710936166862d02620c8417380ad029603c40778473178e30d45d68fc11f5d04c6239813101ba3082098c0ad01de11cc16682cf0c5e1af45f1803d0262008c0149019113e1124018801d0c5a18c40aa8c2121760f6c60d87510812093244fc449021e05241008c230a1b153c8468c208263033405680ef174603c45de862f0d7a2f8c2398023005200bc3338615058e04c40eb880f184a14345e880db02aa2ff460d8751113e1a4c10286c117ee3e8c1738fc897fb036c018801d0c5e18c41ed8411183a3e6c610489f88e6008c01482c7005e02b4077862f0d7a2f8c0788bbd0262203c5e880db174601e401e805b01ce00c43a886930d321b0433d824906be0e840be8c1d183e2dbc1fb8f1f05363f5a3a8cd91184109260dc8f150d8e1b8c094909b02bd04c65d186110c2e0c4c60c825317ee09741028248815b02b430b86150262040431681c503a2227c33386310ae613d4163802f015a185c30a81310202073c30882cd0c5a07140a783210632172c12a40ad913e11cc31786bd005e0b1c05681330286051407b825317a23f745de8be317122fdc0bd825d123502b631786bd08e6227c01180292032411c2248031003a02b45f68b83007638dc224862f0c5a18c41ed8be7081209346c840ad8c2e185408082cd01ce18bc239889f058e008c0149019208e00c400e802f0c62310c85d83db0159093634e87631f6213d2056c4490c5e18b42eb9059015a1a4c7d78f951b22100c5fe85bf186102b6316862f0bae16ac22486670d821d441268c2f015a117c21e40ad8b56184c3088d8d05ce049c05685f8985f16ac61b8c0b1b7e16fc620424d9f421b0412e90a5049a35e47b182e7185e44ac60b50598b562ebc5d390591b2216fc3498b9f1f4209746bc50bb88e600f42248e3787f2311e7fe806c988711cc01e80e7113e0b1c01180292032411c018801d005e2eac85d86930d8238dc20a8c3906be311c23085cb1886095403e83a322ce300a71bc44900b618bc316863107b630cc2eb8c490b5636fc61c845f08c616fc6218c471806070415a8e36a17711cc018801d0c5e18b43188faf1f2a0fe460183db0bae16fc61983ff1871411e06e80db17b20534610489fa08e11cc31786bd01ce0b345f7803d113e0b9c0998153175a029c0938f150d3230d403680dd188930d62398031003a18bc31883f907b630d42048c44814f0b9c05680a7037e3d7461682fd180d227e316889ea08f11cc16384cb0c5e1af401180290cce33742a785770ade457423184610892411c0a090a317062e4c01e908ca14700ec083908d187212dc5d5508d81ba4232823c4cb0c5e1af4073802f02a604cc07b8253177a30845f18c1d183e2fdc03c80dd081a0e8c18b5037969e041a66ed047169f18b43188b4f099a13545254b4f8c5a42ec81b447388e62d62403c4d115c911ce166801d16ae04cc59e8031005e18bc30886170c620b1c239880707b640d42e5841716a609545ad8315096e051c0838b3a900f201c23982cd059e0b1c1438b4f16ae04cc59e8023005200bc308861716be114466e85cb04aa0c6418a880f029a051c20c8b5b1676118c08384b516b933765ab8133167a0b9c073862f0c5a175c2d58cdd16a60e7c1f487430e8e1a8478a90a31f4604ac1af8b39167e12dc5ae818d11a215ac5ad4cdd8266008c01486670c22185c31686310b7e0c6418a880f029a118c5ad856f1135201e23982cd003a2d5c09980310c5e184430b862d0c620fe41ed85d7169e0fec2038b5316b616fc66e4473859a00745ab8133167a0b9c31786bd1686039c018862d0c622d0423983f907b6175c0d98127169e16ac5af86c907f63e245a985bf168a0ad4102824e88e72d041668b5705ce039c40380ef01e22cf459f81b9024e1b2c3b1847296af18b41908b4a88e7037c239855b16b6052c5a548079682037c31786bd16860b3416782c7217a2d7c22888070eb611b2403cb5f167600c401180290c26185c30a82871f6a1a844038b390536179c5a482b1040e099c2ee8b5708c23c2c06885090262040285ecb3b16822d7437a875d1f5a2d2c316832105ce04cc3e18b3ca177134453450b99fa611b285ad17522e20aa23d4c03300421ea2859c6a10f69405e0289016a15b199c317863100ae110c1d383daa1570ac489e50a99f563794853c01307cd3e6e2278f9aa1433c740e7833e96530744281817491d703f40b848db8d8a2602420c52f165120fe04185ef0be621047eb883e91ab235426884db11d5235646a84d511b5426623b84d1093542563298f471db524163ff9079120a145447d50798a620f4c7954ded80fe020c83c4d818a6e20ea6b9c2af0d0533be28e8cee8ddb1bb46b94d3f9a7e37b40c08d809a8703548be48119022350a060c0c1017e02241bf4c6986ea31a2847c085010617aa845c4a707b5))) (q (q (ReplayFast.packedGroup 6 0x14345cc82650e0e1d8c25c450d836a08dc31682cd03ce029c0a88631015a01340c9817906420b9c333850d105a1b847d6812d0d3f15dc5a7450d836a04c410382cd0c5a079c19082e7050e153c2ad8b4f025a1b0c7da8265178911ce173813d06022e045c38b8b170a036c1578f5c88cb029c166862d03ce0c841738237053604c4333810302a20c042328577206d11965ed8c15180e036c1568f5c814f0b3431681e706420b9c11b829b00fe04c405686670c22185c1678287028e05340a084650a9e07b40fa84730a1a0c6480a84490ade118c8518bad014e30b462280e901ba305429fc07b1ae514362a7861105fa143440c8f6d101d143601e825d180e300c6058451211911ce33386170cd22e545c38b7d08e62dfc45f8173067e14fc17e88d9170a019c12e8b8f096e209a239c20705ce3e8c36186c91f6a3e24132850c88cb079c31682cd028205340a3832105ce08dc14d8131059e0a1c2328b95170e2df45a7820708e605e40c68b7f1f46202c36483251f1214365c582fd1f0a2e12239c67d11a206bc0e48b7f025a2e2c236c6c31f6a0992232c1e70c5a0b340a0814d06420b9c11b829b02620b3c1439037182a2eb410380e9014e049c3618fb5014219f446881c9178e099461641e78c6202b411b846508da0a6c03f81310c2e0b3c16382cd050e303c1038b8908e605e40c681f503ce3c745de903701d6308c0a1850d18320994369907e8a1b2e8c5de8c0f0c22185c1bf82e7062a3e8c80a86c9089219c43c28c2708c242ac60f447388ca08dc03f8131007a0b3c16382cd08e6050c81481c718461124286820088e718c4056823708ca11b414d8c0f02620b3c1668ba302a6081c03d805b050e30848238473040223440d781cb03922ef46128c19089e0abc37f826488e7016c2a7856b184a113c7ea8c25038201ec3c782b1184d11b60ce804c88cb2f4406d8131046e0a6c607820700b6119412e8bf700ca3084613845108da1a4c7d78d9107f2100c2398c1a88db0ac403d82870dfa1e3c13381af036e17740958c2508c2307a232cbd101b604c411b803d00d61a743b18465183610dc60f8c21089611b41fc840308e7405c60e44659842309c2048fa4846f04c401e8223015a19a416782cd055208dc23980dd00da1a4c36086ab16de18b4190869f05ce2d84232814d028a2d9c3e18b6288cb1a7c5b0866716ee041c5a7857703ea18b419082e7028211945b18fa316c91a7e316832105ce199c0a5813d028e2ddc5b185770d3e2d9a355c47301ba08dc44c469f969e06cc0964465810645840e288d108ca05ca239c2370d55119633386110c2e18b4190814d02820c6429f9014846f19a40988223055202b4333862f0c5a0a1c1fc85d70b5608dc5ba8c4908ca300c03285bf042e0afc61c82e707fe10146198c4508863ae402a8b9318420c040a68bab0ff22f62232c25d1af242cc37742378c5a18bc1fc85d70cd204c411182a9059a0a1c06e840d080608dc232862d0c5e175c7ca84730b7e0afc61e8c1d05ce0c040a5814d17522e3c3fc8bd688e718b45fb8c070642052c0a2814d05ce2e145cf90b7179511961438fe4846f16ac5bd8b730b7e2dac12e8f951f2235e2098c4730d3e1ea43ad80dd08e61a7c317916d02620b1c3ea823716e2364434e876308da1124227844d16f211948ae423788e61a7c3ad87d501ba18bc3188057046e083c5b58b7b08a240d42368b730eba16bc3a28697113f400c3dd47d58eb60a1c06e917c8eb71f543ad4899850e45f23eac69f08e61ea23adc4730d572dd41438d428d3f11cc1438b6901aa45f42398b6901aa01dc33482a900b6199c317862d059e0a1c1fc85d717da2fc4201845117d211942df844317be1ed422f82b50d3e406c0d7878e88e70a8c3ea875b08e60fe4204901717cd11ce04f875b00ce1f5423982a305362f8403d813100b6199c3178631058e40d45f8843d08a20ac422f86ab035e431a026c04d02391d6e3ea82a317d2100c226847305362f845f8875b086e2fac2ee83a30ea611b23adc2a305362f845f887d517d2100c226847300fe04c41638be7073e1d6c5f5889900ca39b45ef489999a211848ae475b922e17743a9c75b0ea6107a3eac2a317d911ce15180dd17d904c616382cd0262036c06a8bc91f9e2d9a098c13108e60fe43ea82a317ce2fb480b90608fab0fe433387a917da100c2218f0d17d11ea61fc8667215a111a239c2c7059a0a1c2398bed1f9e45f45ba4473826202b4318828708e6227c3d48bd516e21f2c0bc81830a762e323d4c667050e110c3d4917d16cd1ea63178057046e083c10180250c620a5c3d480ad050e1f5429d917d16da2dac5b082ad007601b4349869d0dfa1d8c13386f508da2ecc2ec8b79015e2d9478584f711311f5631786310cce19a431682cd050e05e40d487cb16da2dac5d9875d0de22dbc81a832116f62dcc17387d497671bd42368b7908920744095489f8c622f245f38b690f9605e40c18b830ea3015408e447382620a8c5f3843702620a8c5f38051015a18c45f5824d00da00ec5c180a1023909362258ffc826300fc09882a317da1024036869d05462fb43b1846d08a22fc2098c3b91d2104ae3178669059e406480d807f230902b6317862d059a1af423980ad01de03c40988321028e052c173812b17de2e745d98bc91f46) (ReplayFast.packedGroup 6 0x2cac687412d80d21c0406d81af025a01ac0059172825b016c03481af01b61c047f38f831a160adc0e78d1680d306bc0658c4b00d245a48ba82591a1e344c17388271a4a01ec1588d091a2a0bf43408d1f1a1a2cfc06e81c522721a0a034cc4b00b606bc2d585bf1a4a346c22d80691a12074c0e681c71a2e342c68682b700f2036c35940699a4a16fc68d845b18961b4c0348d2303ae072c09646d39a2a1b4c2e483208da734541cc838d025b1a0468640699a3612f469285ab035e0b9c09686cb0e961f7c1f68069001e004c34182b705621b4c68b48e9889a347a3efc4bd07d51c0617382bf1a260ac403d80cb04a6083c687825918961f7c22d85bf1a351a0662580db1a2e06bc065805b0d020b9c38082bf04b2343c68985bf1a36349422d82af0d2e3ebc2018d1e8d03312c06d8d17019a2d8468a8d2511d2346c2df868091d306bc15b845b11d212f469181d11a1644e45afc0790d0523a66f288e900f62d760078d1307da16ac8ba4b2b9896036c065820f1a9e45a468d85ab1a4a116c6df91331a311d0e17382528243085c689807b041e343c6848b5d058612f469181d7040616ac5b08743165634740908d1e965702f410b82190b1e2cac1d9c5e707651d0e6878d09097a348c101802b004a03442308d1f1a3a312c090c3a300c200f47b386850e86048433f4b5d842e344c1588d2496b3074c09c46d38da6344a5abc4b7024e34840d9814d1a192d3e15d917104b2209c687412f837e0174177800d1f6e3ef43788011049d0036005800d025d2cfe225844d167334741d68d1a955b113c77e48ed88a2347a46ccd0d105a016c0698d2102ae0c0417f8d111a2e0acc0da878f00064232157c07b055e3eda468c1411a2922660a28d14905b1f0c68f482784ba34541808d1090170ea489747f9871a34523eac1391a111f0e2288d248f530e6468a475b8806312a383c3011a291bfe15888ec8ddf11841d946d3857e1b0e17e8d148d5701ec7d4469f85ce14fe689912b1a15143620185628973142478f44738bb217d2236c0731895119668a839d828a312c2028d2084cf050468681b1225a342a04ac353012a06b2125c24b1b3633aa125c3fb07fe33fa095c65b025508de69a8d2682cb0d2c85041318a520592095c65d0cbe2ab2083c535087902b606e8d55122d029e053804d168204ac0a3814d02822cec5ad8b3d020e12dc25a8b5316ba019c056412b814e2d2a056c1cb08c604aa026c0a7059a01341738b56809b076405382cd050e04c4032824b16ae2d6459e80df036601340a78b3b05fa42dc07487c3169a2ce4361829b05463ed45a48b43040e14fc1328449089e2cfc09581d116b90136053824b167a2d6409880ad0cd20b1c11b85bf216a0954026803308920fda11bc6110c2e092c16680a716ae08dc0a58313167a2d6409880ad0cd22d4c226804d216a094413380532161099e09880a70cd242d459c8b5901be092c59e823700ca0764163828716860aa402185cb04ce075c0958fed11de0cec0478b3f02fa4032026c1b301be18c414d804d03262d2459f807b01da1a0c1588b5e84cf199c31686310ae613d2125c237014e092a11bc1d9014e199c5ad857719b904c60538b45014e04c411b824b828a2d2a11bc0a703b22d6c81e8b4b027a40dc59d41e7889a32ea098c13100be029c14381e7167a2ce40d9807701ae42dc59d814b16b62d642ad8b5f056a114470241318262079e05386110c2e0b3418a8b56826304c414d839d014e07643338b3d16922d640f3807b01be11440a588e90d3e2d6a0f3cb3d16922d6459d81b300f6037c22880e90d0504c65af80a7815a18b41668131046e0a6c0f3832105ce092c17e82ff014e036c1338f5d073b0ab415a8c1684cf036c02d8bf3173e099c6018c0b00f606cc78a8ea484cf18c45cf87c31f462e145da81930099029e0f382cd0c5a0c8412582fd014e0b9c11b829b02622f3c5e582ad1eba03745ec424b814e079c31682cd049605141338b9b02962e040748bd3037e119419082e717b2411c5ee84510a7d099e232807b03ce092c0a28237026200f402d80db04ce2e940da82af17562ebc2288fb70d2e01b46c883f908062e9c80b8ba884cf036c0988465040e079c125814b046e0a1c0d9839d17160abc03d805b17262e5c22886ad1f6e3ed434b82671b2217745c6843717210e760d980db02621194103807b0c2e1844166862d03ce0c84125814506320194173823700fe00f402d80ad0c5e03a43e186c31e2a19fc34c839d00da0fe42eb82510b7e00d4028846d1856312461c845b0a7d11b66c884031861119630b8611059a18b40f383210496051418c814b014e0b9c11b829b026200f43178ba1170e2f3c3e180db1e2a1a6403683f90bae16fc60984031821092e05382cd0c5a079c19082e7046e0a6c09880ad0c6211942398151009a05e40c9846d17762e8460a8bcf0496156c609446d846e18b416681e7014e04c414d832108ca11cc0a88631015a01340c982e7050e081c25c8bd3173611b45d844b9846e18b416681e7014e04c414d832108ca11cc0a88631015a01340c9817905ce12e45d28bbf185a092c2ad8c2a897304c410382370c5a0b340f380a702a218c4056804d03260c84173828709722eb45e3846d88da3e8a25cc131040e08dc05381510c6202b40268193050e)) (q (ReplayFast.packedGroup 6 0x17c68480f704ca344468a82ef1a2e20b40a085ab05ce01743ac8031003a008c014806916c20af41c68d1f06fe071c32382e10b6e189469280ff1a1601e435942658b7e050601883f700be34243ac80e70892118c22f8d231a3a347c0e0807d038e3eac68f81c700be342402e844908c6348c0e0875908be347403e878f0d2600c425a83f31a42104468c8d91189503de07b84631a46017c68484490382347c0e380e70eb2117c68e807d0d0503de416805f1a1201743ac803102820aec15e82b91a22345c68981bf00f603dc1ce8fb682c31bcc2ac414180be34243ac80e70062008c014806916c2034406980e5189634340d981270d063c5403c80030d32342c03680fd01fe0fe43f040fb857600bc3a140f78de240ec2ac405f9a4a11cc13280f71a1601e407d80f90eb22d8415d81610282017c7888d1a80bf344402f845b073a1ab20a0c16104ca0aec688805f01ee342c23980790eb21aac3568d151896036c0a0416181ee342c13282bd1a2e0ae46898325057634441048473019e1d6407380311f6a1b3c13481610bb2177427b84331a3911ce13280cf01ee342c0118029036206ec686880f1a2d099e3ad856318950996014802300d2099c06880d304ca345c3a98d1100be03dc685807901f603e43ac803116c211cc68d87e107f2104c68c8d1f189600fc4078d0d036204dc34987c30f1d11ce014802300d2099c06880d304ca345c3a98d1100be03dc68580790eb2039c0188d250b5e116c4078c4b1a1a347c0d88d1501663f0c34290890d8e1e1468e832302c213dc2fd85d90865119617f8d1484cf099468b80f701f202f41ce82671a2a42241c68f1d05a510862308d1c84cf099468b84211a2a0bfc133442188921d4c688805f01ee342c03c87591f861e14692842108be118468d85af08e600bc5868284884303dc68580790eb211243a98d1100be02cc3638d251f6e1d14073802f1a3a108414283231056348c2318d1b0b5e0e8c23283e888433474692844900f21d6402f86b50eae3f0c3c285d9084213e469184631a3616bc2fa442188921082132c265073b071c68f42659a4a19e407b8d0b00f21d640dd87531a22017c35586b50eae3f0c3c28031073a348c13285af1a360eb41f98d1d0826347c27c83ab1a3109963ac8c090bb209921cec6ab006241bc68d8d150ea634442d7805f01ee342c03c875903763edc34b8745073a07ac62546ab88b6115c59c46798c8e19e2132c0f71a1606ec1ab87531a22017c07c8759005e1f6c6898209064a1c0c1328287189623b4355825d1d7a343a33ccd2501ee342c0dd83570ea6344402f807901f603e43ac80e7006200bc5b086250b161f6c6898209064a1c0c13485dd1a3a23b405986c702c213dc78586788e0701e43ac80e70e063ed436386ad02c2116c22b84f71a363c7c68e47db850a361413f47538e0e1d4a3accd250dee0aac0178253056e345c36186f68ea700bc12947019b0a0d941a346f79a220ad469246d38ce218642f246c98386099c17f8d168adb07040db8d0911a23432259c05b0aa2113c0e3878f0eb21f720e6c4511a3a07342ee83a10ea5128e2ee8d128407080c019801f16c216ac25982e705ba37141288d11056a093c6258fa10d26347c0e38d911f2a346468785a708260f6c78684a3088512ce017806902710c2e16e8da31b890c260df805d038e0c2c1f586930d2e1b04093800b06110fae0e38b611b2234641d4806d07f2100c68d85bf07e50c2e0df805d038e000c00281271f5a0c2669282b188a20adc7db421780be344c03d86930f1e3454107cd17037e34240da8141828234320e6c1c71a3a06be225846a826f036c03640718dee3e843a5869307d20024038406f8806116c03781c3038206dc68b8d091a1a04dc2d581ae826f100c22d8137035f071c0a18d210966154410741378b5e344418586b880df100c0e3845b00c20ac403d80b30f1e1ad478a86930e9604dc0d785af1a2245c435c8d0f05ce00f40378b4f1a1212f48538832835f01ec158845b00c2071c35a874b0f1e1a4c201889e826f01840e386b50e961e3c34984030b56227a096cde507cd01a662580691a3e04dc68d80cd081a10240968d2080d3347c3e18c4b1a3e071c0348d11035e01e4001800b1a1607340e78d091a2e15b485241af9a4a347c0e381371a3601a4688805f035e033415a8fb70d2e364468c81d3874a415a0e3c0dd189504de68f80691a22017c0d781371a12074c0e681d5038e345c6858d231a1a0acc03c80df1896100c55641eb80da00241f441379a3e11340348d11035e04dc68680df03d612f469181d703a2345c685913905660bbc5af420f9dfe0faa0f5cd1f026e343422680df03131f0462541379a3e11340348d11038a072c0e48c4b1a16348c68b80dd097a1f6a096d0bf1a3101ae10e828480d3312c09b812d038e343406d805b03aa348c0e98d1700d206bc035869703120afc68982af089e347a0c4c707025904de09680cb018a02fc5b0803d007e343c68c820f04aa094c3258309026e202a096cd09025a34340e48d170396348c0e28d0b0196062412a82530b560b9c6928fa30d921e143f241899a1a072468b81c51a1601a406680cb018a02fc10c82171a260d1c19281ed03e207ac4ca891d132614740c486818db21cdc1c3412d9a4a312c476812d007a) (q (ReplayFast.packedGroup 6 0x312c1598f5d1a1e039468681b500b636fc68c823500de344a057c00300d21c1c09c40379132347c01b8d24815b135426d8ac0806f312c690840d000601a409c800d01a602f405b80b516c2039468681570ab60c1417d88d91cfe0ebc3498203006a00dc036405f87f23c32014c50302e50036625800d005234442df80f68053347c3e18d250052017c68982ad1a3e071c625805b015e01ec7db86f10ab20b9c097800d00ce000c03480ad1a3a021406882bd024a345a056c02900be344c1568d1f038e312c02d80ad015f04bc02f8d13041234540068067005201a4057820f057a0e3406882d3010a34941438d1d0bba1bfa097c05f1a260ab46258d151a3e071c006802900b61124231845f1a46347469280ad0d92070468440ad8bba01ec3fb405f989602b468a825d1a1e347c0e3800d00ce016c034901b00be08d4231845f07320e3468c8d231a3a34946868d17081201f415a81b5155902b668f81c7001a019c01480691a2a04bc80d80ad0892118c22f8d0f1a463474692820500fa35e415a8f8902c21f8a097cd151a3e071c00680670052312c02d80691a2601ec1568f630de23e240a0812f01a211242318fc31a46058636489151a1104be6898085105e04bc68e41419a2601ec0e38c4b00b60af46928d17041e0ac2097c5b70bda34942ee8830815b347c0068067189601a480d823508be346468e803f0159003668d80291896347c0e38403089a00340978d1c824b0bbc3ea406f855e1bc42ac400d801a01a404290151a22346c6258d251a3e0ad40b0825d1a1e2d84037866d054208cc2d3844680df312c22681c7005210d46df8d1880bf0ae4489400d9a3600a45b08449024a19ac02f8d251a3e01bc688820d216a05042de81891a3a1184626800d0c4906266258403038e04be3a08f6680df0a1c2248c4b056a058412e8d0f052e344c0378209025d058662581c70a19050615f8f7f0551017e0148d251896347c20181c719fa112402d81611a2205046878d1507320e346868d1700be06d415f8d131f5e1a5c15741619896100c22482b51a2a0e641c68d0d1a2e06d43428d1d08c2348c37a90070ec105067fc9170824b346c5b08141024a33f20a0c287005211246258b611a4a347c33682990542344c687820700de04be37f8d230bba1082092d0911a2902b620480ac8053347c0148d25024a34442d78d1b0b56050488a8d1d08ae01f403382b51896016c03481c7025e0ae480d82d308c60a5c6918d0f04ba00f40b08d211f0606dc0e08d0d028634220b0c40d0aa23562097c1c71a4a049468885af1a3616ac0a091151a3a312c689812f1efa3462097c457025d05060928d111a4a0ad42098d1f1a32050403480672036344c2d583ad1a3e11440e38c4b1a3a04be1d085dd083e1d5434b8d908053049468885ab189601a416482cd1a4a347c15a85af1a36019c09783f9082a104c6908d19007e050480d80d11a2600a404281cd0722156c686414188c6117c6918d1d00fa0502097c1c700d223b41c08c4b00b604bc88a84631a3a348c03e87f91a2e070c05986b50e521cb41b085f721560c8c2ec8ecd1a2500a662583f91a3e071c2288217026e00a20a0c4131a3210546908c4b0ada12ca097c06701a200b41f841258b5603dc62540fb9ef2095207bc6b91a3e039e68a805f85ce0c0417e830305f234241848d1680bb16142d440298f523432006c2f91a29000e07b8d1b11d234941ce805d01ee346c02f8d091a3e000c0c48d0c800703ec073800d1a46008c68f805d00be34240018d11073a1d6407b8d1b0b5e04bc68b802922ba0e443ad8c4b08c233f4412825d1a3a1d246878785052e128c2fa40fb9a3e03dc68d80031a220e743ac826681cf01740018d1101ee346c02f8d090eb20e7469285af025e0af468b405d873a03dc68d805f1a1212dc69080031a22003469181411a16039c02e81b3024a34342b58c4b014a349468e85af0746347c3dd87471e2a2d5c68a405d80ba03ec692405d80be34240018d1102c203dc68d805d0eb23edc35a86970e5a096c2fc8d2484b709041f1846c82c3349402f8d090eb2039c34180fb81ee346c0018d110b5e003469181411a1600c403d807d10ea344c68e84610a1210cc2f188dc80070aec625805f1a12347c1ce875901ce00bc00186af037e345c0178264814b1184815400381ee346c201800d1a460504685806900fa000c68e806d08c2142434e854d0ec63ec2006c02f001a344405282c30e86003468880a50586017c68481c101ee346c25e81411a1603fc07e875901ce00bc5b088330d961d2c1ce8fbd00f601f40078d131a3a0fb419d85ab11de096c2f1830d0c49029668b80f71a36039c02f8d09014a20cc365874b1f5a003468881c1097a01743ac839d1f7a0abc5ae40a5801a03ec688400d81ee346c69285af02c2017c68481c1097a0504685875900d20c9403d80a5001a344c09782e71a2e34541c6833b06fd058607b8d1b00be342407382b9057a344c68b82ef02c220ca192c39d00be34243ac81c101ee346c25e80e71f550506692839d00be34240a08d1101ee346c22d81b90eb201e402e8fc30f0a402a132c6c304a505061ce80fb01ee346c692845b00be342403c81b901ce1d6434140f781ee017c68480230052099468882ef1a2e05040e081b31a463434231880e8283) (ReplayFast.packedGroup 6 0x1f1c3ca82cd0a1b14344df45a190ee21e42fb85a1059a26fa2fbce1b0a96152479f45a18be6139c53a8a550c6e16846cf44e79fee172453884e70c762952273ca7109ce28142ea8a3b114a16842fb8a49077e29541f18d810ec917de4c686290b4208241a789bf0be63c3c36244e794aa286416b8a710af6229431485fb127a0bac53384e7069e41242fb87af0ef60f942938a5e8bef11dc2fb44e794320b5c1738a710af6229431686290b2e26fc320898d0466090411386c50f261e7c343847508ee22a45248e4509ce16d41f18a3a8bf70bac53383510bf614dc52a85cd0a72297c442883b0a5229c45028e1914da15ec314863d0a523f447f08cf914ea29244528a1908ee0b5c63b8f6a8bf717ec52a46798b9617445388a6d0c6a17722fdc35102f20e041758a670bf6222453a8369114a1a1433c8f5908fe2922342c2eb14ce168464c4679937e17cc29a8e1914d917ee1a881f307360c7c17585cd059a222c45289bf02f216841c08a6714ea18dc6cf847f0be6292483b8a6c8bf33d7c3d945f7949211ec17d8a5e8bdb1fc444545e38a3a1ef223fc4770c6e136c28d864f1f8a1f1c3e287cf0ece1dbc3c690991cd2131423f855d009206cc08480df0d7640ca133c4a504ce29542a4854b0a6e12042f185ed127917d627491188bdb0bac53384d50c6e21dc43c864f0f9e1e347a18f3f1455178e1758a6714aa135431b86311eae3d6445289bf1b4a0f4c53685dd8be6367a133c48105d6299c331851d0b3a24f41a989bf05d6299c52a84d50c6e36941dc83d304ce29b22e6c2eb14ce13542698a750b7f175451d45bd86a23f82186c351061916861758a670a3a16741a8893c8b3b0bac533851b0a2a29247f08a5e8443094411045718a32056c2e6456d9e1a10f22b1c88f14d914fe1ac832902f62d42175c53f05d607b67c981ed0ce219dc3088649057a0dfc7c9852d21d62c347f1844300a203845dc45599bce022a29fc2eb0a7e14b46b28f9320b60e5a29fc4ef05d63592286c6c5131913b62958570897f0dec69b42eb89da29d417584bf18ba292225fc2eb099614ac2bb850d14a90bae2a285470a7e13b453a84bf0fa21ce43e2887710f23cfc515838306ae1dbc2768a750c4e14dc2a088970ce634dc70d8a5f14aa29c43198a0508f6130c17584c48a7f13b453a84bf0fa21ce443b88790a8e151479f8a2b131a0e0c1ab88971a6e29c450283210d72090473e450d83b213b453a863703fe316c51544f98e720e1a276c5c914aa13e42718a4908ee13b451d84cb0a6e29c47b287710f2a1d9c2e78a6d0af60efc62786630b3513e652a85c914e2175451d906d07c6173c536898d0baa28ec2a2854710ee21e480c89bf0466089c72c8cb3081a396a133cd4d04cd12fe3d98a548967152c36944a381a2152436944738a9219c2236c6290c562b6a232c5310955117e02a908a862b0c4c18a82c301f5112628d862b0cbe3fbc72a880c884318e420fc6271f8d0fde32f82d70f710fc626a87b287db11dc31b8f9c853b11343e040738bde2c8a034c58500e6017440f8211009e0a7403443eb8c8e3db21d3c63b22de16d20c4c46103110e8e1d783ee873b0b0c840436180aa41c2192c4470a4e10cc220430d863645e2184c6470ce90c162a98fbf026d0c0e3de86050b350bee1a78fe085f303c40b942ad81e207140b942a1875e0fca14ac5eb086e0aa2133cd530b410996019823d0505096e32386410bad094e21685e8849f10b4369423589b6367a10cc33b097d085e14a859c841f075c44b420d84e60d2c15442098a624122103c6051dd1080e2c5907a839b18dc52641c7888e110c0c4c3a7086505862fe88b48283147c4a9412f810a11848ad412786920e6a092c66b073504860e88e8481ef0d441a4817081cf3db480980d081630f346c440af84e617aa052c0350b2609ec039c42d0bd501a605180bb1e5a09fa01bc0351dba0f1c24f40118c421864188400d9e6a0b4a005cfb90a6a3cd47e74009884e42ba001c0090dee00240588c4b0006345c68f80e700d1000e00480b100050026416801100123444001c6c30006342400680d30176312c129825901ca16fc68f8d0d1a3604843e04009801200440018d09001a034c62580e51a1a06cc34d8d1505ce0e34005807b00f214fa005c0031a1200340728d0d0366347c06980bd1896016c3c78f830d2600fc039904b006e3462004c0110006342400680d3017a312c02d825d1a1e3454072838d1a3e34340d9800b0f1e3edc34987451b22029468c8009000a1a0c12087bb03a6346a005c0031a1200340728d0d036601ec03c869f0015029600680d3017a312c6c8806d1a32103401bc4031a4242fc68d40118006342400680d3017a312c02d8d17037e347c01b8d1105de3d740088d0e806f00dc68b806998963dfc687803d001a03dc0018d091a3e06fc069805b1f920afc10c8d130b7a0abc34b83ea806f00dc0348d1080df15ac05240699a3e039c625403785ce000c6848d17037e003406980bd1896016c7ae8d0f1a3e0046005878f1f6e1a0c34986f1000a00446c8806d049e346420185ab2126346a005c00d1a3e000c68480d3189601ec0058d13024e08d478a8d190d323642001c00300d204e401b84651a2d00de01b8d1b000601a409c882d05ce02bc688806f0b5e3492037c00d01a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126e05b85d506410426268868d018f147c41940b78212031c42e88cb018a02dc03184e9093a055408b8200818f018c46584ef02aa07d437888cb00ce031a084c88710f60424435848d119613bc44c410980c6146c26d810903b2053c430810307d90426031806502120c3c1ab84db10a243a4430410990c2136c28d80630f6611dc3e387670936040c76284770a36136c3d987c70ece126c734804902061f3c3c6854f018a02dc03188d10aca227c81386951f1a053c10081790ffa042407480eb1a5206346dc48d1905a3f1244fc06700c6320425e8cd49133018c0aa81f50de1223e28f9098910f3c0427988ca90f321e472648819c9a390c43cc5af1ca521de23b8c78906713447344831a1f64402417cdab0e96367a416c6370c72221a412c41b1dad1a3e16b89fe881f15ec20742f786b20bdc3478d028ddb2094376482b905606040be8d8a9057000c0bd8d48904f020448148259a7e060c0bd8d2e8d3f199c2b7445d8e221a7a096c45108ba115c765408f811e11ba007d0a9001e04b2411c07700fa34ea40fc0791bc5202e1a5833e811f3f4c04747f99dba12ba244c47b1585121e3128489090e00d23f2c4d109b626923f1c577039615ba3a6c53b0ea216a2207c7990e9a1e8c2cf840f04ba16d23f0c59304e2179a3efc7df037206cc0df8df48fbf1f7c0d881bb1b811f7e6dd8db68203122408047db807a097444047d5896a0f423e1c1cf067223aa3e0c5910b261aca3ddc63120711ec61b487af86920cfa3d4c4dd09b6275a0d1c10f034509f634c901d04f91e7e139855e8f2717cc11382168f0f110c0c7843c8f0b27c44f785f116691dc67f6854c8ec310b4857475b86f6225a3acc3a30b811d5e82a84468ea73fcc30f91028d630b7c35840b189d202c238ec1df02b61c723a5c65d0cbe28423a4ca23125a056c50447478da6460c7ec47438c52363a0e3c66b038d1d060e881748e3b0d6438e86d28e5f19d43c685371e851cb639783e08e53136c6d647078f621e1c7a1470391ee1aba0c4c4470312110a37fc03100420472378c01900461bc237bc2611fad13f628f815b08f213f419446f380ae169c81a46f1823a054a2dbc5b721251b4e1ac83288d97146c49b46c994c624e40ef8a268d8f316456746c382b243fa35dc0f916b11ad627483ef08c622141f946b38222046401a41e781be079a357c51b1af51ab6214906a8d570d2c7ed469f8be23c4a06bc0d71a711a6e2cb8b08804f165c01345bf819616fa34cc45310450a8630982a08d0b14c46de467981aa3a0a2fdc52521d90ab60c582ac8bef01dc69945ed8c5638ca2b0c51b0ac116c631b85b08b7f0db472e45a187f231922cec5271c79158e2968ffe82db152c0b644c785ba3712205c5d919290ff678684428243142409043d183723dba0cbc34d06a63b1a04ac33b017202ec7608c9701e20252014c1d101e2065c01443a78a123c2a125c3a70496101420083fd19d10e9e6cc83a70816101c67943a79d761034673439d9dda3a82161c52b09c615ba150c6190c420a82089c11b02260f72133c2c304b10656442839d112d01361758a670a1a29d452a84d5009a18dc32787cf0f1a2b6452f87c70f2a0e9c28d851d0b3a292449e83530902099c4df819501520ee41e98562874f143453a8a550c6e0bac53384d5009a0e9c5158cc90a6e0f4450c88e7074e28ac1ab835918e10f461758a67074e28ac2868a75009a295426a8637199214dc32787cf0f1a2b6452f88b3161a28147b983570cea186c7f4404d809a17dc51d82eb14ce131c524851b07a229b42d083a71456077c49e850d14ea16fc1dc87f10bda26fc4528678809b0f4453683a714560bac53381df127a17cc02689be8b7f146c2df45f785d6299c1d38a2b03be24f402683d114da131c52483bf0a1a29d42d083a714560bac53381df127a26fc44585f3114a17da026c04d1ded17de28d8b0b0469131e1e88a6d0b420e9c51582eb14ce077c49e850d14ea18c408b8a550c6e193c3e387951eae3d6445289bf0596145452f8481093e0ee444743d185d6299c1d38a2b098e29240ef893d0a66045c1e88a3b14aa16842e18a710bee1f143b785fb07a6127a2fdc2eb14ce11d42408f650a72297a1e8c4e907a1131e2e885a114aa17ec3b382eb14ce146c2e18a710bee1f143b7850d14ea123484c810308ee18dc0ec8a3b09ea0f8c263811f02a118fe27d841b020d17ee2d087c70bee170c53845f78a1a3dac53a45bf98be1952286c2eb14ce17dc2df8a490a1a145452f84811cd514362fd85cf14da18a431685f71eae22943df87990b7e29242e48f590a1a29c22fdc5bf149217dc2e78a6d0be626fc77c8e6a8b7f173c53685f70c5a16fc2f98ef7137d16fe2e78a6d0baa28ec1df82eb14ce146c31685f71eae229431485bf0f7e341c3cc860b0b3517de2fb85cf14d917de49e864114aa0bac533851d0b7e0e9c51585d5147617245388e290a6e3d0c4c687890f161d9c3d08c4f0b9a29246e48a048b9b18fc1f1857b048216d22dfca5505d6299c26985be89cf0d246fb43a789ce29b41758a670b8629c42e786d114ea28144c68635048219443e687c50f461c4c3b785cd1476137c2fb867714aa14dc1f183a68bef0d5c1b482f71431173627385d114d9139e27385a18b9a2952273c4e714ea16844428a711ed6) (ReplayFast.packedGroup 6 0x3d243e48f6b147238b431f468b95fa2bd457281ab8a2e11e43d985390f8e1d9c3bc808b077218fa070c091141628dc519889b08da06ac2f780e100991a0e3838539146116e614285a3858219ca0d5c1ab0a6a168a0d5c51708f202946b187d721e60ee47a481030b460d4c0508c6b0356106c6e145b38a6e3dac4428aee887f22147b58abc81c3005c16785d7110a225c8578fd708c240c2048ca0b08da16cc304868b01c2024451940e18a5a0d542dc8ee309961a7c2bb842301c21e1c34180a2812314b404884cb1ae1024633e80a50a2e11e468383b9020e106c21f80908d1702945768afd13b22bec28b85f10bda2b92344c52d1aca15dc21180e10d121e1c341c0211e1519f62f985ef13b91826296823d0c1215141f785d704b619ee2c58f308c1315cc33b86710c92454a2d9ca0b08da28dc2b185b3040616e20a0c517028116e602685ef0b4628ca101c0a70bae080c77145b3802e1ffc29684cb1aca1f8c2a290188b4711e40528a3d125e35f42b887c70a6e3dac4428a388ac7029c77b455d9e1a3cc222ec45d1acd1446362822708bb11743ce44c3802e3db480c44a99e6e0b4a251c47b15a911fe1a58830820b2edc216833b0bd102de1398d97015d029632d80b70a1a029205bc0b7014a1904316817b02090c3e1a68f52814b196c026830f014a226c18780a509ea11fa24ec89706623f5a23fc0b7166e041423f861902f705ec339447f9d120412187c105061e18640ed430f820a02dc29185410cee179c0ed833118a105be2d18624814b04142409053016e0adc23f830f002e2edc0b780a4861f04142408525061e36f223fc105061e120429283d5095d10be1b18624872b1494883438f9ea23d0c1ab85370ced0ce600b86410a4a120482986310f8210b431283390a210e2629284e303c10d8e00b870c863f14942a090e4861f0c7c00b810520a60adc3e08525090202dc1878511066a17aa187c017016e041482982b70f820c3a19cc3390ce50c7e7f08104861f10c4359827b0bcd0ade32d804c83c315042b741db8a8219c20bdc527085a17a4198866c829b08042b34109885e128a082c1090e660412084c65d016e18242fe87c90e2e19445798f4b0b920d5c1ba899b15de3d3453e41058cba196c578810915d6041455b80b707060e1c1ab81df0ce619dc4a9861d0c3207744564109829a186432e865b15e202dc08482790bcd042600b817b0cba231c08486770a8e0344069814d0c8e0fd432d8af1016e1864577864914fa18442a78105156e2314460858d0bce254c76c915d133609046068c01179a2fec602845b03b60adc70241098cba05340828ab70c822bcc2fe810882f7197432d8af1016e053430c90db020a33ea0a6c65d029a2bcc0828ab7016e18242fe86730b92266c1ab837515de29f41208f5b05e5053632e8105156e17f4339810986ae1a2a082c017020a05342a285470211053632e814d0cb62bc408280b702f6187430c85b903bb04842f2417ba1ae02da0a6c017020a152c2a48109816e0da483e8f3e820b33b405b40c988e619cc1688f68818b186474440b78cbe282a048c65d1ddd019e17e82be80cb0f1c2324063867605d200bc0b7002e0c7c4438016804b0e7c1e04017802e2062011cea31cf200662d78eb2802f232c01185270ac6006405b831b002e008c4358381004a21ec42e884510ca136c32987c70f9e1d9c3c6872910c22cbc29c8ad902f611fa012c06709d20094254841880b311dc1fb40198046158c43d80b71ba6005c289886b105a016432787cf0f1a018c27480650a6a0062032c0b70a260e52031c0b700c60e540aa405990d61354430402380c6008c02c84e9020a055202cc0230c62158c05b80170ce60e243364025816e0324062806302a244341c788ce8047008c05b8059071e0c6c0124059804602dc032806307220c3c012c563004600940ec814d012221ac1fc80170cea14dc24e81e10a3a0164479882d1991041605b8391072e184433940238ac621ac012814d004602dc00b8363063602441fc849d03c2218402cc87b10ba19543e2876f0e261f343d187c70ece147431b8cc903ba037402c847702121fbc26187eb108a00fc1cf9027020a113434986971b7e19ec120858105b20bcc15885b283c302dc1c088151006201431b865508ee23443e387c50ece1dbc3f784c50076078224ec49d102a200c40286370a362ffa24ec51d0aba1e2c3e4886e86c702dc29b838d0ce905360a6849d016e19f418d814b0de20d8c06f80b700ce01940319091071a2d3459d8b45167a2d4c0df82b305de03a422687ed0d051bc605b8b41212119f60a68023804a00660318023003222520a6c49d029a02dc5a58396893b158c01280c500c6127433e86f0812323840484363804a008c00c811d03b20194031814f198202dc1c0806318ea321c0d980e9071a338c15982ef214a1c9c1b1449d80c6008c00c849c804b009405b8563002e22661c68672804b02dc1a880650032009433690b117c62d2c12e8bf690a3197420f468d87fe38e22b1c0b7093707fc2b143f18a4a442205bc8610d1a21ac05b849b063a21ec1f887d10e72214400b88739a820e0a346c0b709360c74346887b1196126c2b181d910a2340c3e88739070a20ce1ab8d368d1b21cc2e588ca8937126c46545658772191224ec11d02a1)) (q (ReplayFast.packedGroup 6 0x192441d84730bf3152c39944fd8c06024224fc34f0f75127621f8203947a080c50e431f8fc6127a101c20301220c7c6da8609069613f42f9867d107a248c3b889d70bf212744ed45f98c6a367227ec203063e18240488db50cc623344ab877115ea077c57a8ae509aa13f429b85f88ee319ac2728d650aee15143d98c3a8c131eec048431f84060c7c31387710c12029431a8a3510cb147420f4771812236d44974609814a28d44358a38863f02440a0831f014a28c4519892f0c6e146420f449f9d52039a101c091146e127c2f98203136217bc3044717910a083c3b841ab89aa06aa304cf591416013449781091466056c38b4203946e127c1018608893f28dc0488865110e18c424f817906aa37f4437449f893e21ba286c3550cd9127e497850d022e12043418a31093e2256026863707723182443c86510f70244318814106aa3b8a432c09104062194417886f814a28d464c8a3090d7235c67748659eb224ba101c20310c307b42b8c5450ae117e657a85f915c91dde3bb850090bb12fc06846098c1219f2422c541118d20c680980d0905f147451a482d9282147453f482783ae37a41bf48178cee072412140c186d6030440641779d8205dc3c4c5470ce91d660bb8f288e2f28d45188b2f146500de65e80368e1b389c51a450d946a145451944b386a63f7a236caf709aa2b9a1c2c61f0c461d620a0c53309ca35c2048c14101223fdc048814106d230ea0bdcc730e6505065178a1d028212cc0bd42f58f3a1bec768417b8e2e18b404881411eae19042368a370a1a149c87582f502f619f217ac52705ea0294332871113620e141dc8447102e2602286c7f90e1a17bc286470d8c5a3d5c17a80a50f561e2451a8a3114661c3449747f98c821ca43398e2906f233f42a64017802e1fe240cc017104d121e00b84868d67005c3594113802e044a097c017025d0f7600b83dc81cf005c0734037802e00da40ac0171cc5161e00b8586901f005c58142c5802e0b12406c0171ed107c600b81f0900b005c45e4803802e3922170c01705c11fb600b901a8fd7005c8ae47c1802e45223d9c017101d1e2e00b901883f3005c0fc4733802e3cfa068c01701a100d600b80348e4f005c76e47178282024451b8727147a1c5c2f985ef009a26c4394d0db04e6188430c85e91e3a0484338470d83be2b620a0c017012205043208ea909e214b43ff87e301cd050651e870d0e52093c0a04729946e1c5c2f985ef1362080c0264717814a17b4518470d946e02441a69177002e0d3477185630c2e1844309869b1d6a3aa47b686730bce034419d8f3a896723c451a444983b23dca0d5c5390bf1024651780910a4e28dc25981ab141611b42e48caf0da228c451c863b08ee26042bd80a5136227dc36282d71f1506ae5178a37141606ac04884b30e2e1c3451a8a3101c22874266892f03be112238bc109012106ae51784b3012214a4889846d0e1a28dc51a851b03551c362a08e28896728bc04884b301221c340648563094611b438b470d81221ca4259c1090e6611b444d8a37147a0bd4052804d0bde1c32084c0171b0e10b4084868309664062399c541110a175a394c09108da158c12786830e2f28dc51e889b0e2e1c9e28d8a348e2f19f4052870d8f7a1f243868a31014a18dc11a470d8f662b8a341c42d04a63a2410f86190b45194e78685c08193005c1a885291b0e19b430880c88213005c06780bd019a042227ec6770ce20d5c3248b5115010e162f980a51a0e11dc51842f58a3e146c4aa417f85ae1b4c1ac82f51b8e0e14076817f02be1b3429044a38a8231ea127c541049e07b2048c46d012213f444486d10b92282c3298ad715b6254453c8add09461c1a329ca0b012213f4368846d146e17245198889076a194c23c892f0e0e28e2329c889128226442e4865315050ed632083b48ca729fc1668a7b13860f9474086c489fb28bc27e8653141628cc50e892f146a056c47886828d1715ec34547078af618f473388a08d3f2bdc541871d12b11a2e16b863d0c1e1b4a329c4fd01221904316852d0cda3db41aa8e290ae3005c3ff8547203113f6048862d08da3bdc51b8a330a2e06ae05289b10b9217cc51c87bd0f2e236a048ca2f012206ac44d84cb0a5a3f320d5c1ab012211b4052868b09fa25842b88aed15e627542f987bd0f921b443298a7c8ae328f423680910356282c34584fd12c211e451b892f0d3e1b442b8469f8c7226c42f9882e8ae302944e185f3059615c43e385371ed61c5a27eca33147a0244505868b146e11e4236892f0da227dc31c81ff1f2614dc27e88a106ae15ec44b8a388d1728cc0d5846d147a28dc34f85f3136110fe3ff843e8b670dac186443f802e0d4429a866d0c223db438285471e7d06ae166809081c317bc0264091945e282c04880e10356226c4b0846d014a10fc5768af3156e275457589530be641940ef87c70b66203221fc46d014a11e43458707157e272c55c894b0be641942b887c70a6e10fa383c70d0be6248c4eb815b0e0e14e44e9470d947a11e405287bd0fb21f243c68f6b0ca61c3438b85371e8624ba38bc8850ce21924541470d814a255457b86f19c5a15c2345cabb15ea255c0ad87070a722b920d5ca3301c20244236889b0d161bc42f989df13ae06ac4e946f1947a1a7e28b8479014a358c3eb87bd0772) (ReplayFast.packedGroup 6 0x193c3e3892d144e178c50f471b89d218fe2fa871b12d6186c2418f0b0ce10f3e2f7841e83b7076c1e7863f028207d442086391566193c3e3862f0cb6189c2e1858d12263e4c2a087ad0f7215fc51446c785da170c514463f8282287a1e7c3cf0cb618e431386510f8e18fc5108a2709a211dc2be802712261ee231fc6390f4a289c51084d110450f3e0ed8841079e050455943cf8c720f3c2e3864f0f8e1e5449e45c783ea37ea1e7c117143d076e51281db0d8e18bc31c863f015a196c50f82350be214d41e78ef513990f3e2f886390c9e1f143b787cd0f4611dc45d89cb0b860bb44e741db944a1b1c31c863f015a193c3e3865b0c4e171c50f8235079e17c40ed888b139a23444e446c78c7e264c31c80ad0c9e1f1c3d287950c4e2b145648acd0d8e11dc2be88491ace0fdc1dc8223153e12cc01349938c7e264a45dc0a11175264e51386390cb617bc11a8a1e8c7f18fc7438ed48c7f264c51286390c9e1f1c3bc811707a636941f884751446288429c863e932718e432787c70f2a3d6449e4543879a150c3dd474387721d0a4c8c639131b196c20f496d8ca21f1c3d285ef0afa31843fa8ee892b308b42d4459d87921672291c6550f92196c313852292af14d470c49559e162c324a9c57f12a309044a5c3e30b69250e1208a289283147445a493d944e359c491c97f044e26ba48ec627117a148a48ac51b13fd244e16b8a08904717bc41142ed88ee18e41764823991215f483487f584460ee425945e38bde35f2085c0df02150bb62bf8c7d07c616d417685068a871fd486186ef0e55148e49485e313fd0dce291854285870dcc16140c186d2030217bc63505ed081e2fe8206876711841d9429d81b60a72031c1cf00c502de1a580b68d5b149c35646bb80f2208a183c3070d751a1624186848c7f145431f48bb8a3622ea181c6290605085e2f98216846b146c11a424981da0922103c661040d241682989048f531ea44f645618bde1582481cccf0bed203e707880e896712cc4f28c6a8acb15946d547a993a21ea426f89e28c0320a43008d2c891f189c2be8c61091e1a1a47bc95d0a322c02479c5150a3a25b2478c8f10a3e145c4a348f1950e14644a147c19512146c54b437786f20ddc3e0448989122b02477c1fb0a5e3c9c0788f2891db022c7348a4c91d7299428d8a4691b3055446c8b5891d327a44f548e193fe136c4fc48dd89b6335a46dc6370c722a4246cc15701de055246bc6390c6a2a6a468c57f00b1233e0538ee28a1f2c3428748cd809a288450789b5187e27ea465cd01192105b6293816c918f19946cf48878c6a221a462cd31148d230654c84db1515150e0f78542917b22f44e285ef138d22f62f885f31539228632d85f10f79227e52284d114a1221e31b86391525076e56985f1139d05de0ed817690f701342f889b28933181c24c414f8272053a437c4d709ba2c12435c26321290e6e0a4814b0735216e0658de8908b12fc324852b0f121394073483d8c6e18d452948318a8a0342413d06f0ce1201e527909914851f963248c6e83e307c40d644fd89fa24c428e8a428d171f9434545438a8615ca056c0ad1592134456247f9817a033410047898c920df43c4472189b62c1a383c1ff1ffd127632f849c843f087c2f447018902149423346f18476147482746cb8c62120431242ff82a20bfc0ab469f8c621c9c40a468b934213544d1437b86f603421b8c37106e60342256c531096212b425583c70d6512c629884830e4e1acc1ea84b08cfb14cc30f8113095919966a3804c8c133d142bb41f98a5e07e42bb45fb83be24ca2eec41b0bf500de08b803689fb147c36541ab8a2a06aa27cc65f0595129627787e31061078629181e0824f0d9c093449f8a3e145c4b6410182d2040224ec65b15610e264038ada84070d4c05085350351029632990ae812302441018f7701490ce633982fb8c6214c47674283843a0a0a161c2db03aa07443808318814b080c04882fb0c620b0c29290eb071236d4275910d0672029218fc6291be10bee101809105860bec18f8db50ff2029651b867d146a24bc50e851d0c5202940ef84f90cc90c7e101809109d60b0c320852b10b60c7a17dc2c3193e0242161c2030122372c1618091040612742408e6b05f51276101849d0c8219cc4138e28893b0b0c43d42fb86aa0822161c091040628dc16190530c8211cc3c5854b11ca073c25242c39b960b0c7ac85c9141624bc4fb8a3302b6127c24e82fa89db1534338449f8d3e2af224ec15b0c521d1c383847b15690bee31480a5132e26444cc899d08f61a2a161c57105850bae2b88e2883bb19cc33b861d0c3207741a04203947a080c17583490c110bae51b82eb093e19f443585d685d7080c04884ed05d628cc829877085d713b41758a370406127417d8a350a3a27dc4d880a50c721c342ee42fb81220bec51944ed84061b445058a370c4e029424e815b0a3227dc3eb8fbb06520d5c44b8d051471127649784fd04050bae51b820314161274175883b108a20f2175c09109da27dc16b86f105d61c84519486b8c8e15762c5855d215d1bc60848a3289db18c42958f1713aa1504276449d9416127449786f108f628c2378c627014a1bc42eb472184c612042a08b470bf6056420d832d0e42323241ec64910763db42a38732893f024424f82028ee3))) (q (q (ReplayFast.packedGroup 6 0x124e013865b116a17bc45e8a77152e2a4431b8f591b3a2522248c6e912f50f0e70b8650860719443e387c90f2a0c0a150c22f002d009e013804c845719443e387a50f2a15f463087f51acd012e593851912e9009e32680270096132c15082e91e4208aa176c2ed09ba135c51f42ed9462134451742e98a5a125c0a083d30642124c6c442a18542174438642a189be32120bfc4df09ae2c82025c02702fe012c150822b90c217442e186390ca21f343d187c70cb608ac2d88d7d0be20bb44da422b948e08ac1e1857f0b690a86025817f004e18e432887c50ede1f1c38f864d023f07d4296862f108216347c98e191906233429b85450b8615040e381a118a6047c26284c908ee08aa077c57f129502b606e806c809705fc01385db0096174432d84fd084217c44da85c305d9012e2ed817f004e18bc31c80ad0ca21f3c3c687c50ede1c4c3e387670c9a0a1c27e85d109ea0c842e182a11d36012c11785751cf203bc0818153023e0f0c24882e914ca24ec5298a3903be141c1fd8ee685d331f412082e913122d5448d43c39306090452340ef8c9a13d427e88071b421bfc08e80ef07e6376c75182ef04562d443f785fa85430ee47be8ea3045639a44768a53130a149c7ec85c6845728fc51783e3148d012e72885c30c5e165c2d48e9b0c3e1864150804b11523a8c73c839f040a08ac375873f07860fec75645b18b6224ba2edc17f004e18bc31c80ad0ca21f1c38f865b0a6a174470c85c31eae0d4c46682ed083e112443585579366146c4dc42ed8c7219443e2876f0f9a1e8c2f8887b137a0bb44d844938bc6111a0bfc17f09ca009c1e981911e0a362424b8fa682ff009c31c80ad0ca21f3c3c687cd0f461f1c36b864d0b8605fc2498dab0bea20bc2d8851d0aae293a2d8c9331276254c48d44938b8614c4317865b0c72124c20f85f10b62293c4da81df1946171e8758a0e8b63170c298862f0c7219443e7878d0f9a1e8c3e386d70c4e155c2d889b914ca29642bf847b07ee194a2d8cf4303be14e465189b721d628422abc3d30b8614c42fa848107e2040c0c28a3514ca254c4c441859e861b0c0c244938c5e18e432d8933127615fc2e8841f125e17c42d889210bb643ac84a892a82ff0f4c29881171c323694839861b090a111c8168c5316b2213c33a402782fe009c44f86390cb617bc63085570926107a2abc5ef0cb6155c21089310a32290420584cb03c1155e51f84d7145e2104205c8dd147e1354521438990de0e22013c17f0c7202b432887c70cb6102c0138557127229146be88611a8d155e31c86510f8e223c28985ef0cb618e464981d91ffe155c6be8829125d155e49885191ec22902013c40b004e123c6a3402782fe009c522840b03ea196c21085171ec2296a247c353119d009e205817f015a210431c86510f8e1e944118027012220a44d9886b1419102e0bf8639015a19443e7878d0f8e1d9c24784fd111e24e45318a510d9229140638f43194606ac1dc8537142a296c20585270879123e247817f14c6294452284770aae22ec6a3455794c6146c4c8448f82fe18e4056865b0bde107c31c86510f8e1e943e2865b10461a6c22482d710d6123c4d94449941a146c5094195822e171a0bfc639015a19443e8873902fe065426584490c7219443e887390cb61a1c47485f1070e10842ab8a628d0f132c32d86390bde15f46308ee908420ee482785150c8a388a0cac639015a19443e88739032a159627284499cbe06420cac17f0c7202b432887c70cb6189c0ca84490cca298c83289388893196c31c85ef19121bc42104195911606544dd886b1429065632d85ef0d8e10820bfc631015a05fc26581950a5643ac2b28a1503220d6422445658a56132c31c86510f8e1e543e286270bde318434388d107720b5c26b872b141506560bf8f59099618fc2b2417f82fe13942b88d6482ff02b47ac817f0c621b242988ca321d628520bfc0ad1eb218c431c86510f9a1e8c83483b9111e144c6d58f2b0bea12041f8882f022204640bf851d032a24ca0bfc4f70a2618c424686390ca21f4439c87c70e3e05fc329d0eb14250656289851d12361734875893b08ce0f740ca86470ca5234631c86510f8e1e543e286270bde1a1c16b8a0e905f20bc49745658c72132c45c8c610aca223a45cc8b91b4e2c7a45cc4d70121223e32d85ef08411b1e08b86390ca21f1c313857d20d20ee46d283f108ea0fdc5098515142112c61dc83f0892f41e483384b11fe5076e4108f450acd02b624b80ad03b6196c31c86510f8e1b1c44789af0be2287c6be892c911f076c05684970d8e139444784810d123cca363ca211172287c26885d10d8d22e648985c3111e11d430f8c7d07b222e48338726911f13947f947ad875a1062244c7ad0911125e46881db0cb618e432887c7144e223c63085ef1442287c24b85ec911f1d9c4968a21111e287a468c0ad03b62342343c65b0afa166c6ec8686922714ac31890eb12251cae29584e50956120c20c872b0b9641ba468c4e50c7219443e3865b0c4e289c2f78c61125a1eac1dc85190c8a288a056c0ad03b62342363c6390c9e1f143b787cd0f46288450e86c7143d234646886391daa193c3e687a3144228742e18a2912a625fa468c6390cb624b45128a270a3a0f3a2f1cf811f4e159a056c5d103b6196c31c871b015a) (ReplayFast.packedGroup 6 0x8d427e8421103d183e19c865b0afa208c70b8629113e0dcc3fa89b3141a28fc52082d702b611ec30747f58afa18a43fa82d7135a283c268864f0f8e223c4be47f58cb621dc50789b5149a213c23c860f8c1e1fd244fce17135627e44fd84d10c9e1f1c4bd888f8f2a3fd2411ce17125624a4498893305ae21da37bc49b01210ce6166833884af1d2c314892b125224d449d893305ae095a19cc8231b52013437b810906721d2c6d5861b0c663274353864f0f8e0b2c49089ad136e056c44f46f79b521bda416c3490a5a19b430890d69047208c416886f009920b63ff81ee90471bdc11a804d09fa207c31c81090e961ba444785f30fdd207e4d588e113e627fc2f9865f128108d6490892b125224c449b85f30cbe08d237bc08903df1bdc0f7839102f51bde7c9852d1f1e1514399437386e61ffc29682d10f0e109439940b7885a02bc05b861f020917fe1df882c8bfb00c40b945db89aa0e3a1bdc7890c9219c469b854506f5130e32487891b0e130a2c8c58b10290afe7eb82bf10450c2629b835706110c0e31383030bfe17f46f8458f8dee0132218c4810861073629681cc88cb0f4c23242218b1e08821d9c61f0765120e2c885da80cb120c03241f19c0e07c23bbc5190eed1f961b587e48e9f06e440f470389b61c0a04ac09500c5002e821800a8d5709cc355874e9153098c509489f937226d459789b6911f26ac4d689bd136a26cc16b857b10ed214642889869107081c20f82270cba26da43bc62709a221da374c8230d671edc7eb41278636049a2ddc6310b75081e10386e9083d12666bb86f4870b1acc1f842838c4e0a0c3e3864f0bfa2c2a141c7670931046e299801d023635aa110c2dd04410a06325836505020a0c06783848eb307ec29788ef0eb121ee16b832c90df0d241b481dc90d726c426f89b890c33e3c0bd484f949a056c49947b58a6e3d92353c84f09be389a047c0d9011d0a561a58273052908a611486a70f69213e52784d71469182676486089083105c27a449989321eaa3edc4530fb520be7648fea905b137404547ad8f5a430a414c37d06f5208e32385cb014b162c052481d884e0342385c2910e160e0a0b2c16502e5201e79c80d08feb0b5c80847ef8fde22d22dcc21d0b711fc61b688968fdf1bac20f4395872a257423d895e872b11e423b896684af11ec74c4017872a005a10dc257057e086c2f347bf8bd2179430c85a28f33450422a404b91e6012a2d1c5a307530ea4339472b847219ca33ac175039e074433a41318a9604c21d4d0810ce1082e1d4820a8e27021405a87868d87414c36146e98bfe182a28fc6e90a3e14644f0470d8f5a10f2378c4fb1b9e11e458246eb8c6a18e446046e9924a145c49346c78a362aba361c3630d951a366368e1508121a3234dc3cd11fd1a1e19f81cf0689194e28b851f12cd159e72b8566876f188c1db42658b2209942ed460b8c523382218c0310a4a10c46ea45fb8cba197c55545eb91aa238c48884cd11e9178e0e08e0a8bb710ac2f545c78b4e175a11ac639046916c601883da883b10742d845238a4632e2232c46520f21c9a2ddc52b1e2d16d67eb855f0bad16c6751900f19b5148e73984031ced14862f385e9010a0d8a283ccb71cc2100c72d44c980aa0f6a258ce4d0806393a24fcadf164a2c642678afe8923221c6cf4433872223621cec5bb0745000e01d8039000508ae1ce822b103a336220ec41d19b2100466a441d880a3b821dbc621076d0ba68368e288457220c1fd8cd280e718a403941e18c561efc3cc83bf0b36182c6834017802e41ca0e6c5710ae5005e83c83d30a623bc4223804f002e419c05180bd08663cba073c52d0f1219243ff84bf01cd06ae0d589350a2e24c20d5c51f0a3229020cac49f161e14644b14185884635920bbc5210e76107208fc2db0d5a200a013c04d023e06140ca80270356093c478411f830a05dc0ca81f50c9a170c0c88887099619443e387c50e3e1dbc08f41ab804e196c11585f1135621840c241958c9a061427282e902ef05dc0138a0082ef009c0bb83c30f8e1e542488d6682ef06540d58027030a05dc4fc851f125105de28981f512da02846fd83530c6618dc0d4810f150a05dc28b816b151906560d58185004e13940ca84b10c6e25140f08519039912c60c284e518c20ee488e8645090635947858fe28457385c20f41ab804e061432d81ab10c222f20d5ce11083d06160c2802703561314013822b13fe14744944493a0f241cc88181110232161a115c3d3022e0fc425889fc83570614013822b03560614013865b0caa1f1c3e4891d0962124c262c91513f1124e08b8492896314544ff449394021e5442484b113f906ae0c28027035608ae47089ff09be145428e822b128e17d4416422b9d0e3b4a0d5c6630a46198c70b822b140106160c281ab004e196c47088b5098a124c4ff44c58be2009c4d5449391c219543e8873913ea320c150cd4b125108fe2938e188357061401388e1004e196c31386550f8e1eac2f78a00830b009c24981850ba23b4a0c2c02713fe009c32d8493116a17c44d580270caa1f3c3c687c70dae41e41e9853120ce125c26284c9035606144fd41ab854208fa0c2c5310206128449481df030a06ac4fe44c9804e27d2262c3d30fe1124e013865b0926131454b85ef151e107a262c4d513f5)) (q (ReplayFast.packedGroup 6 0x194406486730f8e155c1ab871f1d8516f627e851320e91646236888909f9155e599851b162d141e3638aa687d30fa4531447f82d611fa23ec5570ac613f21f4c51b14890b2e165888a87b3287c28d8a2486cf133c70f41dd884e110a0ddc1b5037637ca038c62103ba0cdc2f340478a663862003c45b0b5e01c40238015000e40941f4427b84f60d9c655840119590d9e20184051c7d09ee71c8ca7081a38ea093ceb119be100c753401199ea229c13c801105a220640934011884e0d24453827b05b642bc1ec83670bca0c6c008405780ae1102215c98f1f9627021fbc35112ad0a562c2829500b90f7626580e686bb165c048431f8a0e32d4206840119650a061f587890eb60342128c22f045a00d2001c00300d9044e7278cd91cee3a84758825d135104064918a26814b3c7c85f90c2805b00b4054864b014902a612b8026814b00b431880a5090216f48298cbd004e02a4128881481530294829802d0b7a009c2408cbd0c420f740898100814b00b42d580a50c3e15e4140867d022602a41dc802d099611f4424804c850314cc3ff8f2b191e0ee41a9834d107e04ac1fb831e84a30f1c6d240a58a6640840528cbd021e18c440a83c70d0a111c0d0866c814b00b429985971b664084087872704a2408c4b58db30a664084393863106ba1b741408233044100b66da810f0b16423c8578fd71d1210ac01687b70b22172c05245918c6232f42c8402d8b161f841a9802d0d3d029630d80a4813b02747f840afa2021884057445988961f721fdc3fb08d10d7e3608f9f097a1164853835e8c0f00fc036902701b6389210ace4704290ebe1d788268b6300742d845ff857a3d2a2f6c2671e951626633858908062042030c05b00c233522f1d06d0ce1177e16f8f408b1320ac6fc882b1a7a35fa1ecd1751d5e0cfa1bdc77909f509962c4895883eb187c1ec8726834718b477b40ff83ea3d846e886490c5e0dec2c28265012e240445788030416189407f81a28bbb18bc32486730abe19c487e837d06ea3c0c23085a38a0a15322cdc6370c6a2c822ccc5851d1103ee12a8e4701f50f261e483d71005103e1f18c4f081e1daa28fc597209e146c2ab8227130512a64c38227136d120e0ad8a6088ef02f4213878688af0efc22b446d94d2146c525446788ee133c696445787c618ec3b284558a6e19c204dc09b0b3510fe23b87b48137181c04d879a885f29a44518a4a826714c421e4101826604021fbc86d0a2a21a21b9c51d0a2a13544b3417f884e087a0bbc0970845046e0bf846c81371db4357402d8136046a00dc01b005a0f6c795410f821e158c06341158c36187c0bb410f84ae009c0638115021e165c3268257004e031c08a87ff0dd2208467e83730bae450c20b8673115e18643f685e6822b031c12b80270a6a208467e8115069a3d5c62881dd0c2642742f38ea9225612a208ac68322861152087c1f50ffe14d41a6858d021e045430982e087870f6c2648e9c813b14d404e8c2882d3120465e8bb702d20d8c74442cb8a6a0d3467b82ca834f35a47468a4282cf12041de410f82ce043c0d343bd8a923dc21bbc727085d095e0638603018e158c06381f304ad06f60de85e31b7106f60dc81bd1bb90ce62a4888484af165c119833904ae031c29a83510c9a0e343368bd117c6413c16883510a6a3144336838d018219c42308c21020e156c4208c228673031c1a8853518a219ca170c23d0bce09ec01a4115822a3a72165c42d158d09ae2f385e504d6207212bc43f018d08360198c5482ef168c2f34161869609cc106809f0132120c03f82e1101e0ddc21385e8818f05dc01380c71b0e05841a582730d5617a41bc84270f1505860bb8027020a031c0b08717110e0b2c19c86510f8e1f4412b87391a950ce65118749165e2882165ca5913fe24dc5128a130c72056c3288f470da505860e68571229e19da084cfd7014e0a6477140c782ee009c1de8105018e0424165816107850b2e4b5869b084e038c410879882c305dc3e887390f9e1e344d78921137221ac1c7410982ee009c1de81050e2e17cc6d5888711062142063c3bd0212172c06386550dd61942063c7c70ece05dc01381050212172c0638887059504261de8177004e04143268597012204243d486550f8e1d9c4d985ff136d04264b0864d0be60ce444d8160820b0424744861f0c32041433943bd82ee009c15f8d870b2e08d4277837399fa14b41b940c79c2e19443e686f90a3e26cc4d58921136e26d44de8979018e19742f685991da10dce0c886090f66186433942cb8be619440d587c70596220c32e8986867317cc32881ab0f8e0b2c181865d077e290211ac64d0bad05de11a86310a623c5c11a8da91c2e0ce42f78177046a0dcc29885ef0cb6107c3288c611b561f1c1dc84810f4a02a4646841b08cd0dce32d837310ca22a44dc43739256098c4904177846a14c43188f17046a36a419c82351c2e19443e387a50b2e17642a1809118c20ef42f7857d0772153c246865b083e17740bb851906e63f8c50889b708361f4a0bbc7a50afa17bc314892b124224cc13183f708f6177c646845702ed177649489f31356146413189fd191a15042ee4235859a0ce432d85ef046a1fd4307863909fa107a3fac3391252248471a891a846b20b411a460f91c225044ff4235859a0ce430785ef0cb6) (q (ReplayFast.packedGroup 6 0xfe400080130d2602b465c40139f3e1b041f380130251001673b8e2101be03c473d803f1ce200a404083f9197200140798d510cf2035c0aa869d03aa1d8c16580f5835e39d2079c0df086e39d4225846b01db1d7434b8faf01d9001665c8e771c4200a404083f902f2035c6a8800502a9035e06f80d6800b05e465c80f11cf600a473c8e7701020fe40c98dff0362331437086df0dca1a5c3678763026e00140af84f71e3203e2078c0291cf239dc04080f102f232e407980f51c4103ce07984c481eb0fe424c855281e703c40bc8e77089e00a473c855101020fe40e084b5197203cc36080f502523884002830481e339dc22780291cf2154404080f11c4204ec6e680f5197203ce1fc80f281eb12d40e086c10f061f5429e8dff09ee0ab2079c0dd089e154480f40f19cee02041fc8cb90dea037c3ae86970cf23ebc6a880ed9f72390a01fc0291cf239dc01f8e7b0aa2113c65c80b5a04e1a743b187dc807f0114012808100520ee401f8e210276373473c8e771972106405a902708c61a4c360873b073a37fc7d182e71e0217ac37f81b720dd00fe65c8e77005239e42ad80df01020fe482690268053020401484151ce500a60408417027e37340a48e211cee32e414e84bd1cf6113406f8bf517f239c401f9027073e36fc34986950d2e1b040768dff0052048421e40ed853a12ec26081b300b6037c03c80ed1f4619fc16c85810f721e0438a82b105e5035e01c9084816b05e40ce80d6810302d404081491c41020665c80811ce239dc16b8e711cee409c34e876301b611a47398f0d0a0d035e3fe8d508103020405ac0251cf23c0444d4081804a020429186e70121020602a802517ee3fec04087511efa160c64586431136330a059c0f501e60e945fb80b48103009402a8ffb010214d46418e79008a2fdc00680cf2126171444d4081804a01547fd8c8302f202046ff8775027e052473d81bd1972373471080db04921bcc35280db00b614d403c804517ee390c06b8d511cfa10dc006812d055602ca040c02500aa3fec04080f10b0e1d3429a819307f9009673b80251cf2074c0f38a3503c639cc0be83a51cee009473c81d30aa2418c73d417d997239dc0128e7903a6078c7398e710c8a06d4813869d0ec611640be41e7881a32e20abc83502ae3c5471083d1055a37fa0f1c0251cf239dc20081d3146212dc6e6813b1c42156c51a41d3804a39e473b83cd1ce2191420c8cb9204e1a743b181b51cfa11443ee41c3889e154484641b78ace072c06887f1040106d62ad85511c423c8c73d402589d239dc2538e7105ae123465c803f204e1a5439e8025078239cc1d0817d9e1a39d20b8c44d011b036485c808c816b3c441f9404588da011473d80e51c4206dc73b8555089e0f7c069846b0ebe1b8c0f181711b26039471080b5017205e40be82f882e339dc0228e7b01ca38842aa844f07be034c02081831662023205ac045053e188c2d6846d053e02d40bc87c31cde03f405c8171067a39940228e7b038639dc22780d31972016c23e82ae816b13f40228e7b036e39dc2aa80d303c6011473d8e7707be1262022c3df1cee0fa405a8e711972181c34a86a1036a011423641b588da02d473883df07d232e430386930e76074c710829f1cee02e40be81b51bfe39d407e817309ee0eaa0e9c8af016b02d465c40f983ce39ca05ac3e91c4239dc05e80b51b9a03e473c815703a639ca0dac1830a35055e25b829c81f30fa407c8e20816b0fa471080b502ae03e63ba8e7301c6112205ac29f017203e409c83071cde0fa471083df016a015409f88031cf206d40bc8751078a0f2c04841b5836a39dc66286e108fa11b21f4c0b5017a02ec3f5439d855a13dc28483ab1ce90a7e23680b5017a11c405d829f0fd6388214fccb900720e7473c847107be39dc2ad81370d2a1a74350876307be39dc06980b9053e02342358d9308960fa228dc2cb1b250be617c8dfe873b038c6a8839d1ce632e473b844d07be034c7fe86788893354465c80391cee11341ef80d308fa1a8c3aa875d08d6153c78d84f701a602e414f808d0d3211221cec471017a2fdc1ce4507922e39d21cec415073a41b2238ce771cf611c42aa84fd81ca3882262c13b1b9911f61ef86970cf111c62368e7b197239dc22783df01a611c41ef867888db038c6a843df9cee02f41fc83df1cf2101c2008e7120a239ca224cd9307d30b2c73a43df8a4602f41ef90bf1ce10f7e73b82d7881232e2165c17902fa37fc07883de83d7190471490810ce5069e22680dd08d61d743a2869703d5032616b82cb019211f40d382630d21069e0d3804c859713f423e8287034e222c22441a788fa0a1c27e81a705961a0a16bc2d709890f667bd8ebd09150b5e16b83d90b9e11b21ecc46d0c5a13f47ab83d908fa0a1c0d3844907d2146c28389888a3711b41ec851b07d218b427e8f570892069c23e82871306141e288850687b323ac1f4847d050e069c28f8761009a359c1ec879c8a0f1a0c02643d98e723a5c06442d781920b5c19cc7d10e723a5a16bc40b0ca903261ec85bd09fa069c23e8287059616441fb80c90b66022412b85070f82155c31c82d704c6315c19c87f10e3e2214196854b02b2201a2dec5bd09fa069c23e828705960d442898c510c120dac3394609834e164423e84fd04ae141c3e088d705ae) (ReplayFast.packedGroup 6 0x132c2ec8355162a0cd4198832100c2005405980b501aa049c7298cdf04ba247a06ac2b50b5e024c539894f03760eea05ace931c9a335471581bb1c0102ce03082371a8a04fc0dd82b30106024c7268cd51bae331c7ae40939206116c2d787f681070acc7588ddf1d4e383422682ef0e9d0206049844680ab0154293805f046638640828081161a143c28583331ac10206293805f00aa08cc70c80810b4e430a040c52700be0154119862f113a041437785a50b86173c04082db197d0206013857501020c8453980830482000a02fc1050a4e017c317889d162a170c01385cf14e60c842e880810106090435c80148107009c5034081804e263a036c25d10f1017e0b6852700da094c02f8b0d08520e9c040889d0dde109402a8083016602d411d80d7004e10ac2a085c90c820eb475480d101aa009c21585c9075a02341d385d50122039434684370992162206ac23b011a175427580911e0241740a3827a816b01b4129805f161a10a41d38c690a4e0354223806d04a6017c5868429074e020444e802702da19b4377842500aa020c05980d901ca02d4337832f0c4a16dc06f8567082e117c376893f0b923cf40a740df8642175432b831f0121036606891411aea3aa206bc05f00da094c5868429074e31a206ac05500da094c02f8527161a10a41d38081113a038c8a080b59c5e0d1a059c5270e2502b62158be2811b413c0ef810080bf01b412980550106149c02f8442810705ac36e80818cd2185c1a2406d810219a4036842d161a1bbc02a80830bea37bc12d821c810701b42168b0d0a9602041a6866900da10b458686ef00aa10a421282b9010609fc00f802f043a047406885270fd6038c22383db082e192409c8150810301b42168527011a2c34377805520921eec3368c510c2e36c4775827505c62d1c2738d6f064202045f1408d8a122c32036cbc30a4e0154036830f00bd020611d842b209e0404009803e80db01b45e1406f967640dc5ad406d8c2a2b1c02a852700bf038c3c340498696012202ac34b0a4e0126053866c808b005c1e9853109ca046403284970083111c0518ccd026500fe0ef88e70caa0d5c39787ce8077090400040318712126c46540299f66337a012c52908fd003e2e485ec800332e400a83f90002364c01d8e7701ba01b434e87630006141a002c01507f232e400780031cea104473b80051ce1005673b80031cea005473883a119720374204835d1c81005600783a507de3df400784631109003e65c85230002364c01d80031cea39cc2298e7701ba311a002d02701ba0932001c0051cee000c0128e728007000c7388cb9204e1a743b180dd00060fec7384003800a00046c984371aa200fc7398e77005203640c181811c4237fc65c852300061a4c0a18dcd06be01bc73d4005800200146a884371ce2364c0078dff01d639dc0008d931cf232e481386951f1a0432007c0051aa2021402280411cf6118428481d101a2003c0bc87f302ea007401880fd01460e9c15e890c801f39dc73c80051aa2010473d84610a1210dc73884070002364c24a804903a2011404280d1001e373407490410d6e1afc37e8f9f0e7e215c73984b90782005402a8741031a38842ad810a80ab1764155832304f209a4732400f808239ec0028d511d3e212a002c0011b26001402a8e20800b00046c980051bfe06040144005808239ec2848cb91cf20014739840508c2035473b802902f2212c783800f1b9900160208e7b197200040028dff005205e44258152800b00046c9818100be0012007c4b7089a01145fb854f010239ec284812f0ad21d04155800f037e19b41998e6e810311341af901e80ab060c01440419cf200046c98cb90076070c73b4029805239e473b80011b26010402a8e750896079c046405580aa017c65c80058002364c020800480ab00a473c8e770002364c0208e73080205c2014c0011b26010465c8029000900fe2088f0c805339dc65c87fd1ce203641fc852300be3e5c8a286a90ec611bc2a78f7d0b920e9435a84f4804b10547864001800239c473b8cb9004a0152000ccb91cee00a46a880811cf2103433c869d0ec60354000854f004a11aa014c0811cf200a473b8cb901ba10340768e77010239e4000854f01ba103401f4081800214b404080ad09c2129c2b640ad800214b404080ad087a13bc78640ad8052020420880b30ea102060228001005232e42a78e73010239dc291844d01ba015473881a708d616ac3ae86970cf23ebc6a88e43195214b42d382a72092175a040c4ef00010156000854f016900a60148d51000206845fb8ee2807f10dc07a4029800205e40148e71197200fc7108e7701ae14bc2bb88430eea148a01fc0291ce205e4000818b03d207ec6ff84c51972035402d80771cee015401f844d089639cc73a84131e19015665c80d5210500fe0dc86c10d9a1e3c7d1815d05560d6c173832306fe39ba014c17919721ff473b4013881610ba002c67901aa3e1a000ce77005239e4000855b1c4204ec6e68e77005239e40788e7b01020fe40098e73096e32e40ab883509ee3c541e88dff0a1209f473a40019cee001409d8dcd000200962288e7c800300fc73880291cf2020400084b7082639ca000c005007e39c402a8025002639cc00081b91bfe062c46f4013807e39c42098080800300a473c8e770102))))) (q (q (q (ReplayFast.packedGroup 6 0x4b432e865b014a04ba09cc0a515c104de005812d825a102a020c53100ca005c1e981190c8a0102096c6a7099618fa022c12d09962ba4022412f963a13445884045825e06ac0228597025a04dc26b8138826f04bc499851914990116097812d026e04ec0a3804512d1051e09d8519008a2c6a09dc65311ed04de097812d09ae04dc02281398a86024209bc00b032904be052812d899604b400784df09aa0dcc5189119019104b6064800f0253137c26a8e87146102ee05d8f6d03f2049e20b80e31e0904762a3903f1f1d044e06882bd0ce504366b3804c821721bc44540ff899e115a07cc119022210c440186c281eb14b423b40f380aa1a0a078c52702cd03b629383bc81af13441f640d58d7a05ca007c00f059a017a039c5d5001e017c2e48a65131228d436889ff0b9e298c31e834f0412035a02fc00514ca017c2c58e890e2d017e02f8a69004e03b4026800514ca21b407880730b86298c35385ef0c62196c32a88b50f8e36ac3ca80550d5a120442484c707720e12039ca350192290c03980d481e328d40078c830d4e298c01680c90c02290a02fc00500bd03b600285cb14c9035e52183bf0192293c2d0840e800b035c00285d51469001606b800f034624dc0028dab14b219045128a4f01da298c0788a4304120d2c509815b1312372c3a389fe81e3168422b40ed8b9e035e0078563144a29a431a800f0ca21f4439c80ed14c6035c2c2879f20f6017206bca2514d2035c31a86510fa21ce40768a630f8a1dbc52185d1004e28d444d83bb06ae10e4527853706cd03b674b80c681d7013432d8cf081af29a4512800f1eb2035c53180c701bf0ce468140d99a6e0df43c540d7801e02ae318853107a61d5c2494015896232c2007c00f000629a42e78a63015629944dc89890d8a1e7438885f3209e005414882610bd1003e0018a690b9e298c0558a6513722624362879d0df608cc82785d5222a003c4ff825f063a21e206ac5c314c502ae00185c914d100560018a69002a017e2e48a64802b017c0268a63209e005467280d91425017e00185cf14d100564dc85111311003e2cb89b91312413c17a86c4800726e406f8a65001e000c53185f3002a013406a865b0c6a356c20f822300be36aa00ac00f0006298c06389b90be6037c5328635162a284c32f841f015636ac1dc8f2c8007037c532801501ae157c43786d121fa3b644ff89890482000c1c9805c81af005406f864d01ae29942af8b151db227fc4c483210075035e00a800f06aa01762af8e1921fa10d48ab805c802b003c06f8a650c6a26e4026865b0be2035c20f85131b56005470c40d781be2994026857f0c6a17440758a3501ae193c3e687a30da227fc4c48951149d03ae026800f126e037c53286351372174407680eb0f8e1a9c32740ed946a037c532864d0da236a44ff89891ef615d444d8a4f09ea0fcc12087e881d71e9438f857f0be2196c31a862714261b443478263065a1ee42f0815902b611d420d90c114b1003e06f8a650c6a26e400785f30be2298c026855f0b32161404e8a59220616a406b8a4307721562007c0df14ca003c07580c901da1614881809d0abd03b6075851301be299431a86510fa21ce483a8a251d2e009a075c0df14ca18d407580ed131a0132076c5850abe027406b805d22060ee41418a4281d7298c8278206801f003c53140df8b86298c06f82bf0151037e2e18a631372413c2f986d1112e28941ab83750e16284c22e858e81ab26e402685f10cb603540648dab14c601342be89b91426098c2f885250902037c3d385e108361c042578895149d037e02687c90f2e21241dc8d950c89036644580551b55035e265864d0ba21d4c44d400fa09e356a002c005063a3c0426580050baa28d42e78a630b9229943208a4f1b96032422b8a42800b26242e48a6513fe003c12080d7000a3c0206bc9890b9229944ff82410c7a175451a85cf14c601545098657119228947cc87190f46173452740d5883e18dc52740b98d72000205acf570c2609aa059c62f1e2d0296251824e81471bbc33840938da20892041c05512a901b632e88b480c322cc6768026801b169c1db8250801700340058f93039a3d8421180610da212fc7f540618a5a00342e7819100163e4c0e68f6100523f8c1eb85a708461514317866d014a3e3c2e187ff0a9e1ae4030873301c645041908027014600045398179033216bc05a40618b861ae4005800d1f2607347b085cf00523f8c2d381910a8a14b4317866d014a3e3c3ff854f00c219bc0bd8321004e000475581131ca63a9c66f81270fb501860068f9300163d84211852d1f1e15140e687ff0ce61ccc071914080530bc4785400d8c5e00342d3852d1e0a40b4336400d8b9e003200ac05506a900360ff85c3001600342b585d120da005469b80270d720c84539841d000200a4036899e802b07f400681ff0ae24502006c1ff03da002e317852d0cda161483d800b0a5a18bc1cb85851d923d12005c5851d9218bc296866d002a0a9400580e3001a16a41eb80a2802b1614764852d1232077400a8f8f01a100562968443085a3e4c0c88f050eea0f4c2c285d11d9218bc33689190bb2153c05c80d3059e0b442e1855f22ea173c2d380b302f216340cb80ff192e00bc8a183210272018400a87df016a020c15a80928107020c74a40b3a2ea) (ReplayFast.packedGroup 6 0x2c2ee85850c9a0c8476481da8253002c2af805d22aa16fc1aa411b89be290a07cc0f90caa1b4409440f98da2194431a86370caa193407c889b0b961c842cd40f98caa051c6c38b150996194431a86330292046c2ae87171eb203e488641498ca2172c41e41298c923db426581471b0e19cc3d9819080f7136403d81e08007000c15840ff80060c5a07bc00b0bad037e1ea8726817745b46f640638b2e018c11985c90952018c01d83f914ba26dc2f991210f3a1bec4c38ed113fa0c741748014810b083c4424063859a0bac0d18641010a018c33981d71c5102be650865704f502162cb807f010a361c47c8ccb101223f4335851d0e861112031c2eb034600ec1fc86410b2e18b42e4878b1c5238747a584630ff202bc2f4905f0532018c14d862120921eec22083610a2616244b3895f01fe25ba057c03b0f160bac0d187f91c52118c70e80af088202ec33584428177068c01d83f90b2e41243dd85130b621d440b9858912ce257c2338970815f18b4747824b0137195c115406b80d6391c142407b877e1814330809a807700ec03d80910baa298203dca330ba6298201dca330076174403d8a5b059a02ba03dc00b0ded00ee01d807b0122288c50885cb0176037c52e40bb821e2a542e58b2d05ee269a05bc4bf0c9214d481087891eda02ec068403b80f6024401d8b15004d02be03689b680fb14b4252403b8c9a172c58a821b021e0c8401d407b8ba228ca01dca95165a00ec4d3407982e603dc03a40778a9217e203ac6111e9d011e2a487ea803b05d40b9801d0291009604c88aa80330064751400380ea000c3e386510c6e218a001c02500f201ec31886d700ea000c2c6800b10e22c540634003906e04a403a800300da05440238870804b01e403d87790dae01dc094838100ea01f402f8151004a218c057886680fb0d2c7994047869a011a03dc07d02b201dc05b80798e3e04a403c807b109a1b4c1958833108d01f63bc807701e601f203bc12900ee1f4439c8c6300ea04a41c08d37004d04a60b28075025218e40ae41298252057a0b2c6d110a5057e328807482bb04a4429807504ae22442e18d0310e904a6429812900aa0d243dd87c702b31de403e415385e2020a094c7c70da2054a03ec07900fa04a20a9c71f00f201ec423887b109904a642f90cb10cd01de03a80450ca901d6094885302a620dc40d807500f201dc03d815902ba0a4c3318681030d056603a887d03be01cc0ac8227001621c20acc07700f60a3c0ac815d834a1cd41c3415980ea01dc03d828f0e1e1b6486987091e9201e403e81d9001e029443390cb1b06217a03ac0750ff5055629c8ed708f618ec1f184d31ab9054e03a87fb02a60554094807900fa01dc4338853001e218c0ef847b0eed054e0aa807502a6219c28c87fa82a721f40aa807900fa054c29584e30ade14dc0ac877f09fe219a0acc15310fa18b429590eb00ea04a403c86db0e4a214c0ac86d30516211a0acc07900ee2004718818682a705540a9886700f201f40ac90cb0a0211ec469415990fa0a2c3bf872510fa18b403d88471db6242c426415582aa21f403a8129014a1fec426885300e60d2c86981df1fc21b6442f873721ba05620adcd6f0a0622ca0aac0750ff60554052800e82ab054c43e807900ee01ec86987230daa3eec195835702aa217c0acd0d30db61e44472853710c613347a1415590fa372c42341538252214a03ac87d0252054c7aa8e291e9605640d1815502b617dc0eb8e1d0c8201d404b811282b73874320862d1e96075c2d18f0282b305540908e2882ab068c316815502b23d2c0d1864100f201f403d8e030e560b0410f41598332066a0aacf4b0c8201dc03e807b1aae1aec3168f030582073c10c824282a714bc889883700ee002c43885c910ea15ec3c9881a825304a41da887c8253054c094887d10ce232427584f302aa1dec3b9876910c6216442f847b0a721abc1b388710b8a21d20aac07900fa432c76b88d282a704a443e862d1c961fec28e88c90c823dd4279886310be216408285cf009a119c438412980e6243a057cb2f1dae056420d80ae80db04a432a87c70fa21e5439c806d02a6055474b810e82ab003c28a80c902aa2154511848102d2013442483b91b49054e09486550f8e13e42f988b50cba054c5088157962a043a0a9c5f3025222d432d804d050e03ca036c12902aa054c2f9828700da055c45a865b01e601320abc2870a26032431880550a1901b66d5806d126904a6007815309aa24cc007812908150556368825682a717cc0aa822702a60c0c1dc8153001e055c34588b50cba197c4c3805512f9055e0ab89870cba32644c241578c8a132c45a865b1e5a01320aac5f3040e054e28e800e82a3434c3fd4149901e17f41a1413b8906286a09cc8c5127600fc5144137971219b2097c21304220594792412d852e1eba054c7b30ce50116265812d008a051c05484d7025e16ec09b412f8ea61bda054c4cb008a04ec054812f0ea62942097c147025e0d3c0968137801608ca097c0451e6604b2092c1fd1b0501160a38137006204b409284d1027218dc02283cf025a19340974125825a19340a38125025f126c24f4125826e051c0a4812d028e07fc0978137008a132c0a880a906360dac0928fcc82a31b442108a90829317bc0184147804e04ee1ee812c825f)) (q (ReplayFast.packedGroup 6 0xac0d585c300b1005e027801d07ee00a43178031002e014c25080408063018400e80290c5e008c03485a5006101a605e801c80c300a486b404f80320072018cebd042a0f6441c4029803a002c00e8019004616fc30e802900620d2427387b104fe00bc03c8eeb00c100c631980450c9e1f1c00e809d0192192432380230256013c3f7402987ee007600e83510a6a3144014836f0ce500a600e83510a6a314400e83510f76008c00e8031059a01a444580750a6a00a404483510c9a16fc33680d10ce619c4022838d08c2308c420810680eb0d440fb8f39012e22c41224069806200741a880230a6a19b4779861120be13b2018c01d18fe008c018806906da0da43ac8705012e20c2034c01d03f614bc63f8860806307ec2978c7f06de2182014c5b3003b1b4400e82cd0112008c12b8077009601a401483f900761c5c46b82d10b7e087c0bf841b00ba030430d86770a6e3274018864f0f8e1de4378406980ea00a403484e900521eec1e687ac80d301dc011802907f200ec32e8627019201a407c82cd0f8e19943d54069804601dc03a8029003a095c46b83f900760114327800f0f8e1de449c8069142901de24d802880eb172c014401d86d2225c1668369069200a4011807509ce01dc00e8173005e09fc24d85be80ef008c1668075008a139c01483f9007619740e281d110763e4c12b804b0cca124203ac82d10dd01a61f28a50805308d432386d1112e0da4112805d07d6008c3688257009608d444b83690bf60894323805d059a002445c86651169008e014802320a601da011c0290a4e01a40118549020a01d43898045056e0294064877104ae236c4634075869e332c628805d80ba19ca034c0290a96152402a80230b6601a4044807680d302ec162405d85a22032014c0290a4e334478b40298cee19c4168861b01da0302011c02900460d241b480750ce5008e02280a50046032415b81510b8600ac02cc8870922193c3e3804f910e189c02681490be215fc4d589ad136a01644d9402982a20062011c525016600a2006c023052e003401185a50bcd00360278c83059a008c2d385a50b86002c317800d00ba017c32480ab00d2149c356847320aa0c92034c1470c9201a416a804d027231f4244803f072901a632486250546028c220405d962a013a006c04f162a173c01185d1147a320c005800f10fe170c539804f0b4a08b411786490bc6295c1f1805d05be047c0068a610836055202ec05d190624fc43f862f090e189433a813b03ea13d4709405d8996119444d404f8b9e0b3401185c30aea0c8400080cb01ae320c16680230b4e170c0058069009e28a40078a0314ba285c38e893a809f008c16685c30aea173c190800100ba013c4bf405d859a1744011822f045a035c02e85cf1906002c31a86510f8e003c0a687d10e721c7c36b85a700d2170c2ba832100020564150800e82b309044c3891b12fa077c29f83e0829b132c26d84df08ca287c4c08a7905ee2a8a02ec023059a170c2ba85cf0642017400040d78f3e008c2e185750b9e0b3419080010197009c02eca730087281c120898e8047010c1a582950ba2173c2e182cd001618bc02e82650b5207943108619162a035c1d787bb0642009c44d802314e5017600583d30086173c16682950ba2170c58a80d70642009c35c889b1c12263a021c05d0196173c06b87530ba2002c02e889b059a0c842e18597050e1ae46af8e51000208140218cdb1c1208a2065c5cf01ae1d4c2e8800b11360b341908c830b8602640a680cb019a09641fa8e09083a26020a6c3210299035e2e885cf0016035a02ec5d10b9e002c02e80d7892613d202ec05d0cd6056406b415f8c9211cc06c415d8a9610e20acc64908e6408406c40d78cd6192414c82a50ce2157c0c4405d8b9e002c2e887531136032432485c30bc612fc1668c830c5e35b47a7805d0cea01ac1548e8f013e34dc2d4824b0b0e0d5c30f8a3100761ac408181590776035c50f4159957e2be44ad8aa502a7077c3964151869e08fa0a4c04d137a17c40a4804d0cb6011445a4149801604a406441358c9200fa05fcf59025102f6166802a81271974843404f928627d2015c5cf029200643248b150e5602fc02784bf0b8600ac07d80bd097e002c32480190c5e1ccc7f586710a9a16745e18325076605ba015c02b04aa1f94772404f8c9204d42d3862f0c4608c40278f7b017e2c5404980fb017a00641924135962a18840a8809381263b9207dc4bf01a21b4467e40bf8c92170c09484bf0c5e02fc1be84390a96072c0ea80fb0632091c0a980530269054e3108151879216a20a4c00b02520522099d053070904a61e98531087a1eec1e9809d005200640a983550146369204ec0290032186c1e987bb1b4a04cc0a9835480530f4c30180290a4a0fc422382d11951014e0298230805300a417d86768053006401481328033002c2c2855f0032027443781290b523fc48aa888d0b7d04a61e98018813b00641e980190abe16142d4809d1fe22234094853104f20204169401982a2157c2c2800b003221bc0ac85a922aa16642df41598016173c0a890fd0032174444d855f0b86177476c83ad0c5e171c21a90911d663a8c0008e090b5e262a0a8c5cf001605262e884f48033002c2ee85cf0642157c2e18ed9000243f41d6814914e6174444d80188293) (ReplayFast.packedGroup 6 0x2982017c5cf00c6296a011c5cf14b500762f98cee800f2c5401d8005018e009c4a4889314ee01540038a970e2e235c6ce400585ce031c0028a26800f13942568593005e007c29687e3024a417c01180d0800b18e417380c7000e19443e887390f9e1e3401d893914a2176c2b28004800f0b9c0638027057e29aa001c0a70c5e08cc01c8003000e3c34333801d07f9001e0038003007e18bc316863100a230e42068c3d09ea029c2a7823318822fa40198451007a023a028c003007e18bc31686310806029c119808b17d9001e317828704660a1c00380330c5e00e6316863101162d0a019c003007e199c0198b7508060ff45b94033800618bc31685d70cce0144610803901c6000c01f862f0c2618443348631187217041ff82bb18663fac8b2818f071a0c341e180331f9101460718003007e18bc30986110c62100c02d8ebf0b82063c02882bb07b63fac0198c1d071a0c347e4405b8006199c01ccf0d003b405c21e4007803a0a1c00382b90006199c317862d0c6200e48b285770192226c59b8bef051a22d42154039813a000c31882ed184500761438007010e18c400e803b01390076001862d0c6213d415c86670cd245940a58573035a000c317862d0bae199c30986110c2e19a431883fd088e110c2e085b10fe60d9435980670681001e3338003010e0ff4003803f003a100c609828917d900765a482891685001e5f482891821000e00186d1000e00e42e58258800f000c333862f0e0e007420a80a704660fe40378b4b000230746138be304ba001a00ec61100b60074339406f8006184444c405b8636337461140398592000e3188039057618b404a83f90c5e029c119809105a63fac069808b17922f8c5a18bed16d22fc418082fd00b619e45ce8be50d2e06cc00140398c5a02541fc862f0c6201bc01d807d014e02447f5842b17e20b9c5e48b4317da2da4228807700722fbc2ad908c80fb18bc053823280df02541fc86670c5e184430b82bd014e08cc04882e706223adc18c8fff027a01bc66e807c812b02a405182bd057602543088617201102a61cc8b4b03e60e441cc83f90cce18bc30b86690c6202a45f1904304661af4096853b16de0a1c45f81370f9606045de40a983fe0e441cc83f90cce184430b86690c5a18c466e8c23108210541cd814318363074610813717460c4c1cf844d01ba03a407f8dbf000216ac35c40a3814e3d1203bc62f0c5a08cc215809d16862f240a5814500ed01f65ed8c07185a2fbc06d82b300f90276317862d046602b204ac0a7012318b4190862f0c6208cc5f1808b807610aa044c0e5040101f6102825d212e427a03bcb9d02462e0a01fc03f0b9e024201fc077012200ac51e803f008101de0068090809f045c0f8403f8052024201dc03b056e013c01f803b008203e43e380c90c4e03843d5403f807600fc030c041001a00aa01fc0471272011c0278019007e003c26d807c807f005c01d804f0032290c50f8045007d00ee00b864d008e00a4030804f0032003c3398d870ce20d5c2eb8537027218d432887c70fa21d9c39c807700da031c58a8383143e26bc26d80d908e6109c2f28675007501de0078a450d923f1201dc61f07f200ec03b8dad013e040c358836280ef11045e183b9011600ea030c5c3008e013c00c85cb012201dc030807d802e003c49c803f144d0186030804101f21f1c02780c90c4e03aa030c5cb0122018403e80f90fa21ce43e7878d009e01dc02380170032003c0448a1f071e24c2044c0f90fa21ce43e3871f002e1c0c3068fd70ce62c541308357064e21cc504407d80c203e43e887390f9e1e3402785cb012201dc0238017001e24e41c78a2680c3005c02380c7009e172c0488077001e1b245008a45144e18e45a883091f89011e0308017003219cc33881d72286006403080410ce219cc0eb8d871d520d3403e816b08e6034429480471e6d01f60308041069a0064338867303ae361c02785351eae02d404b861301ca179c04a81a880c3158c0278061162a0064339837d0ce212fc10f846100f303cc2a6407789ba046a03ac49d0f5501862b18627009e032407c87c711160182034c89706ae0eea030c8a50f5600ac332404f809e0064034848f00c101a67b6864d0082361c02940618ffe12fc3c480191eda013c326867101a2016605280b702ee2c5437480f6809f005c02c8019001603e43e887390f8e013c052862710e62c544d78a270be606ac3a587aa80b3006432680410ffe013c07a80538a5a047408980a903220afc09380f6804b0fac05280250501013e00c85710ce1006632086470032004c30c85e5084e3b2407b8d8700f9006600c86470c82175c027849b0025013e32086490c8e01045398321008602e2020c017004d006600580138c9200640878017004e004c31986190082013c32787c70ef2179420d8daf00bd013e00c8649002e00a401340418c92005c01380290c92005c01380c514b500c630c90da80330324320890700321904324864714e6010c35c8001059a0c8200cc641138219243238a730086263c52b863300621e5c3d086c514de00642e8804d01de28f2018c6411382003c3bd803111420132018c64114ae186474485e5104a2982014c00d0031004e3208012804709dc290401d871a10ca00bc2cd009e01140118061025600741fb80170926))) (q (q (ReplayFast.packedGroup 6 0xc44b82bd110a3c6c169403380be182a014c07f0b92172c44b8085110a002c15e80e301a2118c01487bb007213d421d80a880530af4152838b1fd5002e02c803f014a008c055804508f6014c02b84cb00c614b4026800b000a01a401980291e0a3c240e38423078e020c0678f931212205a014c00b0156014c002804d007a00a42be808700be085a034c5171a590166052805309de015a029c053007b0b3401e81cd0ae20b1c40b405380d2002c013805904b6361c0558f6d00a501666c381ef00d23ccc055805880d3361c05580191eda018c0f7805300b32c5402c835480af35940318191030a15c40cf8688802f327c2b18016806b0d2c0068ccb00aa1af4106812f010600d404f8056802f005c026800d000a17bc16680550046197401e890701920d5c77d8040802f05841a58069002e00f4038834b0ba2015434380d5068901a6034800d000901a601f80550046005c01e8069009a3f5c030857b00ea00cc0b082230b3e1e6c3b68e8b001d01d61df803280d300f41ab85d900e9005e01e806906ae0b3419d8273009a196c10180550046327c0068907000a17bc00b8479010200fc2b0800e802f005c5214081859a09bc1ba85cb06423f24030807d8086000203ac0550046013c166804d0cb6003464f8005194a17bc3de8769001e32940028e8b002f287c677801680d3072403a82cd007a01a203ac1c9059a450c32480751eda012c3c54075859a0724034c563011100160028a6e80cf00140474047800a011a021c005008501860028a7280bf0014215404f800a25ca025c00510fd01160028a5680830014516403b800a286a019c005149500b600289e6805300144e04025800a24fa00bc00512c90046324837508720b0c44b82db0696361400680490fce056c04e8172800f00140158784800b0014003864d007600a405c40058022170c01285cb0009004600380090b16423c06c800700223f5c16d86230c96019c69b4011814e001c004858b002e192c02d80f90f8e1de42e1802500fa004401d86cb08aa008c29884850012162c84784750c9642bc33d8da308360b8406f84fb010200cc0254011800e0024325807d002e162c02d85c3005a14b42c5864b0cf61d8411e8011091620bc2d88446805b001c004864b00fa162c847801700b6121433d8da905c220bc05a4017800e042400388130b16192c02d847501f21f1c3bc85c3004a193400480170076121401386cb0a62008c016804b0082028c06f8455013e2c4c222404184e216d2016c53106a6028402740178b1609b42f34007805a003c01d80071eb202c4020400780c20104324803b002e001c022852b0f123db405280390ffe071c1aa8099022501160308017004a00b401d864d159a011402f402d80c200ec0168045008203e43e38779002e00947ac84bf000e01a44a688b715422b2c1f2802301e20b3c414815d01a101a601d864d00bf009c03485d6805b00b402f86650076153c4458041097e03e43e387c90c920094313809300ea008c4828481026203c40598cbd01a20f1c40180970cb21b2c20d85791376010407c87c70f4a009450a87d30099017e094803a805b00ec094803b002e14c40564025804a0414012802d0b2e193401d8717017100b601680250986043a012c0250f7600ea012c10f01f21f1c3ca804d10920ee408682230f4a17bc016857d09660d2c01286ad007619241f884810c8a04cc04a82dd0442052c09f808a804b00b41a7810f01f21f1c3ca804d10920ee42f780b70f92165c326802300be00ec01280b9804e175a05bc02d0b2e332c3358f2a80bf189c049805e816b14c464d402d802e00ec016815706aa1eea059c53300720fc40d08446805b165c326803b004e00b42eb40b18c9a01663ff8058815b001c017408f811e0d4c0798784815713c41758f4b213a0642054c24b083200fa053c0270075000e0018f4e80d7000c03540a380060dda04ec0030bbd025600185b88123000c105408f80063d4a045c003062901f600183a280ef000c1b0406f80060c2a036c00305c9019e0018f0280cb000c838406380063b8a02dc0030c49011e007893f14360f9452b402189d201940108531079a13a4255861f01620464088908f05c100e6001866c805f000c286402780060f3429884e91bc202c408884ab0232186c30f86230e36423c1bb869b004e09c44bb40278e360f3429884e91fae1c32010c08312d5007e00f80210b29001600b80391596005c01c8a770c7200fc0178acd09be193c3e2876f0f8e1de4002803b004e011c0118f5901e5011e26f853908f63b5c7b2841b215e2b42017c017007200bc53b4039940200e431c8017000a00ec01381171172193c3e3871f0ef2361c6da87bf022a106c6d28437008e2aa45098ed702d2008a023c359194634ac1944039802e00be00281410075008e01c8023005d00e6031802f94c2016c01780471eb202fc01c89fd10d201663c483b10a8a016442e405b94c20b9c087802f14c2011c05f8a5a80a3000c7ab4033869a0b6c1b8833f115a09e40b180d0805f00bc0058a5b0066018c5304033807600cc063802f09ca039a019c02f001600bc02888fb108900be01780331446003c49a8a6100ce00a402d805080cf00cc013805b9c4604d2028c033000a031c54a403d8006242a01cc9b700da296a019c02f002e) (ReplayFast.packedGroup 5 0x19c41be80f3002100560808a27141226bc22e804c802734dc006c00300a20002001c0030002015400c80150b9e004c1ab80230cba005c0068009001629ac3148073137a24ec00e8a28803300542ea803f0b9e003400b80090016006411d808d05d202bc00a86410006005c338800100260de400587f90a99006600a86410baa00242f180150baa00342e782330012000c2f688810cae0c7c01f40158026002400b800304ce00da009c02300060004004800b002a19cc7a58619002601842f2841b0032008401f4019801e05540224015801a002c33980130c8204a4026804f0029005e001800106d20d243dd80190ce5000e001800d1a6e1b441ba802e802b00a400240038cd600343248d370ce20df400180118016153478d80c301f500360088017001a00e400a86711b0e036414c84610bd1003600880170da22c5400a86710ce6075c1ab800d0012002c33585131652041411e87bb004615340448827084e417c2f486210536110400d85d5082e003c17f8103007601040a98024803700fc2eb8077015e162449d80731bd624cc36484571261005e008800b0e52000200ac64900620002008c0090022187432486410002005c03082cd10163b6400a401180220004013804906960034004800b00aa1eec339867106f2005c01e85d5006a0de42f1854d1c3a006c78e829b088216c4032801f0121006e1a58337008e0aa404f88048023006c008847300960362008c00b003601340278023001a329400280110016010a00dc0531b961754006801b02be412415284431c3a071a029c011063a3c046e580090baa178c01f84bf001a19ac001806b0136011e335843b208a0aa2021c5ef0cba1f643be8046807b05cc76f80fd007900a602f8ce4804f00341a58cca8003010c01480010c82002c01340438002232427580010c8223242e785d50cae00fc02180cd0ce23d2c231914f045601b426485b1029d010e0008641044a017201ecf3d00b500a629390210002190423985ff00ba07aa013c3a910b619c2000c0090d72002400082cd00510006004806100860004190802700322262013c009004e04a42eb4037801200a60308015864201f2004c897057a00a42e58085110a002c2e48015059e00dc3dd80c90b86001466580d108c200242208743009900de33585c3006e118422140378f161534829801a802b172c2e48897057a00f41c585c300be08cc335802908863b9467e803f010a2214005854d07fa048402a8505002a0c7c1bf8355029613d4358806f006d00f62e585c9112e0af4442800b0f7600f41688369018205fc11c84610b86013427a889b0466017c461403d8016)) (q (ReplayFast.packedGroup 3 0xc0008b151b962832001c0010baa00fc00580110b9e12340648b15001e136403d862b00122854535865f0fae3bec3b7835711ca10fc52840018012002c03080150002004c01580050af6006424680c90006005c01940038016006424680c9002200540008013005612fc3248003000e019c43986710046087c398853708f2106c1bd4019802a0004009802b000a002400c85f3017200b200cc013002a0004015805f0012018400a8001002600ac00b800b000a15ec30580b90191005e32f803a802b0144001401180220104001800b059a042c368800080230044009c563000500462e7800d162a1b4400980150c82) (q (ReplayFast.packedGroup 1 0x19cc338821f06fa387403c40038002004c2e78665001a000c00085cf000a372c52240058c520044002865f0002190400586731b960d5c0648efa800b) (ReplayFast.packedGroup 0 0x4c0068b15097e0004320800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31910 : (runProg 6 (evenMask 217) (s31910,get4 s31910 0) p31910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 18] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h68 h76 h84 h90 h102 h104 h107 h119 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u116 := (R (R u120 (R (R (R Z2925 u104 104) u118 118) u119 119) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s31910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4067,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R (R Z5321 u26 26) u90 90),Z808,Z808⟩,⟨Z1823,Z6423,Z1823,Z1823⟩,⟨(R u57 Z2940 57),(R Z7333 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4316,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,Z5448,Z1073,Z1073⟩,⟨(R u121 Z2115 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z7613 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z436,Z4644,Z436,Z436⟩,⟨Z1375,(R Z5753 u107 107),Z1375,Z1375⟩,⟨Z2320,(R (R Z6875 u68 68) u104 104),Z2320,Z2320⟩,Z3521⟩,⟨⟨Z657,(R (R (R Z5076 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨Z1606,Z6110,Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z7068,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4138 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R (R Z5343 u26 26) u90 90) u107 107),Z859,Z859⟩,⟨(R Z1895 u38 38),(R (R Z6550 u28 28) u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2962 121),(R Z7413 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4388 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 Z1113 88),Z5515,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2166,(R (R Z6783 u28 28) u68 68),Z2166,Z2166⟩,⟨Z3373,(R (R Z7749 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z506,(R (R Z4921 u26 26) u90 90),Z506,Z506⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5797 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2370 u38 38),Z6897,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3594⟩,⟨⟨Z695,(R (R Z5148 u84 84) u107 107),Z695,Z695⟩,⟨(R u1 Z1666 1),Z6186,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u52 52),(R Z7133 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R Z5374 u26 26) u90 90),Z926,Z926⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6650 u119 119),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7489,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4481,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5608 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R (R Z6813 u68 68) u104 104),Z2209,Z2209⟩,⟨Z3422,(R Z7808 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z578 76),Z4954,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1496 u125 125),(R Z5970 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2430 127),Z6934,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R (R Z5206 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),Z6262,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2665 u119 119),Z7193,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5395 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z6727 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7557 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4582,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5670,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2279,(R Z6849 u68 68),Z2279,Z2279⟩,Z3471⟩,⟨⟨Z625,Z5014,Z625,Z625⟩,⟨(R Z1577 u63 63),Z6030,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2478 u64 64),(R Z7011 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3694⟩,⟨⟨(R Z779 u12 12),Z5269,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1770,Z6354,Z1770,Z1770⟩,⟨Z2744,(R Z7267 u104 104),Z2744,Z2744⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5327 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6439,Z1831,Z1831⟩,⟨(R u57 Z2944 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z261,(R Z4336 u107 107),Z261,Z261⟩,⟨Z1082,Z5467,Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6760 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7646 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4658,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1381,(R Z5757 u107 107),Z1381,Z1381⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,Z3527⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1633,(R Z6130 u28 28),Z1633,Z1633⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5347 u26 26) u90 90),Z887,Z887⟩,⟨(R u102 Z1902 102),Z6574,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4400,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R Z5553 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2180,(R Z6787 u68 68),Z2180,Z2180⟩,⟨Z3380,(R (R Z7754 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4937 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1470 u30 30),Z5819,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2384 126),(R Z6907 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3610⟩,⟨⟨Z702,(R Z5185 u84 84),Z702,Z702⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),(R Z7153 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4256 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R (R Z5378 u26 26) u90 90),Z938,Z938⟩,⟨Z1977,(R (R Z6686 u104 104) u119 119),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7508,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5618 u107 107),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2214,(R (R Z6819 u28 28) u68 68),Z2214,Z2214⟩,⟨Z3428,Z7827,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z585 76),Z4960,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1530 126),(R Z5982 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2441 127),(R Z6941 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3649⟩,⟨⟨(R u71 Z739 71),Z5222,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1744 102),Z6294,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7210 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3860⟩⟩,⟨⟨⟨Z160,(R (R Z4284 u26 26) u90 90),Z160,Z160⟩,⟨Z1049,(R (R Z5401 u26 26) u90 90),Z1049,Z1049⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z6733 u68 68),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u126 Z3206 126),Z7572,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4594 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R Z5676 u107 107),Z1352,Z1352⟩,⟨(R u76 Z2283 76),(R (R Z6858 u68 68) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3495⟩,⟨⟨Z632,(R Z5023 u107 107),Z632,Z632⟩,⟨(R u127 Z1583 127),Z6046,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2484,(R Z7027 u104 104),Z2484,Z2484⟩,Z3710⟩,⟨⟨Z788,(R Z5279 u107 107),Z788,Z788⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7278 u104 104),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4106,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5332 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z6466,Z1846,Z1846⟩,⟨(R u121 Z2949 121),(R Z7378 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4347,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5475 u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2145,(R (R Z6769 u28 28) u68 68),Z2145,Z2145⟩,⟨Z3341,(R Z7672 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z470 76),Z4668,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z5764,Z1389,Z1389⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨Z682,(R Z5090 u84 84),Z682,Z682⟩,⟨(R u88 Z1640 88),Z6146,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2550 121),(R Z7090 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,Z6602,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7461,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4416,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5573,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,(R (R Z6796 u28 28) u68 68),Z2188,Z2188⟩,⟨Z3386,(R (R (R Z7762 u28 28) u104 104) u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4942 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1475,Z5833,Z1475,Z1475⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6919,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3615⟩,⟨⟨(R u7 Z707 7),(R (R Z5196 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z6234,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R Z7163 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4262 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R (R Z5384 u26 26) u90 90) u107 107),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6716 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7527 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4554 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5638,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2245,(R (R Z6839 u28 28) u68 68),Z2245,Z2245⟩,Z3445⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4992,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u126 Z1542 126),(R Z6001 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,(R Z6961 u28 28),Z2459,Z2459⟩,Z3661⟩,⟨⟨(R u71 Z746 71),Z5248,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z6310 u28 28),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7224,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4291 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1056,(R (R Z5408 u26 26) u90 90),Z1056,Z1056⟩,⟨(R Z2055 u56 56),(R Z6741 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7589 u28 28),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4608 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,Z5683,Z1361,Z1361⟩,⟨(R u76 Z2287 76),(R Z6863 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3501⟩,⟨⟨Z646,Z5032,Z646,Z646⟩,⟨Z1590,Z6070,Z1590,Z1590⟩,⟨(R Z2503 u128 128),(R Z7048 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3718⟩,⟨⟨(R u76 Z795 76),Z5308,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1814,(R Z6398 u119 119),Z1814,Z1814⟩,⟨(R u62 Z2781 62),Z7295,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5336 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6534 u28 28),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2955 121),Z7399,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4362,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1104 88),Z5489,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2157,(R Z6775 u68 68),Z2157,Z2157⟩,⟨Z3355,(R (R Z7743 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z481 76),Z4716,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,Z5784,Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z6893,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3577⟩,⟨⟨Z686,(R (R Z5129 u84 84) u107 107),Z686,Z686⟩,⟨(R u88 Z1649 88),Z6170,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2579,Z7111,Z2579,Z2579⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4192 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1959 102),(R Z6634 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3022 57),(R Z7469 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4452,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5591,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2202,(R (R Z6808 u28 28) u68 68),Z2202,Z2202⟩,⟨Z3413,Z7778,Z3413,Z3413⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4946 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1485,(R Z5954 u68 68),Z1485,Z1485⟩,⟨Z2402,Z6925,Z2402,Z2402⟩,Z3619⟩,⟨⟨(R u7 Z716 7),(R (R Z5201 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6245,Z1712,Z1712⟩,⟨(R u116 Z2643 116),(R Z7178 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3835⟩⟩,⟨⟨⟨Z88,(R (R Z4267 u26 26) u90 90),Z88,Z88⟩,⟨(R Z968 u84 84),(R (R Z5390 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6722 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R Z7547 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4562,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),Z5665,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2253,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2253,Z2253⟩,Z3456⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨Z1554,(R (R Z6010 u68 68) u104 104),Z1554,Z1554⟩,⟨Z2469,(R Z6992 u28 28),Z2469,Z2469⟩,Z3689⟩,⟨⟨Z758,Z5252,Z758,Z758⟩,⟨Z1758,(R Z6330 u104 104),Z1758,Z1758⟩,⟨Z2719,(R (R Z7252 u28 28) u104 104),Z2719,Z2719⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4300 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,Z5444,Z1064,Z1064⟩,⟨(R u57 Z2089 57),(R Z6745 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7593 u28 28),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨Z2310,(R (R Z6868 u68 68) u119 119),Z2310,Z2310⟩,Z3512⟩,⟨⟨Z652,(R (R (R Z5057 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨(R u127 Z1595 127),Z6090,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2507,(R Z7058 u28 28),Z2507,Z2507⟩,Z3735⟩,⟨⟨Z799,(R (R Z5317 u26 26) u90 90),Z799,Z799⟩,⟨Z1818,(R Z6411 u28 28),Z1818,Z1818⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7302 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4058 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4082,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5322 u26 26) u90 90),Z811,Z811⟩,⟨Z1825,(R Z6430 u104 104),Z1825,Z1825⟩,⟨(R u57 Z2941 57),Z7337,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,Z5449,Z1074,Z1074⟩,⟨(R u121 Z2117 121),(R Z6756 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,Z7614,Z3324,Z3324⟩⟩,⟨⟨Z440,Z4650,Z440,Z440⟩,⟨Z1376,(R Z5754 u107 107),Z1376,Z1376⟩,⟨Z2325,(R (R (R Z6877 u68 68) u104 104) u119 119),Z2325,Z2325⟩,Z3522⟩,⟨⟨Z663,(R (R (R Z5078 u26 26) u84 84) u90 90),Z663,Z663⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6114,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z7070,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4142 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5344 u26 26) u90 90),Z864,Z864⟩,⟨(R u102 Z1898 102),(R Z6554 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2963 121),Z7416,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4392,Z294,Z294⟩,⟨(R u88 Z1114 88),Z5522,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2167,(R Z6784 u68 68),Z2167,Z2167⟩,⟨Z3375,(R Z7750 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z509,Z4925,Z509,Z509⟩,⟨Z1447,(R Z5800 u107 107),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6898,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3595⟩,⟨⟨Z699,(R Z5150 u84 84),Z699,Z699⟩,⟨(R u1 Z1672 1),(R Z6194 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),Z7145,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,(R (R Z5375 u26 26) u90 90),Z928,Z928⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6654 u104 104),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4482,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5609,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R Z6814 u68 68),Z2210,Z2210⟩,⟨Z3424,(R Z7809 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z579 76),Z4956,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1497 u125 125),(R Z5974 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2431,(R Z6936 u28 28),Z2431,Z2431⟩,Z3644⟩,⟨⟨(R u7 Z725 7),Z5210,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),Z6266,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7195,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5397 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R (R Z6730 u68 68) u119 119),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R Z7563 u119 119),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4584,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u121 Z1280 121),(R Z5673 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2280,(R (R Z6851 u68 68) u104 104),Z2280,Z2280⟩,Z3472⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨(R Z1578 u63 63),Z6034,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2479 u64 64),(R Z7017 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3696⟩,⟨⟨(R Z780 u12 12),Z5270,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1773,(R Z6362 u28 28),Z1773,Z1773⟩,⟨Z2764,(R Z7273 u104 104),Z2764,Z2764⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4094,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z5328 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R Z6446 u119 119),Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z7359 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4340,Z268,Z268⟩,⟨Z1086,Z5468,Z1086,Z1086⟩,⟨(R Z2131 u107 107),(R Z6761 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3333,(R (R Z7647 u28 28) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z462 u12 12),Z4660,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,(R Z5759 u107 107),Z1384,Z1384⟩,⟨(R Z2342 u125 125),Z6885,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3528⟩,⟨⟨Z679,(R (R (R Z5083 u26 26) u84 84) u90 90),Z679,Z679⟩,⟨(R u88 Z1634 88),Z6134,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2544 121),(R Z7077 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4166 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z889 u26 26),(R (R Z5348 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1903 102),(R Z6582 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4404,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,Z5560,Z1129,Z1129⟩,⟨Z2183,(R (R Z6788 u68 68) u104 104),Z2183,Z2183⟩,⟨Z3382,(R (R Z7758 u28 28) u119 119),Z3382,Z3382⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4938 u26 26) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1471 u30 30),Z5821,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2386 126),Z6910,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3611⟩,⟨⟨Z703,(R (R Z5193 u26 26) u90 90),Z703,Z703⟩,⟨(R u65 Z1695 65),(R Z6214 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7154,Z2613,Z2613⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4258 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R (R Z5380 u26 26) u90 90),Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z6713 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z7523 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u88 Z1222 88),(R Z5619 u107 107),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2242,(R Z6820 u68 68),Z2242,Z2242⟩,⟨Z3430,(R Z7834 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z588 76),Z4979,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),(R (R Z5990 u28 28) u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2443 127),Z6947,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3651⟩,⟨⟨(R u71 Z740 71),Z5235,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z6298,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7215,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4286 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1051,(R (R Z5403 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z2052 u38 38),(R Z6735 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3209 126),(R Z7573 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4596 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,Z5680,Z1353,Z1353⟩,⟨(R u76 Z2284 76),(R Z6859 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3496⟩,⟨⟨Z635,Z5029,Z635,Z635⟩,⟨(R u127 Z1586 127),Z6050,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2487,(R (R Z7030 u104 104) u119 119),Z2487,Z2487⟩,Z3712⟩,⟨⟨(R u76 Z790 76),Z5292,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1790,Z6378,Z1790,Z1790⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7283 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z3911 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4108,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5333 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1847 116),(R Z6474 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2951 121),Z7379,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z286 102),Z4348,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5476 u107 107),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2147,(R Z6772 u68 68),Z2147,Z2147⟩,⟨Z3351,(R Z7734 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z473,Z4674,Z473,Z473⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,Z3572⟩,⟨⟨Z683,(R Z5102 u84 84),Z683,Z683⟩,⟨(R u88 Z1643 88),(R Z6150 u104 104),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2551 121),(R Z7097 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5355 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1923,(R Z6610 u104 104),Z1923,Z1923⟩,⟨Z3018,(R Z7463 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4434 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5588,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z6799 u68 68),Z2194,Z2194⟩,⟨Z3388,(R (R Z7765 u28 28) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1476,Z5839,Z1476,Z1476⟩,⟨(R u126 Z2393 126),Z6920,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616⟩,⟨⟨(R u7 Z710 7),(R (R Z5198 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6238,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z7164 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4263 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6718 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7530 u28 28) u119 119),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R Z4555 u107 107),Z334,Z334⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5643,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2247,(R (R Z6840 u28 28) u68 68),Z2247,Z2247⟩,Z3446⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4994,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 Z1546 126),(R Z6002 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,(R Z6966 u104 104),Z2461,Z2461⟩,Z3663⟩,⟨⟨(R u71 Z748 71),(R Z5249 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1755 102),Z6314,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2706 116),(R Z7228 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3866⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4294 u26 26) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1058,(R (R Z5410 u26 26) u90 90),Z1058,Z1058⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6742 u68 68),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z7590 u28 28),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4614 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5685,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),(R (R Z6864 u68 68) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3503⟩,⟨⟨Z647,Z5034,Z647,Z647⟩,⟨Z1591,Z6074,Z1591,Z1591⟩,⟨(R (R Z2504 u104 104) u128 128),Z7054,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3719⟩,⟨⟨(R u76 Z796 76),(R (R Z5313 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1815 u107 107),Z6402,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z7297 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z5338 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z6538 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7404,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4374,Z290,Z290⟩,⟨(R u88 Z1105 88),Z5494,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2159,(R Z6779 u68 68),Z2159,Z2159⟩,⟨Z3357,(R Z7744 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z484,(R (R (R Z4905 u26 26) u84 84) u90 90),Z484,Z484⟩,⟨(R u76 Z1426 76),(R Z5790 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2360 62),Z6894,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3579⟩,⟨⟨Z687,(R Z5130 u84 84),Z687,Z687⟩,⟨(R Z1655 u128 128),Z6174,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2581 u52 52),(R Z7113 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,(R (R Z5359 u26 26) u90 90),Z919,Z919⟩,⟨(R u102 Z1968 102),Z6637,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3032 57),Z7470,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4462,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5592,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2204,(R Z6809 u68 68),Z2204,Z2204⟩,⟨Z3415,(R Z7798 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4947 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1487,(R Z5958 u68 68),Z1487,Z1487⟩,⟨Z2406,Z6926,Z2406,Z2406⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R (R Z5202 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1714,Z6246,Z1714,Z1714⟩,⟨(R u116 Z2647 116),Z7179,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4268 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z5391 u26 26) u90 90),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z6723 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7548,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4564,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5666,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R (R Z6844 u28 28) u68 68),Z2254,Z2254⟩,Z3458⟩,⟨⟨Z609,Z5000,Z609,Z609⟩,⟨Z1564,(R Z6014 u68 68),Z1564,Z1564⟩,⟨Z2472,(R Z6994 u28 28),Z2472,Z2472⟩,Z3690⟩,⟨⟨Z761,Z5253,Z761,Z761⟩,⟨Z1762,Z6334,Z1762,Z1762⟩,⟨Z2723,(R Z7253 u28 28),Z2723,Z2723⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z5445 u107 107),Z1067,Z1067⟩,⟨(R u57 Z2095 57),(R (R Z6747 u68 68) u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z7594 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),Z4628,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z5694,Z1370,Z1370⟩,⟨Z2316,(R (R Z6869 u68 68) u104 104),Z2316,Z2316⟩,Z3515⟩,⟨⟨Z653,(R (R (R Z5073 u26 26) u84 84) u90 90),Z653,Z653⟩,⟨(R u127 Z1597 127),(R Z6098 u119 119),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2509 57),Z7059,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨Z800,(R (R (R Z5318 u26 26) u90 90) u107 107),Z800,Z800⟩,⟨Z1819,Z6415,Z1819,Z1819⟩,⟨(R Z2851 u63 63),Z7308,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4086 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5323 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z6431 u104 104),Z1827,Z1827⟩,⟨(R u57 Z2942 57),(R Z7353 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4332,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z5464 u107 107),Z1075,Z1075⟩,⟨(R u121 Z2119 121),(R Z6757 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7615,Z3326,Z3326⟩⟩,⟨⟨Z447,Z4652,Z447,Z447⟩,⟨Z1377,(R Z5755 u107 107),Z1377,Z1377⟩,⟨Z2332,(R Z6878 u68 68),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6118,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z7072 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4150 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,(R (R Z5345 u26 26) u90 90),Z876,Z876⟩,⟨(R u102 Z1899 102),(R Z6558 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7418 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4394,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u88 Z1116 88),Z5530,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2173,(R Z6785 u68 68),Z2173,Z2173⟩,⟨Z3376,(R Z7751 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z512,Z4927,Z512,Z512⟩,⟨Z1461,(R Z5812 u107 107),Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z6900 u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨Z700,(R (R Z5158 u84 84) u107 107),Z700,Z700⟩,⟨(R u65 Z1689 65),Z6198,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),(R Z7147 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4254 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R (R Z5376 u26 26) u90 90),Z932,Z932⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6674 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3048 121),Z7497,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4483,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 Z1210 88),Z5610,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2212,(R Z6815 u68 68),Z2212,Z2212⟩,⟨Z3425,Z7812,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z582 76),(R Z4957 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1498 u125 125),(R Z5978 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2435 127),Z6937,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3645⟩,⟨⟨(R u71 Z733 71),Z5216,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R Z6274 u104 104),Z1740,Z1740⟩,⟨(R u116 Z2694 116),(R Z7197 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4282 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5398 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2035,(R Z6731 u68 68),Z2035,Z2035⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7568 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4590 u107 107),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R Z1282 u90 90),(R Z5674 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2281 76),(R Z6852 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3475⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨(R Z1579 u63 63),Z6038,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2480 u64 64),Z7018,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3707⟩,⟨⟨(R Z783 u12 12),Z5273,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1779,Z6366,Z1779,Z1779⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z7274,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4096,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z5330 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,(R Z6447 u119 119),Z1836,Z1836⟩,⟨(R u57 Z2947 57),(R (R Z7361 u28 28) u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4342,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,(R Z5473 u107 107),Z1095,Z1095⟩,⟨Z2136,(R Z6764 u68 68),Z2136,Z2136⟩,⟨Z3337,(R Z7668 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4666,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1385,Z5761,Z1385,Z1385⟩,⟨(R Z2344 u125 125),Z6886,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨Z680,(R (R (R Z5084 u26 26) u84 84) u90 90),Z680,Z680⟩,⟨(R u88 Z1637 88),Z6138,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2547 121),Z7079,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4170 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5350 u26 26) u90 90),Z897,Z897⟩,⟨(R u102 Z1905 102),Z6586,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7448 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4408,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5562,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R Z6789 u68 68),Z2185,Z2185⟩,⟨Z3384,(R (R Z7759 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4939 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1472 u30 30),Z5823,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6912 u104 104),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3613⟩,⟨⟨Z704,(R (R Z5194 u26 26) u90 90),Z704,Z704⟩,⟨(R u65 Z1698 65),Z6218,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,Z7155,Z2625,Z2625⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4259 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R (R Z5382 u26 26) u90 90) u107 107),Z941,Z941⟩,⟨(R u7 Z1984 7),(R Z6714 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z7524 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4492,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z5632,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2243,(R Z6822 u68 68),Z2243,Z2243⟩,⟨Z3441,(R Z7843 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z591 76),Z4985,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1536 126),(R Z5994 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),(R Z6954 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3656⟩,⟨⟨(R u71 Z742 71),(R Z5238 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1749 102),Z6299,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u116 Z2700 116),(R Z7217 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3862⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4288 u26 26) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,(R (R Z5404 u26 26) u90 90),Z1053,Z1053⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6738 u28 28) u68 68),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7577 u119 119),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4600 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z5681,Z1355,Z1355⟩,⟨Z2285,(R Z6860 u68 68),Z2285,Z2285⟩,Z3498⟩,⟨⟨Z641,Z5030,Z641,Z641⟩,⟨(R u127 Z1588 127),Z6054,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2493,Z7037,Z2493,Z2493⟩,Z3713⟩,⟨⟨(R u76 Z791 76),Z5296,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1791,(R Z6382 u104 104),Z1791,Z1791⟩,⟨(R (R Z2771 u119 119) u125 125),Z7293,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z5334 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1852 116),Z6478,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2952 121),Z7380,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R (R Z1102 u24 24) u30 30),Z5482,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2151,(R Z6773 u68 68),Z2151,Z2151⟩,⟨Z3352,(R (R Z7740 u28 28) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z477 76),Z4680,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1391,Z5772,Z1391,Z1391⟩,⟨(R u62 Z2351 62),(R Z6891 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3574⟩,⟨⟨Z684,(R Z5108 u84 84),Z684,Z684⟩,⟨Z1644,Z6154,Z1644,Z1644⟩,⟨Z2556,Z7100,Z2556,Z2556⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4190 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z5356 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1955 102),Z6614,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3020 57),Z7464,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4442,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5589 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R (R Z6801 u68 68) u104 104),Z2196,Z2196⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4944 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1481,Z5858,Z1481,Z1481⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6922 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3617⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6242,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R (R Z7166 u104 104) u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4264 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5386 u26 26) u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6719 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7532,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4556 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5663 u107 107),Z1235,Z1235⟩,⟨Z2248,(R (R Z6841 u28 28) u68 68),Z2248,Z2248⟩,Z3451⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4995,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1547 u90 90),(R Z6003 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2463,(R Z6972 u28 28),Z2463,Z2463⟩,Z3665⟩,⟨⟨(R u71 Z749 71),Z5250,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1756 102),Z6318,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7248 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3868⟩⟩,⟨⟨⟨Z194,(R (R Z4295 u26 26) u90 90),Z194,Z194⟩,⟨Z1060,(R (R Z5413 u26 26) u90 90),Z1060,Z1060⟩,⟨Z2083,(R (R Z6743 u68 68) u104 104),Z2083,Z2083⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7591 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4616 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5687,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),(R Z6865 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3505⟩,⟨⟨Z649,Z5036,Z649,Z649⟩,⟨(R u127 Z1592 127),(R Z6082 u104 104),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7055,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3722⟩,⟨⟨(R u76 Z797 76),(R (R Z5314 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1816 u107 107),(R Z6409 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2848 u56 56),Z7298,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z5340 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),(R Z6542 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2957 121),(R Z7406 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4384,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z5495,Z1108,Z1108⟩,⟨Z2160,(R Z6780 u68 68),Z2160,Z2160⟩,⟨Z3359,(R (R Z7747 u28 28) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R Z491 u90 90),(R Z4907 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),(R Z5792 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2364 62),Z6895,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3589⟩,⟨⟨Z689,(R Z5133 u84 84),Z689,Z689⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨(R Z2582 u52 52),(R Z7130 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4208,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R Z5361 u26 26) u90 90),Z922,Z922⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6638,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z7471,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5593,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2207,(R Z6810 u68 68),Z2207,Z2207⟩,⟨Z3417,Z7799,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4948 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1490,(R Z5962 u68 68),Z1490,Z1490⟩,⟨Z2423,(R Z6927 u104 104),Z2423,Z2423⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R (R Z5203 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1715,(R Z6254 u28 28),Z1715,Z1715⟩,⟨(R u116 Z2648 116),(R Z7183 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R Z5392 u26 26) u90 90),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z6724 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7549,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4570,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z5667,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R (R Z6845 u28 28) u68 68),Z2256,Z2256⟩,Z3469⟩,⟨⟨Z620,(R Z5012 u107 107),Z620,Z620⟩,⟨Z1565,(R Z6018 u68 68),Z1565,Z1565⟩,⟨(R Z2475 u64 64),(R (R Z6996 u28 28) u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3691⟩,⟨⟨Z762,Z5254,Z762,Z762⟩,⟨Z1767,(R Z6346 u119 119),Z1767,Z1767⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5446,Z1070,Z1070⟩,⟨(R u57 Z2097 57),(R Z6749 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,(R (R Z7596 u28 28) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),Z4636,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z5696,Z1372,Z1372⟩,⟨Z2318,(R Z6870 u68 68),Z2318,Z2318⟩,Z3517⟩,⟨⟨Z654,(R (R (R Z5074 u26 26) u84 84) u90 90),Z654,Z654⟩,⟨(R u127 Z1598 127),Z6102,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2512 57),Z7061,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩,⟨⟨(R u76 Z802 76),(R (R Z5319 u26 26) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨(R u57 Z2938 57),Z7320,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4090,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5325 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6434,Z1829,Z1829⟩,⟨(R u57 Z2943 57),(R Z7355 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,(R Z4334 u107 107),Z247,Z247⟩,⟨Z1076,Z5465,Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R (R Z6759 u68 68) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,(R Z7623 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z458,Z4654,Z458,Z458⟩,⟨Z1379,(R Z5756 u107 107),Z1379,Z1379⟩,⟨Z2334,(R (R Z6880 u68 68) u119 119),Z2334,Z2334⟩,Z3525⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6122,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7073,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4154 u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R (R Z5346 u26 26) u90 90),Z877,Z877⟩,⟨(R u102 Z1900 102),(R (R Z6566 u28 28) u119 119),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7427,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4396,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,Z5545,Z1119,Z1119⟩,⟨Z2177,(R Z6786 u68 68),Z2177,Z2177⟩,⟨Z3378,(R (R Z7753 u28 28) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R Z514 u12 12),Z4929,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1469 u30 30),Z5817,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6901,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3609⟩,⟨⟨Z701,(R Z5166 u84 84),Z701,Z701⟩,⟨(R u65 Z1692 65),Z6202,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z7152,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4255 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R (R Z5377 u26 26) u90 90),Z935,Z935⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6678 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7503,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4484,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5617 u107 107),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2213,(R (R Z6817 u68 68) u119 119),Z2213,Z2213⟩,⟨Z3427,(R Z7823 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z584 76),Z4958,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1499 u125 125),(R Z5979 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2437 127),Z6939,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3647⟩,⟨⟨(R u71 Z736 71),Z5218,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1743 102),Z6278,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 Z2695 116),Z7203,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4283 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z5399 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2048,(R Z6732 u68 68),Z2048,Z2048⟩,⟨(R u126 Z3205 126),Z7569,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4592 u107 107),Z387,Z387⟩,⟨Z1341,(R Z5675 u107 107),Z1341,Z1341⟩,⟨Z2282,(R Z6856 u68 68),Z2282,Z2282⟩,Z3489⟩,⟨⟨Z631,(R Z5021 u107 107),Z631,Z631⟩,⟨Z1580,Z6042,Z1580,Z1580⟩,⟨Z2481,Z7019,Z2481,Z2481⟩,Z3708⟩,⟨⟨(R u76 Z785 76),Z5275,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7275,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4098,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u52 52),(R Z6454 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2948 57),Z7370,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4344,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5474 u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2141,(R Z6767 u68 68),Z2141,Z2141⟩,⟨Z3339,Z7669,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z467 76),Z4667,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,Z5762,Z1388,Z1388⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3533⟩,⟨⟨Z681,(R (R (R Z5086 u26 26) u84 84) u90 90),Z681,Z681⟩,⟨Z1638,Z6142,Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z7088,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5353 u26 26) u90 90),Z909,Z909⟩,⟨Z1911,(R Z6598 u119 119),Z1911,Z1911⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7454,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4414,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5566,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z6790 u68 68),Z2187,Z2187⟩,⟨Z3385,(R (R Z7760 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z519,(R (R Z4940 u26 26) u90 90),Z519,Z519⟩,⟨Z1474,Z5824,Z1474,Z1474⟩,⟨(R u126 Z2390 126),Z6918,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3614⟩,⟨⟨Z705,(R (R Z5195 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z6230 u119 119),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7157 u119 119),Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4260 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R (R Z5383 u26 26) u90 90) u107 107),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z6715 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7526 u28 28) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4494,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5634,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2244,(R Z6825 u68 68),Z2244,Z2244⟩,⟨Z3443,(R (R Z7845 u104 104) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4986,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u126 Z1541 126),(R Z5998 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6959,Z2454,Z2454⟩,Z3658⟩,⟨⟨(R u71 Z745 71),Z5242,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1750 102),Z6302,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7222 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨Z164,(R (R Z4290 u26 26) u90 90),Z164,Z164⟩,⟨Z1054,(R (R Z5406 u26 26) u90 90),Z1054,Z1054⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6740 u68 68),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u127 Z3256 127),(R Z7588 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4602 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5682,Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R (R Z6862 u68 68) u119 119),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3500⟩,⟨⟨Z644,Z5031,Z644,Z644⟩,⟨(R u127 Z1589 127),(R Z6062 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7046,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3716⟩,⟨⟨Z794,Z5301,Z794,Z794⟩,⟨(R Z1813 u107 107),Z6386,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2777 62),Z7294,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5335 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1858 116),(R Z6490 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2953 121),(R Z7388 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4356,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1103 88),Z5488,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2154,(R (R Z6774 u68 68) u104 104),Z2154,Z2154⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),Z4702,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1392,Z5775,Z1392,Z1392⟩,⟨(R u62 Z2354 62),Z6892,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨Z685,(R Z5115 u84 84),Z685,Z685⟩,⟨(R u88 Z1646 88),(R Z6166 u119 119),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2560,(R Z7102 u104 104),Z2560,Z2560⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R (R Z4191 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5357 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),(R Z6626 u119 119),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3021 57),Z7465,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4448,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5590,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z6802 u68 68),Z2198,Z2198⟩,⟨Z3412,(R Z7777 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z531,(R (R Z4945 u26 26) u90 90),Z531,Z531⟩,⟨Z1484,Z5939,Z1484,Z1484⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,Z3618⟩,⟨⟨(R u7 Z714 7),(R (R Z5200 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z6243,Z1706,Z1706⟩,⟨(R u116 Z2642 116),Z7173,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4266 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3117 116),(R Z7541 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4560,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5664,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R (R Z6842 u28 28) u68 68),Z2250,Z2250⟩,Z3452⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4996,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1553,(R Z6006 u68 68),Z1553,Z1553⟩,⟨Z2467,Z6976,Z2467,Z2467⟩,Z3670⟩,⟨⟨(R u71 Z751 71),Z5251,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1757 102),Z6322,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7250 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4298 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,Z5437,Z1062,Z1062⟩,⟨(R u57 Z2086 57),(R Z6744 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R Z7592 u28 28) u104 104),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4622,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5688,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z6866 u68 68),Z2295,Z2295⟩,Z3506⟩,⟨⟨Z651,Z5040,Z651,Z651⟩,⟨(R u127 Z1594 127),Z6086,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7056,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3733⟩,⟨⟨Z798,(R (R Z5315 u26 26) u90 90),Z798,Z798⟩,⟨(R Z1817 u107 107),(R Z6410 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7300,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5342 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u38 38),(R Z6546 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2961 121),Z7411,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4386 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1110,Z5514,Z1110,Z1110⟩,⟨Z2164,(R Z6781 u68 68),Z2164,Z2164⟩,⟨Z3372,(R Z7748 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4909 u84 84),Z493,Z493⟩,⟨(R u76 Z1439 76),(R Z5796 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2367 62),(R Z6896 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3591⟩,⟨⟨Z692,(R Z5136 u84 84),Z692,Z692⟩,⟨(R u1 Z1663 1),Z6182,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u52 52),(R (R Z7132 u28 28) u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R (R Z5373 u26 26) u90 90) u107 107),Z924,Z924⟩,⟨(R (R u102 Z1972 102) u104 104),Z6639,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u57 Z3034 57),(R Z7479 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4478 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5596,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2208,(R Z6811 u68 68),Z2208,Z2208⟩,⟨Z3420,Z7800,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4950 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1495 u125 125),(R Z5966 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2429,Z6932,Z2429,Z2429⟩,Z3641⟩,⟨⟨(R u7 Z722 7),(R (R Z5204 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z6258,Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z7189,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5393 u26 26) u90 90),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z6726 u68 68) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7553,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4576,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5668,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R (R (R Z6847 u28 28) u68 68) u119 119),Z2259,Z2259⟩,Z3470⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨Z1574,(R (R Z6026 u68 68) u119 119),Z1574,Z1574⟩,⟨(R Z2477 u64 64),(R Z6997 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3692⟩,⟨⟨Z774,Z5256,Z774,Z774⟩,⟨Z1768,Z6350,Z1768,Z1768⟩,⟨Z2741,(R (R Z7256 u28 28) u119 119),Z2741,Z2741⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z5447,Z1072,Z1072⟩,⟨(R u57 Z2099 57),(R Z6752 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,(R Z7607 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z4642,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z5703,Z1373,Z1373⟩,⟨Z2319,(R (R Z6874 u68 68) u104 104),Z2319,Z2319⟩,Z3519⟩,⟨⟨Z656,(R (R (R Z5075 u26 26) u84 84) u90 90),Z656,Z656⟩,⟨Z1600,Z6106,Z1600,Z1600⟩,⟨(R u57 Z2518 57),(R Z7063 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩,⟨⟨(R u76 Z803 76),(R (R Z5320 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1822,Z6422,Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31910 ok31910)
