import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s21214 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128657088397396) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 66526426865737) (lf 3490077)) (node (node (lf 2214731785) (lf 1130500273425743892) (lf 2214731785) (lf 2214731785)) (lf 4362592287) (lf 9445746397716005191840) (lf 3391845)) (node (node (lf 120407194837147) (lf 1130507971483648042) (lf 120407194837147) (lf 120407194837147)) (lf 14295801989) (lf 61030076801099) (lf 8634103132980131954716)) (node (node (lf 123708011454621) (lf 999887088138846228) (lf 123708011454621) (lf 123708011454621)) (lf 5436465223) (lf 141303956299961) (lf 123156845821996))) (node (node (node (lf 1409359877) (lf 128658162139236) (lf 1409359877) (lf 1409359877)) (lf 11745452199) (lf 1558296054712647706) (lf 3244337)) (node (node (lf 1812127763) (lf 1130514567211335702) (lf 1812127763) (lf 1812127763)) (lf 175926223028272) (lf 15772442787) (lf 3539315)) (node (node (lf 51129237069845) (lf 138002669437008) (lf 51129237069845) (lf 51129237069845)) (lf 57729796874311) (lf 15906726117) (lf 125357211287616)) (node (node (lf 6778298403) (lf 999917876343930928) (lf 6778298403) (lf 6778298403)) (lf 53331750412361) (lf 2056381) (lf 116560715481146))) (node (node (node (lf 1188989885118226436) (lf 138001863180296) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12550824083) (lf 15101305051) (lf 3506491)) (node (node (lf 14295408773) (lf 1130493677161185312) (lf 14295408773) (lf 14295408773)) (lf 9445602264933595545776) (lf 9003074085041038983332) (lf 3539325)) (node (node (lf 2214846487) (lf 1130534361642156102) (lf 2214846487) (lf 2214846487)) (lf 972891882211819716) (lf 131407076245678) (lf 1917034)) (node (lf 58827831877675) (lf 14698586323) (lf 141303889002688) (lf 9150539929242110165056))) (node (node (node (lf 385055) (lf 1130496974353940492) (lf 385055) (lf 385055)) (lf 105015911211163) (lf 122610177917086) (lf 3424597)) (node (node (lf 118757994446996) (lf 1130512369127571492) (lf 118757994446996) (lf 118757994446996)) (lf 15235375299) (lf 66527500755045) (lf 8043555121041219354652)) (node (node (lf 1318945) (lf 130854232637448) (lf 1318945) (lf 1318945)) (lf 14027415749) (lf 1859795) (lf 9150485875051465343020)) (node (lf 1053944578930204834) (lf 119311307530437) (lf 3178765) (lf 126457259802696)))) (node (node (node (node (lf 548883) (lf 123159932829786) (lf 548883) (lf 548883)) (lf 4228259887) (lf 136903762026697) (lf 3277089)) (node (node (lf 5436088337) (lf 1130514567077117972) (lf 5436088337) (lf 5436088337)) (lf 4228341791) (lf 1859683) (lf 3539301)) (node (node (lf 120407194820755) (lf 1130517867088445482) (lf 120407194820755) (lf 120407194820755)) (lf 6912811079) (lf 13355938164705535475754) (lf 116559775957036)) (node (node (lf 2885984291) (lf 1044936278686892054) (lf 2885984291) (lf 2885984291)) (lf 7449731143) (lf 9445854497302812360920) (lf 126455380754476))) (node (node (node (lf 2483134469) (lf 136355146301546) (lf 2483134469) (lf 2483134469)) (lf 16040452263) (lf 120410684874907) (lf 3391797)) (node (node (lf 10403111059) (lf 1130491477735243802) (lf 10403111059) (lf 10403111059)) (lf 106115691389105) (lf 59930430971941) (lf 3424633)) (node (node (lf 88521223397525) (lf 1130512370872401982) (lf 88521223397525) (lf 88521223397525)) (lf 57729796874309) (lf 15906676909) (lf 1638472)) (node (node (lf 125905692565667) (lf 999917877283455038) (lf 125905692565667) (lf 125905692565667)) (lf 12396644407632502259728) (lf 2105533) (lf 123157785346106))) (node (node (node (lf 1206980094371930116) (lf 134704670638088) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 20669825044) (lf 15101305045) (lf 3547567)) (node (node (lf 188435) (lf 138001058627616) (lf 188435) (lf 188435)) (lf 9445602263833815416992) (lf 61029808136231) (lf 3441023)) (node (node (lf 4228112407) (lf 1130534361910591562) (lf 4228112407) (lf 4228112407)) (lf 58829979607107) (lf 2023669) (lf 8043618180232095678508)) (node (lf 10994736881380318601250) (lf 14698569875) (lf 3227907) (lf 8634103152771341254720))) (node (node (node (lf 1302673) (lf 1130512367516958732) (lf 1302673) (lf 1302673)) (lf 9224227824150619963546) (lf 1585320401323098144) (lf 3408215)) (node (node (lf 118759605141652) (lf 1130534359360454692) (lf 118759605141652) (lf 118759605141652)) (lf 55531042021381) (lf 136904835916005) (lf 7822284264148849655836)) (node (node (lf 10625612834976808796176) (lf 936857579513495560) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15906463885) (lf 2040053) (lf 8486457131592242069548)) (node (lf 26941055131661) (lf 9003002018649834291348) (lf 3293453) (lf 8265123246295321624660)))) (node (node (node (node (lf 1335429) (lf 128657491050586) (lf 1335429) (lf 1335429)) (lf 7449468971) (lf 15101272265) (lf 3309863)) (node (node (lf 11879587985) (lf 1130488178931875862) (lf 11879587985) (lf 11879587985)) (lf 106115691405471) (lf 6778806307) (lf 3457387)) (node (node (lf 981871590655615122) (lf 1130511270421233712) (lf 981871590655615122) (lf 981871590655615122)) (lf 1035941177416278210) (lf 9224444023324234498250) (lf 128654404042796)) (node (node (lf 11476967587) (lf 999906880153747488) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 2056427) (lf 7822284280641524072506))) (node (node (node (lf 10000375941) (lf 137999044263944) (lf 10000375941) (lf 10000375941)) (lf 1369121227842879504) (lf 9224362949183415074970) (lf 3522869)) (node (node (lf 5704425491) (lf 1130500273828397082) (lf 5704425491) (lf 5704425491)) (lf 141300197744817) (lf 13134568224772871192612) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 138003609010238) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 57730333810761) (lf 61030076833871) (lf 1785946)) (node (node (lf 125355399856260) (lf 8560181070686570725444) (lf 125355399856260) (lf 125355399856260)) (lf 14027399313) (lf 9445858999802391134396) (lf 126456320278586))) (node (node (node (lf 10537279629) (lf 138004279394312) (lf 10537279629) (lf 10537279629)) (lf 20804255766) (lf 14832803997) (lf 3227975)) (node (node (lf 14563860629) (lf 1130514567882424352) (lf 14563860629) (lf 14563860629)) (lf 5033746499) (lf 131407143297191) (lf 94568469331996)) (node (node (lf 14966595743) (lf 1130534362313244752) (lf 14966595743) (lf 14966595743)) (lf 12175328519692063694914) (lf 2007219) (lf 8265006130714777223212)) (node (lf 129204227498147) (lf 51132995625029) (lf 3318163) (lf 136352327729216))) (node (node (node (lf 1695903) (lf 138003608600588) (lf 1695903) (lf 1695903)) (lf 12685107357) (lf 123710025179297) (lf 3391835)) (node (node (lf 50031738724379) (lf 1130507971215212582) (lf 50031738724379) (lf 50031738724379)) (lf 117111478853827) (lf 1117020816129425608) (lf 8633977032190565351452)) (node (node (lf 106113677910173) (lf 1044953867785797640) (lf 106113677910173) (lf 106113677910173)) (lf 15906414733) (lf 16645021926) (lf 8265123224305089069100)) (node (lf 11068532857727317475340) (lf 6510288981) (lf 3260687) (lf 8634085149367948017748)))) (node (node (node (node (lf 1597603) (lf 126458870415456) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 1794139) (lf 3457325)) (node (node (lf 1204243) (lf 1130496975025029142) (lf 1204243) (lf 1204243)) (lf 105565935485086) (lf 15369789635) (lf 3359091)) (node (node (lf 1286173) (lf 138003608895536) (lf 1286173) (lf 1286173)) (lf 44535120453701) (lf 1941613) (lf 1523770)) (node (node (lf 12013887651) (lf 999906880422182948) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 25502253148) (lf 105565599039546))) (node (node (node (lf 13221666949) (lf 138000118136840) (lf 13221666949) (lf 13221666949)) (lf 864788446912544912) (lf 6241869853) (lf 3522871)) (node (node (lf 14295408787) (lf 1130514567479771162) (lf 14295408787) (lf 14295408787)) (lf 141300197695665) (lf 128108474179749) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 1130534361507938372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119311039013063) (lf 131407344877774) (lf 126459138850916)) (node (node (lf 11678310562) (lf 8560226107782356140102) (lf 11678310562) (lf 11678310562)) (lf 696403) (lf 25636487230) (lf 8265096213702441074752))) (node (node (node (lf 11611119757) (lf 1130488178260787212) (lf 11611119757) (lf 11611119757)) (lf 34638576050203) (lf 123160269373646) (lf 3178833)) (node (node (lf 14563942549) (lf 1130534359092019232) (lf 14563942549) (lf 14563942549)) (lf 13624729795) (lf 9076843046387410583718) (lf 128653330300956)) (node (node (lf 12819095703) (lf 101166210138120) (lf 12819095703) (lf 12819095703)) (lf 14698504387) (lf 2023603) (lf 7822320301741961707564)) (node (lf 129205167022243) (lf 51132995510293) (lf 3383707) (lf 119860189937736))) (node (node (node (lf 1140957193) (lf 1130491477332590612) (lf 1140957193) (lf 1140957193)) (lf 1564735) (lf 123709622460577) (lf 3408225)) (node (node (lf 10404368998033204142098) (lf 138003608813606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 15369576645) (lf 136355080077512) (lf 8634058096983858167836)) (node (node (lf 12953329821) (lf 1044936278015803404) (lf 12953329821) (lf 12953329821)) (lf 1062970471896088716) (lf 25233924184) (lf 119858310889516)) (node (lf 97318390243469) (lf 8120967257) (lf 3195163) (lf 8634103163766457532500))))) (node (node (node (node (node (lf 286725) (lf 9150639019429028773972) (lf 286725) (lf 286725)) (lf 1433647) (lf 66526963769417) (lf 3178785)) (node (node (lf 3288473609) (lf 1130507970007253012) (lf 3288473609) (lf 3288473609)) (lf 532543) (lf 9445746397716005126304) (lf 3424613)) (node (node (lf 102814874558611) (lf 1130511270018580522) (lf 102814874558611) (lf 102814874558611)) (lf 15369543813) (lf 61030076801067) (lf 126454307012636)) (node (node (lf 15101075617) (lf 1044936278552674324) (lf 15101075617) (lf 15101075617)) (lf 7449747535) (lf 141303956185305) (lf 9150593961442522431532))) (node (node (node (lf 2483101701) (lf 136354743648356) (lf 2483101701) (lf 2483101701)) (lf 12819226795) (lf 1558296054712582170) (lf 3260721)) (node (node (lf 5570224147) (lf 138003608682518) (lf 5570224147) (lf 5570224147)) (lf 175926223028256) (lf 1876069) (lf 3252619)) (node (node (lf 18143888187405) (lf 16846143672) (lf 18143888187405) (lf 18143888187405)) (lf 44535120453641) (lf 1941739) (lf 126456722931776)) (node (node (lf 6778363941) (lf 122058542874686) (lf 6778363941) (lf 6778363941)) (lf 53331750363153) (lf 2105589) (lf 8634058113476532584506))) (node (node (node (lf 145140366835721) (lf 138001997414408) (lf 145140366835721) (lf 145140366835721)) (lf 102266595197074) (lf 14832853205) (lf 3522875)) (node (node (lf 117108525670533) (lf 1130494776672829472) (lf 117108525670533) (lf 117108525670533)) (lf 9445602264933595545760) (lf 1892455) (lf 3359103)) (node (node (lf 4228128799) (lf 1130517869235929162) (lf 4228128799) (lf 4228128799)) (lf 1044953874766045380) (lf 1076488969238724782) (lf 2031736)) (node (lf 10994520702001000833058) (lf 14295916739) (lf 3162371) (lf 119859653066816))) (node (node (node (lf 647199) (lf 1130500272888872972) (lf 647199) (lf 647199)) (lf 102816351084699) (lf 1843297) (lf 3490133)) (node (node (lf 972878685320429716) (lf 1130514568150859812) (lf 972878685320429716) (lf 972878685320429716)) (lf 8338874188302428700867) (lf 57731273498697) (lf 8633850931400998748188)) (node (node (lf 35736342732817) (lf 891820483057057800) (lf 35736342732817) (lf 35736342732817)) (lf 14027415693) (lf 1859763) (lf 8043735273822407524396)) (node (lf 1053944579064422562) (lf 9003002018649834406084) (lf 3195149) (lf 128656283091016)))) (node (node (node (node (lf 548899) (lf 8634103167064992415834) (lf 548899) (lf 548899)) (lf 7449485359) (lf 14564368585) (lf 3227941)) (node (node (lf 5436219409) (lf 1130517865612050452) (lf 5436219409) (lf 5436219409)) (lf 516143) (lf 6913040483) (lf 3359083)) (node (node (lf 120409073901723) (lf 138003608846378) (lf 120409073901723) (lf 120409073901723)) (lf 6912860231) (lf 13355929156955920744490) (lf 119858310889516)) (node (node (lf 6644080675) (lf 8781623039076013375510) (lf 6644080675) (lf 6644080675)) (lf 14027448523) (lf 9445854497302812229816) (lf 128654404042796))) (node (node (node (lf 4630618117) (lf 137998104625160) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 9224371956933029675210) (lf 3424565)) (node (node (lf 12013756563) (lf 1130493676758532122) (lf 12013756563) (lf 12013756563)) (lf 106115691389089) (lf 59930162274341) (lf 3449251)) (node (node (lf 88521223397517) (lf 1130514569895690302) (lf 88521223397517) (lf 88521223397517)) (lf 44535120437257) (lf 1941677) (lf 123159530176596)) (node (node (lf 125905692565637) (lf 8560262132181328658494) (lf 125905692565637) (lf 125905692565637)) (lf 14027448521) (lf 2007261) (lf 8634103149472806371386))) (node (node (node (lf 1206988890464952324) (lf 138003205521416) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 20669825044) (lf 1843421) (lf 3178821)) (node (node (lf 253975) (lf 1130507970812559392) (lf 253975) (lf 253975)) (lf 1597507) (lf 131407277777095) (lf 3473791)) (node (node (lf 10805829787) (lf 1130522267685158992) (lf 10805829787) (lf 10805829787)) (lf 1486237360290619458) (lf 2056437) (lf 8633913990591875072044)) (node (lf 102816082665643) (lf 981901281160872082) (lf 3252619) (lf 125357211287616))) (node (node (node (lf 1433745) (lf 1130514566540247052) (lf 1433745) (lf 1433745)) (lf 9224218816401005428890) (lf 12986944727638820388896) (lf 3424599)) (node (node (lf 1269787) (lf 1130496976098770982) (lf 1269787) (lf 1269787)) (lf 11953868501719538221060) (lf 128108608659657) (lf 8265006121918684200988)) (node (node (lf 10625756950164884652048) (lf 1044943972181000200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15906513093) (lf 2007269) (lf 8634031084182186917932)) (node (lf 24741897609229) (lf 5973270551) (lf 3162383) (lf 8412697198885266473044)))) (node (node (node (node (lf 1597573) (lf 9150639022727563657306) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 16711950553) (lf 3195179)) (node (node (lf 14027071633) (lf 1130491477466808342) (lf 14027071633) (lf 14027071633)) (lf 105565935583406) (lf 7181492323) (lf 3539307)) (node (node (lf 981886983952629915) (lf 1130512369932877872) (lf 981886983952629915) (lf 981886983952629915)) (lf 126457260597442) (lf 9224444023324234498218) (lf 1409068)) (node (node (lf 12013838499) (lf 999917875270189088) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 2056411) (lf 8043645209526441345082))) (node (node (node (lf 11074117765) (lf 137999446966280) (lf 11074117765) (lf 11074117765)) (lf 1369129474381430800) (lf 1810525) (lf 3359031)) (node (node (lf 5704491029) (lf 1130507970409906202) (lf 5704491029) (lf 5704491029)) (lf 106115557171377) (lf 13134568226422339960868) (lf 3219847)) (node (node (lf 8117288054694580748428) (lf 1130534361105285182) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 57729796874249) (lf 7449960527) (lf 125359358771296)) (node (node (lf 125355869642884) (lf 999913479639531588) (lf 125355869642884) (lf 125355869642884)) (lf 15101206673) (lf 3129454) (lf 128655343566906))) (node (node (node (lf 11611021453) (lf 138004682096648) (lf 11611021453) (lf 11611021453)) (lf 16711688377) (lf 1810589) (lf 3293511)) (node (node (lf 12416458903) (lf 1130517866417356832) (lf 12416458903) (lf 12416458903)) (lf 6644392003) (lf 9076870068535266394310) (lf 116558702215196)) (node (node (lf 10671579287) (lf 1103509466550960216) (lf 10671579287) (lf 10671579287)) (lf 13893198019) (lf 2056439) (lf 8486367059599694495788)) (node (lf 129205167038635) (lf 51133264076869) (lf 3350935) (lf 8265096218100487585864))) (node (node (node (lf 1695919) (lf 1130534357749841932) (lf 1695919) (lf 1695919)) (lf 12953559213) (lf 141302345490641) (lf 3440987)) (node (node (lf 50031738740763) (lf 1130512369261789222) (lf 50031738740763) (lf 50031738740763)) (lf 14295802051) (lf 136355080093924) (lf 8043735265026314502172)) (node (node (lf 123705863954589) (lf 828750301761896460) (lf 123705863954589) (lf 123705863954589)) (lf 1062970472298791108) (lf 2039929) (lf 8412697176895033917484)) (node (lf 97318390292645) (lf 5973385289) (lf 3293455) (lf 123159530176596)))) (node (node (node (node (lf 106663500726404) (lf 128657893703776) (lf 106663500726404) (lf 106663500726404)) (lf 11879702695) (lf 51133398212635) (lf 3522861)) (node (node (lf 1543675923) (lf 1130500273559961622) (lf 1543675923) (lf 1543675923)) (lf 105015844126878) (lf 15369789603) (lf 3391859)) (node (node (lf 18143888236565) (lf 1130534360165761072) (lf 18143888236565) (lf 18143888236565)) (lf 48933166964805) (lf 7315742821) (lf 116561118134336)) (node (node (lf 15235113123) (lf 999917875538624548) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 2105595) (lf 9150449853951027707962))) (node (node (node (lf 13221798021) (lf 138000520839176) (lf 13221798021) (lf 13221798021)) (lf 97318457409680) (lf 6510321749) (lf 3359035)) (node (node (lf 117108525670547) (lf 1130517866014703642) (lf 117108525670547) (lf 117108525670547)) (lf 141300197695649) (lf 9003074085041039229124) (lf 3441021)) (node (node (lf 8117414157133615890572) (lf 1130514570432561222) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 128107668906181) (lf 131407344877742) (lf 128658162139236)) (node (node (lf 126455515504802) (lf 999917877820325958) (lf 126455515504802) (lf 126455515504802)) (lf 6107603027) (lf 17249018081) (lf 8412670166292385923136))) (node (node (node (lf 774704907479523460) (lf 1130491476795719692) (lf 774704907479523460) (lf 774704907479523460)) (lf 172627486793770) (lf 123160269373598) (lf 3211601)) (node (node (lf 14564139157) (lf 1130494776941264932) (lf 14564139157) (lf 14564139157)) (lf 14161600707) (lf 9076870068535266164902) (lf 1277980)) (node (node (lf 14966579351) (lf 108863999754248) (lf 14966579351) (lf 14966579351)) (lf 15772246211) (lf 2056419) (lf 8265042159511796252716)) (node (lf 837765199746654370) (lf 12544200349672429731908) (lf 3178761) (lf 8634085142770878251080))) (node (node (node (lf 2214731789) (lf 1130493676355878932) (lf 2214731789) (lf 2214731789)) (lf 4362592315) (lf 141302345375905) (lf 3440993)) (node (node (lf 10404369013426501156891) (lf 1130534359494672422) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 13490495621) (lf 1925227) (lf 119857237147676)) (node (node (lf 15100813469) (lf 1071957875780075532) (lf 15100813469) (lf 15100813469)) (lf 1062970472298741900) (lf 206716307046488) (lf 9150566939844758159404)) (node (lf 8707709976289488486564) (lf 8120901705) (lf 3244315) (lf 125358553464916))))) (node (node (node (node (node (lf 548869) (lf 136353669906516) (lf 548869) (lf 548869)) (lf 3288719403) (lf 123709622493385) (lf 3211553)) (node (node (lf 5435957257) (lf 1130511268542185492) (lf 5435957257) (lf 5435957257)) (lf 4228341807) (lf 9445746397715736690848) (lf 3457381)) (node (node (lf 120407060603027) (lf 1130512369530224682) (lf 120407060603027) (lf 120407060603027)) (lf 1630279) (lf 61030076604459) (lf 128653330300956)) (node (node (lf 123708011454609) (lf 999913476418306068) (lf 123708011454609) (lf 123708011454609)) (lf 5302214727) (lf 141303956185273) (lf 125355869110316))) (node (node (node (lf 4630585349) (lf 128658296356966) (lf 4630585349) (lf 4630585349)) (lf 16040452267) (lf 122610245066907) (lf 3309873)) (node (node (lf 10134659219) (lf 1103509462121775126) (lf 10134659219) (lf 10134659219)) (lf 175926222913568) (lf 59930162520101) (lf 3375481)) (node (node (lf 51129505521685) (lf 134705745166440) (lf 51129505521685) (lf 51129505521685)) (lf 48933166964745) (lf 15906726061) (lf 128655746220096)) (node (node (lf 6778298373) (lf 1044939579503476798) (lf 6778298373) (lf 6778298373)) (lf 12396644407632502259728) (lf 2105581) (lf 119859250413626))) (node (node (node (lf 1155085) (lf 138002265882632) (lf 1155085) (lf 1155085)) (lf 2523172) (lf 1810651) (lf 3440961)) (node (node (lf 954848892909928580) (lf 1130496975696117792) (lf 954848892909928580) (lf 954848892909928580)) (lf 9445602264933595480224) (lf 61029942616103) (lf 3383707)) (node (node (lf 2080595991) (lf 1130522267282505802) (lf 2080595991) (lf 2080595991)) (lf 1663051) (lf 811091) (lf 7084387488397454164012)) (node (lf 10994736874783114616866) (lf 14295916691) (lf 3187075) (lf 8412724209487914467392))) (node (node (node (lf 647215) (lf 1130507969470382092) (lf 647215) (lf 647215)) (lf 9224227824150620029098) (lf 53332287299617) (lf 3539285)) (node (node (lf 118759605059732) (lf 138003608797220) (lf 118759605059732) (lf 118759605059732)) (lf 1613893) (lf 66527500755017) (lf 94568469331996)) (node (node (lf 53330676293661) (lf 936856480001851400) (lf 53330676293661) (lf 53330676293661)) (lf 15906463941) (lf 1728691) (lf 8265096202707324796972)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3244301) (lf 9150639012831959007304)))) (node (node (node (node (lf 1161964990027153412) (lf 125358956118106) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 3154468903) (lf 16711885013) (lf 3162407)) (node (node (lf 10805715085) (lf 138003608666132) (lf 10805715085) (lf 10805715085)) (lf 516127) (lf 7181475939) (lf 3391851)) (node (node (lf 120409073868947) (lf 1130534359763107882) (lf 120409073868947) (lf 120409073868947)) (lf 12027736546106405347394) (lf 131407411765419) (lf 123156845821996)) (node (node (lf 2886000675) (lf 999906879751094298) (lf 2886000675) (lf 2886000675)) (lf 14027448519) (lf 9187586568371679461560) (lf 9150638997438796218412))) (node (node (node (lf 2483200005) (lf 137998641561608) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 9224371956933029675162) (lf 3473717)) (node (node (lf 14161240211) (lf 1130494776270176282) (lf 14161240211) (lf 14161240211)) (lf 141300197744825) (lf 13134568226422340206660) (lf 3506553)) (node (node (lf 86322065875085) (lf 1130517868430622782) (lf 86322065875085) (lf 86322065875085)) (lf 48933166948361) (lf 1957999) (lf 128657088397396)) (node (node (lf 94569074278532) (lf 8781623061066245931070) (lf 94569074278532) (lf 94569074278532)) (lf 15101206735) (lf 2007229) (lf 125356808634426))) (node (node (node (lf 1206988891270258692) (lf 16846143496) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 4228177943) (lf 15101304989) (lf 3195205)) (node (node (lf 10604437650) (lf 1130511269347491872) (lf 10604437650) (lf 10604437650)) (lf 4765294659) (lf 131407277777063) (lf 3506559)) (node (node (lf 10805829783) (lf 138003609157712) (lf 10805829783) (lf 10805829783)) (lf 1486246156383641666) (lf 2007267) (lf 102266124582956)) (node (lf 129204361732267) (lf 1744981) (lf 3260675) (lf 8634112159970596012096))) (node (node (node (lf 1695889) (lf 1130517865075179532) (lf 1695889) (lf 1695889)) (lf 12953559227) (lf 123710025212113) (lf 3490135)) (node (node (lf 32437539397651) (lf 1130500274633703462) (lf 32437539397651) (lf 32437539397651)) (lf 11953940559313576148996) (lf 136904835915977) (lf 8412580074508629049372)) (node (node (lf 10625756967207516225552) (lf 1044949469739221000) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14027366541) (lf 2007253) (lf 116559775957036)) (node (lf 26941055082509) (lf 188022394601542) (lf 3211535) (lf 8634058127770183745620)))) (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 16711885001) (lf 3244331)) (node (node (lf 14027202705) (lf 1130493676490096662) (lf 14027202705) (lf 14027202705)) (lf 105565935583390) (lf 15504023779) (lf 3285391)) (node (node (lf 981886983818403986) (lf 1130514568956166192) (lf 981886983818403986) (lf 981886983818403986)) (lf 126457663250626) (lf 9224444023324234301610) (lf 126456320278586)) (node (node (lf 15235063971) (lf 8560262115688654241824) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 2056379) (lf 8265006138411358617658))) (node (node (node (lf 13221601413) (lf 137999715434504) (lf 13221601413) (lf 13221601413)) (lf 106114751783085) (lf 6510321755) (lf 3408183)) (node (node (lf 10182981046450943836164) (lf 1130511268944838682) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115557105825) (lf 128108474425509) (lf 3375485)) (node (node (lf 8117414157133615939732) (lf 1130522266879852612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 119310502125765) (lf 131407411994831) (lf 128657893703776)) (node (node (lf 1368103) (lf 8560226106682844512324) (lf 1368103) (lf 1368103)) (lf 1008921229322158224) (lf 25636487230) (lf 7822320312737077985344))) (node (node (node (lf 10537246853) (lf 1130484879725854732) (lf 10537246853) (lf 10537246853)) (lf 16644571321) (lf 123710025195727) (lf 3342663)) (node (node (lf 14564139159) (lf 138003608764448) (lf 14564139159) (lf 14564139159)) (lf 13356277955) (lf 9076870068535266394278) (lf 123155772080156)) (node (node (lf 12819095707) (lf 1130534362850115672) (lf 12819095707) (lf 12819095707)) (lf 14698537163) (lf 2023651) (lf 8633941012189639344172)) (node (lf 102816082649251) (lf 51133264076821) (lf 3449251) (lf 116561655005256))) (node (node (node (lf 113261375897744) (lf 1130485979774369812) (lf 113261375897744) (lf 113261375897744)) (lf 12953559197) (lf 123710025113761) (lf 3490139)) (node (node (lf 50031738707987) (lf 1130514568285077542) (lf 50031738707987) (lf 50031738707987)) (lf 15369543875) (lf 128108541542600) (lf 8265096193911231774748)) (node (node (lf 12953329823) (lf 882806691430170636) (lf 12953329823) (lf 12953329823)) (lf 990906280788394124) (lf 206716307046488) (lf 8486484153190006341676)) (node (lf 97318390292621) (lf 8120901717) (lf 3326223) (lf 9150593983432754987092)))) (node (node (node (node (lf 1089541) (lf 9150639026026098540640) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 50033349713947) (lf 3178801)) (node (node (lf 1812111379) (lf 1130507970141470742) (lf 1812111379) (lf 1812111379)) (lf 1581121) (lf 15772475619) (lf 3424627)) (node (node (lf 18143888236557) (lf 138001998348358) (lf 18143888236557) (lf 18143888236557)) (lf 57729259987013) (lf 7315742765) (lf 119859653066816)) (node (node (lf 8338730055520019054755) (lf 999917875672842278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040845519) (lf 2056429) (lf 8486403096093294919738))) (node (node (node (lf 145136608681988) (lf 16845832200) (lf 145136608681988) (lf 145136608681988)) (lf 105564995960976) (lf 6510321693) (lf 3391803)) (node (node (lf 10537312389) (lf 138003608715290) (lf 10537312389) (lf 10537312389)) (lf 141300197630113) (lf 9003074085041039229092) (lf 3473789)) (node (node (lf 1302559) (lf 1130517868967493702) (lf 1302559) (lf 1302559)) (lf 128107668971721) (lf 1076488969238724782) (lf 1867876)) (node (node (lf 15436464295) (lf 8781623065464292442182) (lf 15436464295) (lf 15436464295)) (lf 745555) (lf 17249018049) (lf 8486457142587358347328))) (node (node (node (lf 253969) (lf 1130493675819008012) (lf 253969) (lf 253969)) (lf 172627486793754) (lf 1008928926708908190) (lf 3375445)) (node (node (lf 14564139169) (lf 1130496975964553252) (lf 14564139169) (lf 14564139169)) (lf 15235342531) (lf 9076870067985174806694) (lf 6862963500321660567580)) (node (node (lf 14966841503) (lf 118759604551688) (lf 14966841503) (lf 14966841503)) (lf 15772377291) (lf 2056403) (lf 8633977040986658373676)) (node (lf 1053937981860438178) (lf 12544200349672429731860) (lf 3211529) (lf 123158724870216))) (node (node (node (lf 3288473613) (lf 1130494775867523092) (lf 3288473613) (lf 3288473613)) (lf 4362592315) (lf 9445746397716005191888) (lf 3490145)) (node (node (lf 10404369013426501148690) (lf 1130500274902138922) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125908377215173) (lf 61030211084331) (lf 8634085118581622439964)) (node (node (lf 106113677893777) (lf 999917873928011788) (lf 106113677893777) (lf 106113677893777)) (lf 1695823) (lf 141303956300009) (lf 8486511174787770613804)) (node (lf 8707709976289488486540) (lf 53332287332425) (lf 3277083) (lf 8634112170965712289876))))) (node (node (node (node (node (lf 286739) (lf 8634085152666482901082) (lf 286739) (lf 286739)) (lf 3288719399) (lf 15101272277) (lf 3244321)) (node (node (lf 3288604689) (lf 1130512368053829652) (lf 3288604689) (lf 3288604689)) (lf 516155) (lf 9445746396616225063072) (lf 3506533)) (node (node (lf 120409073885339) (lf 1130514568553513002) (lf 120409073885339) (lf 120409073885339)) (lf 5302198343) (lf 13355938164705535475786) (lf 9150638988642703196188)) (node (node (lf 1335331) (lf 999917874464882708) (lf 1335331) (lf 1335331)) (lf 7449731147) (lf 136904835801273) (lf 8634112148975479734316))) (node (node (node (lf 1409392645) (lf 136354877866086) (lf 1409392645) (lf 1409392645)) (lf 12819226791) (lf 122610245001371) (lf 3375413)) (node (node (lf 10403094675) (lf 1130534358420930582) (lf 10403094675) (lf 10403094675)) (lf 106115691421873) (lf 59930430971973) (lf 3408249)) (node (node (lf 10478164982626875818004) (lf 1130511271360757822) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 57729259986953) (lf 1941733) (lf 1572928)) (node (node (lf 10773348923200854310916) (lf 122060287705176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1513254010252492816) (lf 2105565) (lf 8634085135074296856634))) (node (node (node (lf 9887652997286160605188) (lf 138002668584968) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 2523156) (lf 14832853149) (lf 3522881)) (node (node (lf 1237015) (lf 1130500274231050272) (lf 1237015) (lf 1237015)) (lf 9445602264933327044768) (lf 61029808365607) (lf 3408255)) (node (node (lf 4228112411) (lf 138003609108554) (lf 4228112411) (lf 4228112411)) (lf 58829979639883) (lf 24831082578) (lf 7822257251347178405932)) (node (lf 10994736881380318609451) (lf 14698569923) (lf 3195139) (lf 8486511185782886891584))) (node (node (node (lf 1216014783430770704) (lf 1130511268005314572) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 9224227824150620029082) (lf 1585320401323098192) (lf 3359063)) (node (node (lf 118759605141654) (lf 1103509463061299236) (lf 118759605141654) (lf 118759605141654)) (lf 55531042054213) (lf 66527500738633) (lf 102265050841116)) (node (node (lf 53330676293649) (lf 1044942872669356040) (lf 53330676293649) (lf 53330676293649)) (lf 13624713357) (lf 9224480056518695862450) (lf 8412670155297269645356)) (node (lf 26941055131685) (lf 9003002017000365523092) (lf 3260685) (lf 136352864600136)))) (node (node (node (node (lf 1204357) (lf 126458467762266) (lf 1204357) (lf 1204357)) (lf 4228243499) (lf 136904298930377) (lf 3227943)) (node (node (lf 11879456909) (lf 1130534358286712852) (lf 11879456909) (lf 11879456909)) (lf 106115691405487) (lf 6778806339) (lf 3441003)) (node (node (lf 837756402579759250) (lf 1130507971886301232) (lf 837756402579759250) (lf 837756402579759250)) (lf 113263121064130) (lf 129207851638955) (lf 126455380754476)) (node (node (lf 11208532131) (lf 1044936279357980704) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 9445854496202495295672) (lf 136350985551916))) (node (node (node (lf 4630814725) (lf 137998775795720) (lf 4630814725) (lf 4630814725)) (lf 11215908654132681342992) (lf 9224371956933029609626) (lf 3506485)) (node (node (lf 1220629) (lf 1130496975293464602) (lf 1220629) (lf 1220629)) (lf 106115691323553) (lf 13134568226422340206628) (lf 3539321)) (node (node (lf 88521223348365) (lf 1130522266477199422) (lf 88521223348365) (lf 88521223348365)) (lf 57729259970569) (lf 7449960551) (lf 1736788)) (node (node (lf 125355869642914) (lf 7674737355146901635140) (lf 125355869642914) (lf 125355869642914)) (lf 15101206729) (lf 1810621) (lf 8634112156672061128762))) (node (node (node (lf 95118293082253) (lf 134705744510984) (lf 95118293082253) (lf 95118293082253)) (lf 20804255782) (lf 1810645) (lf 3162439)) (node (node (lf 12416376981) (lf 1130512368859136032) (lf 12416376981) (lf 12416376981)) (lf 5033730115) (lf 128108608413863) (lf 3539327)) (node (node (lf 12819112095) (lf 1130531063778312272) (lf 12819112095) (lf 12819112095)) (lf 1486246157188972619) (lf 2007251) (lf 7822284272944942678060)) (node (lf 102815948431523) (lf 48933972369429) (lf 3293443) (lf 128655746220096))) (node (node (node (lf 1433759) (lf 1103500665357533196) (lf 1433759) (lf 1433759)) (lf 12685107373) (lf 123710025179345) (lf 3359067)) (node (node (lf 50029725442067) (lf 138001058676774) (lf 50029725442067) (lf 50029725442067)) (lf 13490495683) (lf 136904835899593) (lf 105563585773596)) (node (node (lf 10805829789) (lf 122060286918664) (lf 10805829789) (lf 10805829789)) (lf 15906513037) (lf 16712130791) (lf 9150539918246993887276)) (node (lf 59926672416805) (lf 1777753) (lf 3244303) (lf 119860995244116)))) (node (node (node (node (lf 1597587) (lf 125359358771296) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1117015867454554312) (lf 3309867)) (node (node (lf 936845490254913676) (lf 1130494776001740822) (lf 936845490254913676) (lf 936845490254913676)) (lf 864796144299262110) (lf 15772459235) (lf 3482023)) (node (node (lf 981886983952621714) (lf 1130517867491098672) (lf 981886983952621714) (lf 981886983952621714)) (lf 1646665) (lf 9224435015574619766954) (lf 128655343566906)) (node (node (lf 11476983971) (lf 1044936279626416164) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 893021) (lf 8633941019886220738618))) (node (node (node (lf 11074183301) (lf 137999849668616) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 6241869909) (lf 3424567)) (node (node (lf 10537312403) (lf 1130512368456482842) (lf 10537312403) (lf 10537312403)) (lf 106115288670369) (lf 125909316706469) (lf 3391869)) (node (node (lf 8117414157133615939724) (lf 138003609059396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 128106595147973) (lf 131407411994799) (lf 1835104)) (node (node (lf 1324114368627269666) (lf 999917877686108228) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1728595) (lf 3129406) (lf 8265042170506912530496))) (node (node (node (lf 11610988677) (lf 1130485979237498892) (lf 11610988677) (lf 11610988677)) (lf 1531963) (lf 123710025195679) (lf 3195211)) (node (node (lf 12416458901) (lf 1103509462792863776) (lf 12416458901) (lf 12416458901)) (lf 13624713411) (lf 8781695141208057757862) (lf 125354795368476)) (node (node (lf 14966579355) (lf 138004683014254) (lf 14966579355) (lf 14966579355)) (lf 15772278987) (lf 2023635) (lf 105564659515436)) (node (lf 129205167055019) (lf 48933972254741) (lf 3547567) (lf 9150539933640156676168))) (node (node (node (lf 1187857) (lf 1130488178797658132) (lf 1187857) (lf 1187857)) (lf 12684992669) (lf 123709890896033) (lf 3318163)) (node (node (lf 10404224882845128286226) (lf 1130517866820010022) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14295834821) (lf 136355080093896) (lf 8265123215508996046876)) (node (node (lf 10805813393) (lf 972878683977744396) (lf 10805813393) (lf 10805813393)) (lf 1062970472298791052) (lf 25233924200) (lf 8634058105779951190060)) (node (lf 95119232770189) (lf 6510288969) (lf 3227925) (lf 8486529211176512684116)))) (node (node (node (node (lf 872488965) (lf 136354475212896) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 1558296054712647754) (lf 3211569)) (node (node (lf 5570207763) (lf 1130512368188047382) (lf 5570207763) (lf 5570207763)) (lf 35738356162593) (lf 15772442819) (lf 3506547)) (node (node (lf 15944730714125) (lf 138002266783818) (lf 15944730714125) (lf 15944730714125)) (lf 40136939708425) (lf 7315693613) (lf 123158187999296)) (node (node (lf 1351717) (lf 8781623047872106397734) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 2056413) (lf 109963645616186))) (node (node (node (lf 1188989885118226436) (lf 138001460477960) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12550824099) (lf 6241820701) (lf 3440955)) (node (node (lf 14295474325) (lf 1130534358689366042) (lf 14295474325) (lf 14295474325)) (lf 7121298999747529801888) (lf 9003074083391570215076) (lf 3506557)) (node (node (lf 2214846491) (lf 138003609075782) (lf 2214846491) (lf 2214846491)) (lf 8560262142083443769540) (lf 131407344681134) (lf 1884262)) (node (lf 1400875) (lf 680003) (lf 17248821441) (lf 116561118134336))) (node (node (node (lf 385041) (lf 1130494775330652172) (lf 385041) (lf 385041)) (lf 172627285327898) (lf 123160269275294) (lf 3391829)) (node (node (lf 101165808402580) (lf 1130507971080994852) (lf 101165808402580) (lf 101165808402580)) (lf 14161633475) (lf 1908841) (lf 7822194192156302082076)) (node (node (lf 8191210140627843104918) (lf 127555697704968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1053962173398212802) (lf 2056371) (lf 109962706092076)) (node (lf 1053944579064430763) (lf 12544182333624451366932) (lf 3227913) (lf 9150593976835685220424))) (node (node (node (lf 5435957261) (lf 1130496974890811412) (lf 5435957261) (lf 5435957261)) (lf 4362592303) (lf 8302034753247350751392) (lf 3514795)) (node (node (lf 102815008792731) (lf 138001058709546) (lf 102815008792731) (lf 102815008792731)) (lf 15369674949) (lf 59930565173323) (lf 123155772080156)) (node (node (lf 123705863938193) (lf 8560262104693537964044) (lf 123705863938193) (lf 123705863938193)) (lf 5436465227) (lf 141303956299993) (lf 8634085127377715462188)) (node (lf 8707709974640019669132) (lf 66526963769429) (lf 3293467) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p21214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164c2ca801f0042219444180a7025a0452539c28704b902360468a7295af16441158ad5872214fa361c6c50d8616da569c8af0a0a22e2568c3bb13b92b3e07988bc959b0e4403a4acb85a20032563cac705352b261158a2f8b2214fa43cc0a7149121de0348a2e824721e4091885502362162091c123023a21da43cc8791152047c42d4ac780e214fa562c8d102822282556c13d118a04fc0a088af03662262529c1c500ce294c3094a5194a22ab44304ac3803e00f255fc5930b22241c1c989048b8b082c03385eb0b8a187455f4a5b844616542c881df03ca296a55fc595157d2aee041807d105529460f681e911b929363038a418d46177a51fc5930b2221141c98842828b28ac1058a670b2a2af455d814502b206cc52088ad0526230c14e813f019e21f408d8a50828b299c55d8a2b0b26164444b8a3f027a05040a288c3115a2934511812b00e6088c00b8a5910be23ac1af81e911ea14143c54a3f94ce28ac55e820b0b2a019c2f585c50c062b0c51f88c2958716542c98293053a05b4231845911f12b0628288f4957f0a4c14e8232957b164c2c88387071223d41c988f29577020c41b4ab98b26118447c4ab78116019a50ac245142a097231dc6c50c752ad6041807d14ee0d8c4154ab38b2616441c9886906c624f2558c087010620ca557c245143f287c2bb461f8c26187c1184aad83ce2172555c02100792aa647a84c912752a9e35985e2946f28dc1184aa58b26164445688b909920e4c45b49dd8a8e16644ee86988bb317642db4aa3927a2a7c4a64aa18066016a54fc399152129ee07987b08cab04fc08e80670092194e2f586b10bc1193e00f85d1008206dc2ed800b0b8a193c18645f5870e0e2449d45d38caa019c2e985f48ba3183430885c50ba2176c3298a7a953b29dc10585950b2622bc48288390712203c3d880f30b97019c2f585ef0b8a172c2ed865114f729ec0204a9b80ce0c342f786a30ca12a660fb81de952f082c2ca85930b222a5c1c18825101e1ec40e082310c3a17142f5860d00ce2a4c07988ac952f164c47b893d15260e2430885d10ca60c341688a5712852a5646a8a4112452a4e0c681b694fb16842cd859514f92a462c98460951f00540f14a8d8446078a545c12b118d2a262c98591070e0e2448a839312252a1e1c9893e950b16540a7829a95071d040e087189503011c11785e30c3f1acc30f4a7f871601d2533c227144e299a53ec2c9052529ee002830c94f314144504a778116020c4234a75806606b2539c12f145d29c60118081007a29be0338a35946a176a533ca6714db089c0dc45fd8d2a17f2535c2271495299e5338a2a94d316443a047158b2a0704297871494cf00641138a670b2a164c2c8829b00e205741af85a10b3a07ec48589470b22141438888e503ce2462533c5950b22065c0f1493983120db41b18939129200bc167800c94cb1654154829294c7088c14d4a61843a292a52dc2070b2a2982515ca2b14b5298651c8a5f853a0a4a52ec227053504ae0958a4e94b7292c0398593147929662d0859d0b2a16440fe8201044606440f14a57872a118252ac6b10c9d294e35985ec855f053c2ca821d055e0a5a528c16900ce28d43014a4f8b2a164c0894a4d8b2a053c15582969497165414d4a4982aa288a523c5950b2206ba522c6c70d1b1ae43464a438c22019c2e885f2836716542c98a3a835f088c0ef4011835e00440d94a418b2a28fe1558292947b11844ab4a3b8152045a51cc22f146f019c30e8a358d6217aa519c5930b22022c117861d0b8a17ac033837f070228b2518c119023604744478873145f00c402d4a2d92820e4c4a44a2b82ba255a514c8e9144f063c0dc4a25802600640d645b58b6a176636185d90d6b1ad42cc4a238b2a164c08b429587321182149c29500de0a4a31cc56d05ee113c1f145d78bae18e250aca150c75281e13a8453140d288605780e0943f1a9c314c6b90c5128762e28659074d286e18483ec832b065400d46338d8a18ca50cc165054518ae05f81348bab18ac15185d50c89285e3618a158d8a189a509c24713eb16644fa862a937b0fdc18489bc8d3b1a742a346618d561982320c6750cfe1902508c65d0cdf1b143374a0f8302121a31bc5d50c6e0942333c6c50ccd28362ca826704d208fc0ee4a0b8d5618aa504c45300a205fc09b4a0782fa014409b49e58ab615344f24a0584ea16c2501c22103b9192e227852705fe0dca175c2eb001a192c35885c2940315d4233867b8d521aac33d49ff832606444fc49fd84ce27e40c889fb844607721c9c39305b20d7a2c7c5bb0b1d09ae2ca826f04d527e62ca826a93ef09cc2d849f58d561aea0cac193032a159a4f9c393061d27c62c8884d13df0e541af49ed873a01d22c6c44b06ed11ee2de858e88ef15bc2c6447588960dea239c475071e0ed215bc091056e08f2236c47b08ee16c222dc47308da16c222cc45b00e211624f5c15108ea0e3c22e49e98a5615742a789e788a609dc2d849e584ea278e22985b093c3107c4efc5990cde277636286b493b7065c0ed49d98aee12bc4ebc6a70d031ae434049d58aba153c4e9c52b13a3112c2d849cf8aee16d44e6c6a513971b1436149c9845206e24e3c3f90fe70fd43f949c587860f1400d49c38a3a1d024e0c27b04b526fe21a83bd083d1ede1fc83fb0f6d) (ReplayFast.packedGroup 6 0x534119808111a9010e1198043114506de52181b68467010c0ad815d113a0a0c021815b112e17a4064889102ba227410981511126020409e807100de164c2c88233036e130c29885431136229c264889f072622841c380670bd617b435886b30bc2184c53e889904b214140e44531913a04f42d0859b045a0b14575892f114e14c43c945e980de16442ca8187031a078c44c42338086056c0ae889d112e0544449808104261834358861d0bd208cc5a545e982b6010c0a8889301020324448889702ba2274109813d0c2219dc2f980670c1e1a8c30a85e900e201bc2c88a7d1132063412c81c90a662bea53ec0c902b622440a88893010201bc2c8859503be2d040f28afd10ad29be2c98591070e0e245a6428580de0a12493c06f0a7d1e4e10a80830c47019c2f586b10c3a08ca142c8ef0c45010e02182850f2623be0a8815d11951e4e0378043050a188a188c3110d370c5c02046258d721a6c2a3462392622a1446a4285849a0a12303c1e503850a1602188c302a223e20a2c5930b2a0a1c3c9404394de0a14021814514ca23ba0a2c28514de010c0b0807100de16444768a7d0a7e0512021c15d0c0e010c30486950c46246404082070465010e09e808102d205b4303815d019222f408e89270c4218943518677123221c42ef85f3040e00f40218067004a0e8458e8936924f04640ae811b023a2464438888d040e08bc43ec1e510ed181e0ae85c394ca248a183c02300790a160b080c70192057c537808100de0c1c45688f10c0e217c1428119023621f443b89270b8623c4475820f03ca04f4476892f11f62af451c492f80e201bc517492783ca2d040fb88ed11b60824011822f007a290431042858c0e217c06488ad14de020409e806f0b2216540b483eb0c120a1412c869511d6188c0ef8b4103ca08bc4764607819222b45378081027a01bc2c88595023a05a41f5860904b21a5447585e703be079400f80468b8704f4038806f0b222d0455088eb11b6083c12c818907d6046c43e887703ca070c29f861311f61acc55e8b3687d702845b080f6860f05840648081027a01c403785a10b3e166c12688b307d602842e18119026e2d8c0b482c50c0e18245a086a30d2a24042e485df0be208340338927007e003418b830705960c3c494492780d201bc0118b0911bd170e12683eb0102031c09e8069065a24bc49685c3003a007c011802510ca237c493805b154207941b38b4b1256081c1bf8a3894df0204063813d0b2a0a741498b5d049a2d8c19683eb125e24b42e1801f0046009443288df124e2a841b38b4b1256081c1bf8a6f0085170e06488b301420584063815f010201c42cf85930b36164401f85db0d62170c00682cb06be11644958487059e0b444938929066b0cd4187492f865a032445980a102c2031c0af808100e2164c2c88aed007e176c35885c3001a0b2c1af84591256118c4974aed803e0094432836d124d24be06488b3010204f401f85db0bbe1ac435185c30c0e00340b582cf162a249a1f5c06f0b2216540c3818d15d90cb60b080c70192057c2c9831716d224b41f58927065a24bc237845887d703240b080c707d6057a58ac11d06da21921f5c0710b261164237892f07d62c544944b6381921654149824d02c2031c0af8081027a01c42c9811916ca05ac30386a30bbe2d8c18b845916d224b4237892f07d60cb45b34b69862e01c4191832b16cf24a458a892696cb058406485950526031c0af859316152d8e040804296c3164c2fc86b30c0a2d7e585816a96bb0a742ca8293050623c257ec01f023a011a57bc20f040a243a064cafd15ee052c0ab8155027a01c42c9859111f224c446a8b1f0102242c1078b5311ca008c0c48a71007a176c35885c316b6251c1af82cb019200325adc07100de16441c28387127e255c268c4d10a852d664ab8b578a0a251a5aac21712192d4e0378a26945301bc5144b51863e0c325a7c4c303752d364688393119d2bde57e824d02aa2bda5a5c90f049a226a5a4c595043a2b7a5a3c2830f2d185e33b861696872d0c45f4b3183222cc25a2c65907512d0e12c890c968316442ca81f503bd2cfe10f853e967b194c0334b3b806607dc59cc19103592cde2f68066966b23f412c890e96672c3c1524b318b2216540f981e0965f29340b44b2d84b203da43dc0791659215600f802110f621545508880965b011c01f8b2b94821792594c25903852c9e21a83bd08412c9610e8296963301bc58c4b239446029c09d4b218432078a58fc5910b2a2c3258ec36d12992c6e363863d8d7218f258cc06904792c5e048823c962b0b541874b138c2e19dc2f44239811e07e411c4aa1811e07e45504b11855e22c2587c6a90c892c360cb822103c52c2e23184588b9f185c00686770b9d2bf60d98afc961307e411d4b07843606e2582c5771607166435386b90d6d2c0602c813a95ff019c51aca35007d2bf60ab88a295f714fc4534af98436289a33dc67b08d11b0e36186a495ef055c4984af58d8e19c635c86708d531aac3544af38be6019a578c8b30366227232fc6b90cbd2bbe1af892a95db078c4804aeb8b221654143879695d3072430a86a30c1e2b9e5498ae5898614e2571cab312552b86495838712652b762c8859515b92b7e0aa829a95bb07840ef801500de288a56dc0a7022d06ce0a981b295b3)) (q (ReplayFast.packedGroup 6 0x584142411f823e05740f545038422242a0f5c11f0b8608ba08fc11901a21344497822f00862c7c09e89011266232c108811b023a019c44188650bda2a8443b86b311be07942e386130f250346268892f045e010c58f813d1122019c2f686b30bf2184c09180d1029a05442a5811f0a0603dc4858007013a02840e1887503ca2be4046889503d6215a281c15100862c7c281454b8a0603f405088a28a070964485411f8232010c58f84d1027a24bc4488067024603440a8814d0cee17b435986130bf208bc078890b0a062be408f886703ca152a433c07100d2167c2c9859d0b22016c009803506be0dca281c06f027a010c58f822f09a224bc4488067024603440a8890b15c619dc2f686b30c2601c42cf85930b3a164457c85030a96079443b886714860dda2a5c1c303122392281c043125e2c7c268813d1122019c09180d1003e19dc2818325064603644a5450380862c7c268813d125e224457f412389a224bc02180c900e201bc2c98591150e0d7c44082d71169034609180d100862c7c268813d125e224403385ed0d66184c2fc822f00d201bc12c80f7000e070c0f2823a824703440218b1f09a204f4497889100ce17ac358860315de2312068c0c900862c7c268813d125e224403385ed0d66184c2fc806900de046406885030246152c12c8ae301fa001c04e81c3110a079442ac03500b5152e462811b10fd140e06881190cee010c58f84d1027a24bc44880670bda1acc30985f900d2140c12c890301fa152c004800715f6070c0f2805b157a0c8c4364503823219dc0218b1f09a204f4497889100ce17ac35885db045e24244628323023a218455088dd004600fa068c11900862c7c268813d125e224403385ed0d66184c117822d01e2240c2a580d10006008c42a88dd10ba21f40e143a5864600fa068c67701a2118c0218b1f125e2244268813d00ce17ac35886590a060e94469450380862c7c268813d125e224403385eb0d62180c141816c89fb13f428189dc81a3164c22c80d095fb226442b889510ee181e0c486068a97047446288c1031207ac0e140d1925e13440648043163e04f444880670cee03c407781190bda1acc30985c704f201c42cf854b0b2616742c8855d02be235408d811d111a029457d80d115fa0f8c179835f00360ddc0c38877001a079416881c3120d2bf605280c495f7010c58f892f1122134409e806f007200c4571886694870b5c1af490396a6010a33bc043163e134409e892f1122019c2f586b10c0619dc52188c51506240c577ca7d1215240e2f586b10bb608bc0218b1f02322a8446e802306da240c18f80408cef24bc33b8a8700862c7c268813d1122019c2f686b30c26096457d81c303ca2bba57dc04300de061c0dc4aef845e2bb6034806f04752af60218b1f09a204f4497889100ce17bc351865100de2af2571c0670bde1a8c328831f059a2af618684c30379047e451888d10e2028408f80f6950f010c58f80c9150b29a456988be86a314141a84a7d8192010c58f88af027a29f2541c043163e231406488af027a218408e890b14fb056c44c83eb04f605a2448c20f16a919de03885930b220d7c00c8676910317bc35186510596006418f8b4f061919de021806f03711346497830500862c7c064813d07120e042fa88bf121a28ac4ab895106c624cc0a8815b10e6096446c88a7023a0faa1d4cb0b075108be1178677121e057448c434d8a0a0d321a4c59109a1002e10782590012002c07e8349039119de064822f1162010c58f88fd04b204f42d0859d0cee231c48c815b11360fac08c811b023a22044318b5303f621da33bc151123108be038806f0b2214fc11745e9864e172a117c6770086299c4488a7d00862c7c53385310cee032409e85a10b3616442ca8a831292019c11785ef1152231416286a304b21e5c32885050bd125261c38948845f05440218a67163e14c453e813d00ce17ac358861d12162d4c47281e7045d2a0e46c815112ad29f6021867714ce0a0c44845e9929201c42c985910a5e17a40a888d107260d7c46782cb05ae0c3418f88cc8bd301c42c98591128e0e4c1af893f05960b5c2f449498b2616444a48a6e9487054448549498712054430748978726251a448c8ef12611e4e0218b1f120201c42c985910046062400681c50596141457746778b3616840b0804300e21644037853f14ce0b1458f85950cee1e4c3cc87cf03820a1c4804793963e16442ca829f1506240233bc043163e01c42c8806f0a7e299c298859b0b42058416280c9027a167c2ce8793053e19dc4598045023a04dc0fe86e48f2716442ca8a390f321f3c2998b43126519de14f89330cee0e0c1c3838915c519de09e8a368beb17d44a0838512911846498815b113917ce2f580668a632bdc1048900808701c403785910a7e010a119c8af031a06da021c04302b208cc188c311042a085c478431191f6084c49942338466255c298804302b208cc06485930b2223e449888bd0622242c12c85f3070e0e24307ca87128d17ce188890b031a04f403885930b22019c2f685ef0d661a8c3098651039214144a3839306be24fc16582d7099217a65a88936862304f4038806f0b2616442ca81e30032061c0c8835f11ca251c0118387036e019c26184c90bd624fc35885db06210e9619183a4869f14141a745318086) (q (ReplayFast.packedGroup 6 0x1c4064800500f20214004885911760d8c29f8a868013001403c808500122acc0058151128e002c0a8806f00e2010c5178957163e242c0a7893104b216442ca850502ea2d1a050c479076900260058151000a021403c808300ca251c004891880cb21c41b1894c80bf21cc1b189508013010c58f800500f2002c0a8890b029e24c412c814d11460284497805f00de0b444ab88710a0a00244728aa102e208e2005c00501060204463800b14ca2322005c005010201e442d808511a60d8c468800b059e0db4466400b800a020403c885b010a234c1b188d100862c7c462892f11b2141404188c700be232c12c88d502b6224c05080091182063c0fc8a748013008c0c485cf0391001602180c900e201bc2c9859101a2001445b839306922a1a002c0d100862c7c09e807100de0194002814d029e05442ef81eb00ce17b435985f90c26195c07683490b22164c07683931216002400580a101fa09641424009914e002449940ed913e241449480098142096407e400580ca0344021813d00e201bc2c985910b2a00240ae815b0bbe24bc0028123072603b407c85f90d6617b4033861115c209643d183eb0a66236207cc0f901f6028412c889c81db01bc038804301a205742ef8b1f027a05b427e8066800b24bc004815b02ba01940688043027a164c2c8859502320d2c002811f0726184457080a104b21e8c07e85330bf6236407686a3023a0dfc2e4887312a224e4514411f9282233c2fa8383023a2aca002c119069624bc037807100860344004815d0bbe056c032822f027a01a42c9859100ce17ac2f686b10d66176c2fc86130cae047c1a783930016028407e8259119624ac1968351000a00fa005c89d1142002c1a8434f92520964281434b925e01bc038804301a200240ae85df163e05b4268400980862c7c004892f00de01c406885df1456084411781c794ca23fa004c92f008608bc06881eb00ca2c7c09e806700122994515834b038e16442c98393027a019c2f686b30cae17ac35885db00ca0d3c1a8891e869f01c416580050d360c3a1a5c0d11239071e0218b1f11fd00262f686b30cae184c2fc813d0b2616440e380fb01f200241a58259125224cc1c9835112550d2e2f686b30cae0d2c55f41c7827a01a42c985911216047c0e3892907260a161a7892a838f164c2c8859504b2140c14287a2823f23644998a3104b2079407e8007038501960688043163e04f4038806f0b261644032814f02a224c42ef890b03d6019c2f686b30bf2184c32b892f127e0e4c4ab834d128d01960688043027a01c403785930b22047c0ae815b00ca177c2a5860702460e4c1a48ae104b218441f581c68c23229c1c388a08247056c0ae80d100862c7c09e88cf16c2048a303cb1f120a0d240b645df8bbe083c1088929069224ca2efcb1f120224141a488908a97019408f815b02ba03440218b1f027a01c403785930b22019c2f686b30bf2184c0918393069213f42a580f7000e02840e48a79114d152e08f806509fa17ac358860302ba04f42c9825916be232a27ec5eb0d62180c0ae8043163e240453e88c48247227c482892901422cb2032c123125e01940e3c94911b101960218b1f01a205b403280ef01e20464117807100d2046c08e81c707060e1c559888910d624ec550887711c6079401181890386185435185c90bbe003401f82cb062e0c3a0e3c11d00ca03bc07880ed146221cc1bf834703ca07e44a881c711d224e430a86a30b9105b655f83871219048e08f815d00862c7c091816d11221e4a0b6c11f02ba048c078811901a208bc09e85930b22019c2f585ed0d621acc2ed86030bf2184c32b84d10a060e4c0b688d911de23441a6c00b069905b621c80f10232056c0ae822f00862c7c09e8593023604742a583bd08b2118c0b6860709fa07241418003065a00fa303c2831265152e43a885715422bf2281c119119e046c08e888710d22a8443b860711c113460218b1f027a019c2f586b10c0608bc48088c515062a8453888dc82470464068822f00862c7c09e807100de0d244678905125204741078869154229c4470411f81a203240218b1f027a165448581eb0246057c2688a2b0422019c2f586b10c06047c2a588d4823f03240218b1f01a207ac09e890b0246057c2688a2b0422019c2f686b30c26164c2c8811901e2047c49f44d1845e010c064815f14ca0344038806f06922472091c04301a207ac58f890b027a164c2c88159126209641078067024617b435985f90c2624bc07b8007039224fc4ab828587262d5a0f5c5930b2224fc5ad8896824704640218b1f01a2242c0ac8931041e096409e85930b22019c2f686b30c2624bc49f8957023f23541c9811b023a251c44688710a0a21dc0f281c681db164c2c88a2c81a303240218b1f027a24bc26880d1117e22bc091821100cd03462c981eb01da16543d281eb01da0a14068813d023e140c0ae88ef07d62272281c1eb050a1344497813d0c22140c0334611823e07ac308411f83d603bc08f41eb81a207aa076c0ed050a0344268892f00862c7c09e867700ce140c0ae879392020844499450380862c7c064815f0a0628aa33bc0d1027a164c2f586b10c0618445af88ee8c2317ac3588603050a08bc064813d0b2a057c53288c90a97297c0b4428581a2031c0ac861081db0344076811f03d7) (ReplayFast.packedGroup 6 0x167c2ce804506ed0d062ca854a864b017c004837d00e600142ca80f301e2047c07781eb12020a5c15488fe81df017c004839d04720e541be886110be0854077411f803e01242f186b30cb60e9a02fc009000a164c08f8081010a017c55189eb153e233a02fc009023e020403c80850c22020c30385fb04b201dc00285930ab6154c2ca83050bf21174309834d08f2017c26e836311a623dc1b3847109920c941a0879c8c27086c03a45f980120e542fc46118b2621b44f5885a88f30c142c9855b0aa616442ca834d09ba11e44f588d111b2230c28283ea88f3250c4a8850508f1181e2c988c713d6245a2fdc5930bf627ac46281eb10b517ee43681eb121117e608f808500f2020c00485910b2a0e3c1d48943122e21b40f589090bdf09642f0c5050f6511e6182855b0aa616442ca847911ed0c96192831f1269047e2c98009000a295c00480050b26047c1be8460869308a41a444c7853e1e5a1a6c591167d047e08f820f028e0024002859300ce17b435985f90c26195c26385ef069a17822f7c4c7001200142c985e908c1140e2c885028bd30e641ce8940898f00240028593098e1182237c325064625142378942898f047c107814700ce17b435985f90c26195c263834d0bd61ac432c8009071e0d2c4a145cf80da01cc11d454b95521ec21a6c1470699140e114853e898f047c107814700ce17ac358865900120e9c002859308c20ea61c7839d12a10e9e2c983a8823f002408f8593000a295a08fc009000a047c26383a7042e051c00480050b26019c2f586b10cb2152c58f8503163e164c2e785df800a2a422e7c38f12120ea619183a88a970e9c10b81470012152c07785df0b9d178614a893a8b9f00240a3821700ce00142c985cf000a164c2c8859503be079414a85eb0d62187410b82311225177e10b81470b97019c00285930b86172c2e7c07308c1172e2f586b10bb616442ca81e303220c1c46d45c3800a164c2c885950992118403981e3030e06da077c067001200142c8859504322cc40f581df03c607940c380ef153e17ac35885e101fa21a2077c0670bda1acc2e385eb0d6217842e1802309a223d442f82d101dd170e2f686b30b8e17ac35885e111c62174168801f01df03bc023454b842e051c03385ef0d4619440028593120e23ac27e8503852a241227ec0050b2613240fc8909071e11821d3c009023e00141d384c7953e17d21d3c90d163e09e41888147000a164c03385eb0d62176c1d3829512810e9e0028593074e0c94191895512a20e3c237845c874f00142c985910b2a010400f802308c221cc474807315310726104821311d9047e2c9800500cb0e7423040098b26164400481c9072624fc08f8065098e24c41d3813f15290e9e4ab83a704220e240c684d1899206da263c065028e0964263406580f2021403244c792ae084426385910b260e4c49f83890b960d462c885950a5e1eca08fc00912ae16442c981c9072624fc1c4890b163e23e410a84c9023e0d44498814709a1047e48581c90106047c10c891889a3131c2c885930726172c49f44c78b22164c1c9893f063e0c8c49b8361129907260048957128e0724040808300f2235448c8871055e24c40f5890b0a0a09642c885950f6511e626e83eb89921eba0f5c219168107260048957128e0e1c0e4893106a2242c28281ea874f23e42e18a6683d700244ab80eb0b2216540f589190b8a2b3c38b41eb800a165410e81eb052d0d46002859514c507260048957070e051c10b80670bda1acc2fc86130cae072458f834d121507260048957070e051c10b80670bda1acc30988f906a2242c2828259031a07221a8c8f90012255c1c38147042e019c20d841d06a2246410b85910b2a28dc0f281e1030e06440db88e5098e07bc4ee43518bd61ac42f085910b2a08645a081df10e2079407e40ef81de00321a7c0670bd61ac432c834b86460e9a196c285055e234a167c929052e0aa448e42858716025403a4239945624ca101c067143a17aa08fc00500ee020c03c8085121601d41c58917168221b207ec01f009503b6036823c8013164c2c880ed00120e4c1cb804306be24fc48582d7126e009418f80fd129a0d8c4388079023e080c10f8229123223e40f4818d038601045208614823f0e5c51740fd810a0e045178203045624c40a38afe801303b42c8894700120e4407e8203043e08a41158225123223e4498890b010606340a3811f068e2ba208fc3910b22047a07ec0fd001108be04183850bd100264a38591129a02141bf800900e6080c114822b044a23e4498890b031a051c08f40098b22002429f41f986fe0b44191830c8013251c4a6800902ea24c20f5c2a9124505d60028a4a80130e6c49f832305a20dfc0428591028e0024485820f00ce17bc3518651061a05b6261853a801316442ca8b1f03c623e40c8821300122392091c08300f2218a08fcae5036d03d62cf859d06ed03b607980f5023e08ac0768930823f00142ca80ed053624c207ec391145d03ee0f3871281f308ac14d40ed8b22165412c890b163e089402181e311f2251c0c381910426239401180ed15aa2532076c591010a0dfc0db8067098617b42a186b30736171c565893e81a30e5c29f40c9845614fa021c5950b2208940f180190b260e5c1af400b844a14fa004c067004628d2002c59100de)))) (q (q (ReplayFast.packedGroup 6 0x142c9846102d907e600480050b2611843034123800a02040418a8b0245026616883850392001403385eb0bda1ac435985db0b8e07e455c85930b2a001408b80a7013206cc0c6800d0042093443a41f98b2616540028117014e2aac43f418781de002400285930b221654039837d07220e741cd871d0c0e061c08b8015014e078c11781f9110e019c2f586b10bb62aaa0fcc0ef0b2a01cc2c88593000a061c08b801503c608bc0538009073a181c1c885d30376130c26681f8845f2bdc29888fc83f307e44a78943045e245a1d2c71d10fe242401083a48ba716542c9800501de061c08b80a700120e7430383910e3a0df40e480670bd61ac42ed860f0ba62aac444460f8e3a2aac44545d386fa03bc0e48009073a181c1c8871d00e6174a0c3c009073a181c1c8871d07360df403988b1117222ec45b82090ba503be0048a69000a164c2c8859501de061c4598239022e005c30785050c9f24ac1af83951261183e0c3860f04322402142c1b314d214143d74187830e00142c98461030e002400285930b220a141af8017144622f2142c0ef030e29a4002816d050a0864308cb5912150a162d0859f0b2616543c9421780122a120c3c217030e01cc0778b1f0c9e00245348005117622fc1428ad2830f002410b85e900e603bc00285930b2216540c386110366045c00a81e310b60e4c142893c8c2322ec1c688b68bd301cc0048a69000a164c2c88595071e0ea41ca88bb1286045c282801503c624220c3c21700e600140c382851299061e004860701de0c4403980050b2616442ca81870366045c00a84d183c6216a0c3c37d00e6002453485910b2a22fc4568ad303d6078c42c818700f2134210bc0ef001200142c98595042e17a43038611163e224433b86528c23002410b85e90c0e03bc188885e8bd301cc53480050bd22a7c1ca86110a0a24ea42fc073000a164c2c885950ca606cc08b801503c6216c1c988f310bb093444f485b94d21ebc42d85050f39216e4538857849a23ea3d7c8eb049a2262329c08506fa01cc0048a690b2616442ca88b7117e0e4c5698b3103d6077c455885903ca019c0118653009507e6191808506fa07e4444802115fd085e0778217069e193e2c98595000a19da1a7c59500e616442c98005022e00540f181b314d2193c1ca834f0f4b052445388a108f3141444c434f912229a43d2834f08f2132412688a68f4b02141be81f90f3b23d43cbc24d1141193e0d9864e8d37236409588728c9f23e41d3c24d11450d3e48684c911d5085e042837d001229a445f8217074e2c7c56983950c0e0d3a1d3c009117e085c191808506fa29a445684c9074e2b4c1ca88bc874f00240f5864f10b105b600488bc81df002400285a10b3e164c2ca821f0f2e164410f853f074e05b407743a780120e6c45b81b3113e1a6c12688f282db0e741cb894702da2c7c004839d0c0e0df4328871d043e00142c985950f3a045c00a81bb09860e9c0fc479d82da2c7c004839d0c0e0df4328871d043e22bc10785d282db0e741cb894700120e74303837d043e00142c985910b2a05b408b801503c61e74107821311d51e76328871d043e174a0b6c009073a181c1be86510e3a087c2c888ad042605b23cbc8b3149e045c053865b073a24c23c9ca4f022e029c32dc65b00e91c760048005010201e404288d310da04ac45d469b801200142c98595116e19de08b8015160d196e04780910275195e52a85da8ca30e441a6460f801200142c985910b2a22cc30789008c23002400285930b22165445b89050c1f2a3c08b46078292228c0d988bc8ba716440b6c16d03f3174c0fc45fb88c224c20a2c283028917e62c985910c1d17862d085930b3608e44ab89eb058a236414f871c8b972a2448d454b80e60a6a0bac22b02e911e656088fa865b051c09f832d08f1002600485930e6113f62c98591102214bc407432586220c9451540ef873a03ba23cc14712610e9e107890a855f001453040ef8722253202fc0670bd61ac42ed8041000606da004c0050012017c07780770102020c042832d0c0e087415788d306830e3c03a40ef8012164c00280ef08c10cb62c9892d13d6232a167c21d0659071e2c9859106bd03be02f80090ab6154c2c88399073a08e40778929038e299c26e873f0a5e1d020e3c00500e6165402f800907320b3c077c05f00120e7411c8399071e156c2a980ef125a071c53388f709ba132439f41c7800a01cc2ca805f00120e3c077892d052e0aa449040ef80be00241ce8239072a0df42c88595064603bc1088341038e299c49585050f6603cc10141c780120e741c7834100be08e4077821106460e541cc837d01d6156c2a985910b2a13741d38505038e019c07987b2874f001448a8aa9152d0d0602f8009072a0d044958a65123d0d061a0805f00120e7411c80ef0b2216542f0434186fa017c004839d047203bc10880f300ce071e2f586b10cb20e9a077c009073a017c07781c7163e299c48041c780120e741c780ef0646017c11c839906fa03ac2ad855309ba071c1a080f306a211c62ca87b08683172c192c20b042a23b20e3c8fd11d6132454e40ef80be03bc58f81c7120103be02f8009073a08e41ca8399071e0df42ad855309ba0c941a0847101de07ac48088eb055e085427e8aad0ba503be02f886501de0abc09f885a88e3) (ReplayFast.packedGroup 6 0x61c0dbc8c3049a224a0c3c29f15d60a2442b8505049a23aa0bac01d0392051c2c98175122a234414f8087030e251c230837d036d061e48a88d1053e166c2d082c50b2a241c12c879882eb007403281c9028e164c0ba80f90012061c46c846114de16442ca8073071e077c46981e5011628da0c3c1c9010e0a7c0a38593030e0e1c23081b78b22165403981df03ca28e20c3c29f028e164c23085910b2a01cc1d481df03ca28ca0bac59b0b420074162806502da00142c8859510a620e4419850504b2131a0b6c5910b2a07e459a8b4680cb1644032812380e2249a08fc9eb001103e6002883a81eb0dfc55b40658b260194004401d800a007441f40ef80f6195200ec061003a056c00440858822121a03fc005107d018e0028852803b00144188005107e007410c81eb00c603d404a838d00e9018e2ca801d0b22086459881eb03be079403f81470bea018c0048083812a0d0203fc01d03d6167c2ce865106ed018e0028837108e20d44158213005201fc025cb3d009501860028837049a20ba00ec05d003a2a14002855b0aa616442ca8837107e211442982590a0a213454f84dd07d6210a00ec01d0699017e00288330112211a02ec0051071010610f823c803b0e74004c84d000b1654002801d14ba007400285930b2216540418009022e005c2a5835e8013007400480050b2a010453188ae8083017c00488ad0b22164c0418393116e0d14020806300ba018400e8a690ab6154c0428a2b09ba2a9438a870f152629642e88363064622ea042c01d0b2208ac0684083803a00142c985910b2a020c08b8015151a164c2ca8083000a045c00780150366017c00e8a69010a28ac0fc80ef0256296438981ad14a103be0208a69155a1414562408582ea0072041c01d000a1654531801d000a16540774041803a047c0418041000a29aa041c01d000a02040428083059e048a020c11f000a164c2c885950082045c00b835f00e603e2020c11f00be16442c98393003a002445688b71162081c0208a2b0712132452d8232823f007408f80831692048a041c083010200740048b111151047e08f801d14d205b42998a2a82db047c1be8ac90039047e534805f003a03e4111822b03f2171451540f98b2a001414d801c81df03e410b405f855e0072021c21d0535007600480050b2616442ca801d1166045c00b864f0012007445985930b2a001408b801514d2010c4788b1f120214144e4823880930e7428140438012007457888b30b2616540028117014e220c527811901de048c56c8aab0bba1acc2f180430282232c095804910c9010e077801d121e002445985930b2a001408b80a71106048c55585db0d6217ac103806706fa17ea00ec0ef001200142c9801d00862c7c117809900be16442c98393068a00240028595023e22dc08b801706be0e542fc411f8b22164c0028595023e045c091801706be0df41c5839500ce17ac35886590696253208fc009000a164c45888bf01060e2403385eb0d62196408f84611179047e00488bf071222c4041838b069622ea04cc3970a05010e2c9801d00120014021805f94ae181a021c5910b2600741c98009008622dc47981b310b9010e077801d039201042c88593000a16540218117002e0d7c1a7838b072a2532021c1c900820d1400488bf116222b455283890106010c0e382d7116a0c7c02f4043872a05b2020c5910b260e4c0048005072e010c0e3801705ae288c45a88b1116e22b44578025063e020c02085db0d621834573401d94d2061c00e8b1f042e06cc3d28187003a2c7c10b85930b2a001408b80a7002e005407781231122026408f893b111200840db806706fa11844a341b78bd61ac42ed81b6823f061c00e8b1f042e164c2ca8005022e029c00b801501de048c4488099023e019c1be83871479047e5348b1f0bd61ac42ed811f0a0a241443f8021036f00fc18b81b900e60c3a08fc5eb0d62176c555888e803b02640c380ef001200142c98311003a06cc08f81490c0e0a5444f411f81de061c04c8311003a06cc3ce8187062203bc04c801d0366164c2ca8005022e00541c28a69023e06dc2e58387068e0dfc2f08950836f2b7409181b3036e226c12688ec823f0a142ef8956803b002400288bf042e22c445c88b7070e007454f8606803b020c03385eb0d62176c30e80830b22165400e801503c20794118401d80120c1c01e88ab003a00940c8801b05aa22d204cc18701de29a404c8b1f042e06cc09181f90f4a085c2c98595000a045c0538891060a17d41d3811f1112008403385eb0d62176c01f832308de17a422e411f8b260014230889100ce17ac35886030bb629a42c98595000a045c0538a4f02320e3c2f483a5023e141434d829f02d10e9e3088a68851311e445341f9922a23f4282891a8133061c077800906220a2404c860703f20d3c2f4409981de061c18882890b2616540028117002a06cc1c28461030e0c4407782890366164c2ca8005022e00541c28ab9030e03bc188828902460c142fa809912322b740dbc1e5146d026614481b30246164c2ca8005022e00541c283050bea02644858957031a2aa40db43858b22165403984d085130c142a9855b09ba17d400488bf042e22b42648385051211c21c2c0091162020c2e188bc830f061c2818187000a164c23088f9030e0e140d983a6870b)) (q (ReplayFast.packedGroup 6 0x169c2d2835706ed107e21a841e90a309dc295805903f9213614182a29097101c33648478b7a103416344eb89d60d32422c3af090d210e26083da9083114c1bb483f848e144c3578578907b12ec316483b815e04e241cc287139d20de4fa8244906b1a9c419c629048920c624684ae8ccb091c28986648c6f18dc364482f84a215e42eb86ae905b007c01f8b2b01f920ae0bc82c28f5f05ec09b47a58b161b223cec623085d19d633a83da8b6b147429785b4833306640cd85668b4716a42d1859b047e159c0cd89f88f2f08145794793936e11944c84645829e01d2013c979004e260a2f9c2a30be6191238ec9d70aed1c5624684b08e1f2bd421046c583d2011c58981c28d83088c03a46bf87261af629183a88d7702ac08b453f80da01ac29f46b9846e09cc295805303f91ade29383488d67054c05480cc8d63142413c81bf04c91aae14386a38d8615e2350c4531601020e04182c887d7104c1f540838106121a34fc48b095d1a761dc83f107b91a6e1dc83f10b6e0f7433086c88d33104c22684808d2f16f42d8469588920d02348c0a7021d1a2e17b83468d0b15841a64683878218e233fc223053119f61e083408cef094c1634675898211ca336c44307820e92335c44500b2041c09c46638506094232cc431097a142a32bc2ff069119561fa863107b9194e0c082c28c9f09e4133464d888a0d741a74647888e191a324c2e50681191e083838c8c87126c00d463189821ab42bc46238cc20f7230fc223052d187635385788c37030c18346198936126400d461187fe0f741ed80af05ca04ec1bd8161073e11aa307c3c1069d183613785b08c172c3c151460982fe05cc03a460787de15e2302c0bf0749180e0e983a88c032c0c2ba45fb83a609922fccb030af117de59385f58ce617ce35485788be3123428545df8446098456f4335888a0df216ac2d5066905a60b485df008d11d61af82d708e917be01b81b08bdb127416745eb889a04ea186c025063e0c3432b803e890b14ac1bc447f88220a7e24285a708fd052614f8143029117a60878113015a0d3a2c3c06904750b7619e8586828b12840a242db88a216c215ec2dd05b6159a15ac2bd056a16c22f2c09504790ace15985b08bc7148c1c245e1892e0d322edc44f0b6107b61488074810708740ae8082834f05742ed4189831207140f681a6814b029406645df954e18122e8c39d0ba1176e11589ec8a6714cc2f2416b949a05aa2e9c44f0749174611585408b9b27fc0d645cb883a189a2e4c5230b61171e02385e5148200f22e2c6170389170e11582988b5f18cc3134543840a079c0c4861f038907b62a186148053081c03e802903da2a022c3c58709ed16662ca89fc8b1f164c4f8458b8d561a722c4c6ab0cd5151e355868288df1ae4237441b8d46106a2a1c6a30c1514ce35185f68a631ac42f945178c92191a28ac6490c85144e32486308a23192430d45038cfe19f2268c67f0ce9131e33f866c898319fc33144bf8cfe180225ec6970d2112ee34b8684883b1b1420e447b8d8a1a2a23cc6b30c9911de360859888e71afc2cc446f8d6e1662218c6bd0b3110be35d8598885b1a842a3442b8d3e151a20ec6990a8d00362e6800c883717240064149810205221f5c5690b1d0fa62b4847687cf15a423d43e5812611ca1f1c56b09790ea62c8851284cf165413343a78ad216221d2c56d07c90e362c9842c870b164428b437f8b2610ba1bec59308610d3e2c9842a869b15ac25d434b8ad613021a4c56b097d0d1e2b683e8868315b41f143078ada0f9a168c5910a290b3e2c88510858f15a42c542698b2a09a2132c59504c90afe1a28048855f001451f429585b227ca144c00510950a160028846847300144214233800a210210dc005106d085e002883484270014419420f800a20ba0fcc005105507ae00288508297149c2d84149965e00f20a2c49f003504ce34b8618826304cc2d78130825714ac0fd40f58b7e09cc4e94067858e16a415f4049803a2994030401d828a00740028049108a20fc0a58a4f0252046409581b3000a164c41d882f157620ac41682090292009c03380470bc61acc2f680f5108e27ac4264067800a07940f48add10710126002883f028a012458f822f003a06cc002883b156220bc4198149053e07ac0028593149e04640b486090d2a17c4033837d08c221320f5c15710990516024801d0b2616540a2814b0ced0516024801d028a24ac58f890114d22c1c28280150472288c0388502828b29a40248b1f003a00144228839028a141442941c982ae020a0a2c0051066050c10d8b1f0b2616442ca81450ca207ac0e484c30a8606ec0388175802a045a030c0051079012603f801d0366018200ec06500fe007458f8175000a01244264175800a21140ba885283d7086c2c884cd0a750726002883900be211c4218851041e0dfc1688321153506de1c38956828b0e6c1a4401d803a01960028830803b01fc002884500ca00740a28009036e0a0c2ca82870f3106de2c989eb0392051c14e8063070e03e453b8622830f107420d89dc82eb00142c885950bde20e20b6c005108905160ba814511ea251c0ad8796828b05d4037859b0b42007416280650b221654004815b02da077c0db81e5028a07240a38187053e021c57583471471061e5a588ec82db166c2d082c502da) (q (ReplayFast.packedGroup 6 0x1e2c170c5790a3e2c0a16fc527089e0bfc2d1835f05be0b84183834106920d3405783ef033e137c3aa45a385fe149c227838b06f60d4c036856d119a0c1c1a080af00620fbc49c886b00b602ec09685a30035233617f8527089e0e2c1bd806d072e15cc1c9856d0aae15841a4834d006621ac02d89c50b5227fc0c7812d09ba0d1c20584f68f930bfc2938657069a067c26f8aae8eab23342bd46f9887a10d437c44bf817e0d1a212c4250d4d049e21e842f1416049c3e489550eaa068c1244127887a11cc25f812712ab02bc206866c824f10f409349018a3e253a383c7010dc62404383470d83461c323bdc91f0ef5254605f8306929f068c41b494d93f227ec1334901834624024a5c579060e252635380af008d251e075894584f209a24a1c56304c924fe17282a4927b275c2ba493b89ce276249cc5550cae15e40cf88cc926f0a0c35149358b6e03ac32745078a5e141c2dcca450b7122ce3b2875911661da2460c8c103b91bd63b184350ec91bce379843508721bd2379c7e9087a1bca152c51b0e3a216a116c22d054924ce2838a4511b1210e28f846e8d0f216c42186868def10fc37b4905920a15d2498c1790275230624d88c0925f10dc21d88068def10dc21d86f690d31654434492d8d9a236629785b28c3b189430e468982ca2362321c6890e29131e1a583e30606190a1edc503098e13041dc83da925709c42228355020e228c1c685610aca1664133834906ce04dc0bb86c09253158c2cc46658cca163a3c9c43b0f25249e24682450c5a189c25d841d07a21c52491c1a3124320d42bc43d98af21a9c34086290e2a0f64125417780a205dc09b42a582c20a9248fc1a30489228e22382711145219e16f88669117222c23b491d84da1a5a283c4930a5e141a45cc3ff11711a26445868892370ffc41f48d98506236248ac3c9021a0e32487c4e10aed0bb6176858e921b146c237490b877a2772484c25501bd241e16f80ad003518362ca860c920b1a9c33889be920715bc26e4901919a15e247fc35f07160dea47ec071053123ee00b835e8c37113c180861a91f309cc34b464987de192247bc015002e078c039835e91bf01bc03888de91eb0ffc308857a91e702bc12348f184f2093a477c2f90a6523ae1d8807491d315a42dd85b091cb2ccc2bc45f18a3617c2471c2830b71184622986a70d5a197c2818610915f22bc12d48e1833606441f148df83c600641af45f587fe17d446546a98d521b223eec4010fb913ae17c84ea91bb26fc508858e91b7024c1da48d98baa091a15cc4e9057123564ef88ca91a71c1405988008fc314bc3f048d18a5e2062467c52f0ffd233626d86a691970eec20f43db87b60fb418c84669193022c101465587721952462c013036115262a485b09187029407346978ad21a5a460c191069122fe26e84d509da0c3a32ac0b30ca922f601d837a9177123431248b9816620fa45bc30303560d22354c6a90aed22d6181837a89af086411e412782ca049a19cc33d0672135a459c52f137922be58d85b88f27146c246865888cb0fbc45784650f260f5c4c048af93660f5c4c2403d810200f2431c44d10c50006104800090d71654435486189c2218244ac39f1129223e292888e82d70c9c0b54853888a214a34cc17b0d31108e21a84228cd709c4335487b803e21ea453c447114d224e221889288bb055c22e453388a614ca38ac51b0e29211e1298846915b0a0c2db469d82ba170a2c7c43b0d3903f603c80fc800b00142c748ab8b26165408a80170b22044c038835f02aa0072001c157000522a611089da914f041c1bf48a3820e0e342b289f885ab0e6416a48a184c20b1244fc1a303e122760c088589127041c4494149802a003c0d8402180420522052c0a501d114f61cb82250a1a14f244cc0370189225e22483a4912b0c8c19545c7803e171a001c0ad0005224e1e0838c9123055c34846d7832e280a2e3c0790b8d11761ca842708b91b46291849f06b60b3a29dc6d103461b5a0acc159053114e629c80730a75223e0e981fa90c3122c43085768f2f114c09d4617889e0c1a199c43707760f6a197c5b3139a15e20e1c1ad069105a60e186170f2d01ee03d816886570ccc195832f13710cce4d78333136122361a688818ac20c1a0b5c321110100f60b5803c857312541a642b385720aca445c513049520f641e84b291131b0c2bb4887943e091a442c02b03d2012a07dc0fb00b9220e02386a691030c744b244af891a146c257487f892a0f8a43ec48b0959136e314824a89af136c2aa84d68bbb0d7416745338a5601641bd447984fa16da212c6810346147c25940b58a6602d2176c65f0cf210ec234403f84e21092012c025007e0bb423c85dc90eb0ee450d4873886a1762438c5290b6121b61dc83da861b0b3418646c58b960912350c2830b6e0a842ffc5170d9d179e13b86a0884b111c0838134808f18a412340078ac215940ce4003884a045a000c25903d2000c07b8001000e1b12001c5ff0bfa185c2f38b290006011a435c05b10d309c44f146c5840a1b12433c2e10acd219616b8039003506160c283b30905218e13b813715b617aa430c6a70d0212b242fc59504da16c242ec5bf13ed216e24684ac90b3113424146c1829e1b0242bc591145608ac29d469b88761a6a429c35d06f113ae24a84ea8b4f) (ReplayFast.packedGroup 6 0x53e010814f067f146c466414f84e2041c1f2856502b2041c13883e50aca27e436b81bf082a155c1e385610576111c2b4859500e205bc25f800b026e0dfc45f836706c60d1402d814f0be20cfc34784df0a8e20c40d187930e110f9e05e805502710eae223810704e205640b784bf07550f960838271066a191c1aa84bf08bd0eae1bf838f86d204da18ac43b11250c0e21d84350fd5034e4ef8b26819f033c069813485770bdc32742ad875623aa0f8c1a30ef1063e4a7875c829f0af418a4029882a094c1f3402180421f4c014814f020e0c0a0a7c029031e053c014873703e20c0c07585b505760e3c17a8103055a149c263819f106d0e3e21a846f08e61b1c26884350fbe236446788e30f790aee1e585270fba0d32156c1f1035b10ec3f7414f8052053c39b418f804215bc24a82710a4e0f2c18183e3069a03fc17a8825071e063c2e184d4829f07c418180eb029e0b7c38386730fbe2bd43fa414f85be11cc26888010fbe2042014c02109de09c4293814f020e00a415d84bf035a17341a482f50fda05620d6c45300aa1bc41f2813682b327e433f8266829f0084293874109d21cdc0f882710796053c075847b0ac608fc0d6834905ea1fb20a7c3cb0042107c2c285830a4e09c415d85cd06920bd415687ed04e227e4111829902b2053c073447b88f616d62cb87070ce614743ef878909a224b223dc8b5087611cc268847b08761f7c3bc447b88761ad423d847309a216d43ef880e916b224c3b686b508f616d43ff4893886a1fba3fac8ad0f9d1f4e2de841e8a8b124c499858b068a0edc1be43038a4e09c42a283030fa51ac623786c70b6518c614c8a0c824f03ac09345fd89120f8a2dac5b50a5e124c358409d813a003207bc6310665003607b85fd00191f7e1dd84208fbb126c24c88248fa709c415d8527069a0f8c17a89ff10491c1e400851d0ed91bc6229852700aa22d21e5c4530a4e004c02a83030f910e3e59c81ad047e099215dc56309362532156c27104ce08fc412402184e200840838029097e114c293845f06aa0e641ce81c3066a0bd417c83030aae15842b283c9003627e436b88e109ba13da0e1c38f06aa0dca014c5271256229a010c1f103860be420b841f0042224c15d82ad00510aee18182f50a4e09c437887d6805305e418182f50a4e09c437887ed0fea27e2010c45903e2070c17c83f7082e0c0c17a841f08a6149c13881190ad6165425c85c1053a266c01089a7055a0acc3ee89a10796267401485590e0e25f2010c5c108b2114c08c8595130e1f7c15d82ad056600844d443f78fa60fc41fc83f68feb1acc07346f191c220921e5c825002a0f2c37847dd8dae1f5e3f6826483ab06740ea80748fa71f4c3ee87d68fa71fd41fd87d29127170420f47df88b2269a3ebc3f30fbd070e0f888930a4e070c211857108a6149c3e488c100aa1bc441243f787ee1f5a460c2710ac215941e5834902061662449c5271126070e00c80130932070a449c41f0b8207c420b84530a4e09c43e4805500a223041b988930769230629384530f92015420f827106be224e41287ed00e601c400a88c1019a09944fc82ad025a03920f8c2ff03e2224a451c14f0269224e20f85c1083e149c2288271017e05e41838797026a15842b286570d66037c59d82ad04c920ee3f68266904b09c43f6801b020625323f6c23f0482006a010c96f132600844d047c991fe0de2383c12d04cd1bc62b58595047e126c2b341f188a207c2339c8110a3a1de2327c451017e102c1a34589817e24c2184c3b706110f860758266874f155c1f083a68a8b0d34494834a89d70edc1a044bf80de057450644238a4e13aa20fc56b0a4e21a21f4c4350d6a19bc21884bd0846107c07585450a1617640df8944861323cc183424990661b1a0f8c40d097d04ce2178431141604cc12481f1008a20ea093c1610269016e229834500b6049c466881b100210ec184438d882a0fa2184c2710612041c35a838d1396159432785b6884b15bc229810711460d641aa838d0dae002c2b088be824f206c212812700b6111429388010b121654414891d0e0a234c3e7816505db0fc4176458990020ffc469883e884b049c02d83451036200446988dd1021049e09385271255049e02d8127103609c42b585950a4e114c2d88801084a16f44144425868a20443e788cb06cb134436688ac86130b7c40088d51021049e02d812710350b7e21d84350fd9049e1a288010bea204202dc05b1126110c1e0838d01d60b7c212881b06122334221856d06ca1c1441481270b7a217a212c2ff0613016c1e0844306820b7c206882885bf016c449844307820c2440d82df05ca233417b85a3084a10f41fc8600884b1b8c38084250de10b7e466830706820b7c1f780af0ae61c1a184c05b088624541ac844307820bfc18380c10036126c3e442df887a24e202dc2df00b6206c40888cd068a10d4184405b85fe016a184c3bd12a9016e40d8811089e149c1a2805b06820fbc41482b9081220943f18309077a26fc1f685890ce5016e22785270ada15841e18349069a0d7c036838b06f600cc02d89c510d609c44ff812d068e160c41445a39042139c3f14425880610942ba42df90360b7c2d1495588e6134420f45a3902210d41fc85a292730d041f785f8919b208428f878a8eab0fe42fc45a39042))))) (q (q (q (ReplayFast.packedGroup 6 0x34c3bf851f0fe2253c283892e81a705dc31680d3091a146c006805b0aca0ba4239877085d3114420c417780b609c408380d30aca151a069c0d308f600343f940d388f600343218622801b016c2b2800d08a2034c1f7860481a700342da805b02ee034c174843505c10ba60bb80210bed034e228856504e2041c1be80d305bf02bc41f41778b6a01143c6850102ee204c21a894e82ef0034228805b0aca162a006c5b500b6159423d800d07fe0d943b5894f08660b7c058c10702ed003623d85b50232095c32c864312021ddc3b583bb0c3a15e424784910d4e1a9432f867113960ccc1ee87df0b6e0ba4058800c8cb310ec324c9230ed500360a3800c8b73030c178801a8b6b18b402d856507ca16e42da83f9091a0ef430e45b98c5a123432483f90b721c22324c3f91245190e283805a8a8f111c2a3462d88f6114402d8241047e159430d801b05e625422c5c271020e151e1be80bf01a7114418383670271016e069805b103511ce1de861d07f60aec3ad405b891a151c2a280d300b50f861de84730bb2134413c83e10841151e069858b0e69092e28d81a3085e282c2a3824a8b17162c23d80d30fe5162e2c5847b01a6188e395851b0bf210dc311458b87ca0edc2c5847a8c471fa43b881a307a513ae17284ea835b0bcc18340d381a60fe40d680d3004210d42fbc33f0bf117362bc86a70d4a19c44e589350841080e0448202835b034c0d685450b6b0fe4170870b091a114425842e192461dda0d6c0d30b6a0fe40d682df05c21dda2dcc3b90c3906b61fc81ad0a3617e22dac0d304e2041c13383f90b3309e4351458b891a1872258c1a30a3e1b141db841983460914316851309761abc25886490af104ce0d186c481a7162c02280d301d604ca069c43508321404485850101a504ce022858b086a11ec228850104e227e40df8133091a242a099c50102661e322c5c47b008a20542a2c3c107c90b1e28d82c68a7b0fe42fb447b808a008423d88228a23249c41b447b808a207c022878f08f610ec0228501129d141e2b283e48a03147c28d878c88f7011440244258042205a1f4c04510450f9e0c68169840a05a2045c08b041628da1ecc43715a1034e24680d310250f4e1ec83d307aa190a125c71507ae092a0bbc17706f90d9628f851b0ed50b1e2ba89d71061016e1638780808b016c010881700b6011440d4315877a1c3c2db404580b601143c0848d058f202414ac1a3077a1b120eac0550f2d061e2b2847a82ef111c083827106b20f9c3f64045820e146c02d8271008a0f942b08565140e099c4fc827905220a3c0df86d700ea0d54453839d0732240c4688294808b041c13883e50aca099c4fc82230c62041c13883e50aca27e436b81bf04ce09e422383c70ac2155c02d851b00e205bc25f8177026e0dfc02283450be21a4c288889f0a0e1df202dc05b0b7a15a40108271062a07540c3880b086a16e41b241878042016c18a81d50a7a15a42de85b904e20c0c163827107d211bc36385b30a02061a163c5bd0ee6147421241d5862a016c0108271020e111c1f285610aca0f0419f82670b3227e44a68a0704f20a4436b81d506aa229c1ce839912060b1c21d85b70ff21fdc2a286c8862b016c29e805b0b160c542da45c3923e1de22dac5bd0ad216d42dcc51910d116d62de827108490d9623786c70b6e09e435a866f0b7a2c9c1b280eb141a086412982c08b17016c138810707ca0edc2b085650782099c2cc89f9129a09e414886d70b6a10ec2dc8a0703aa16dc1aa86c90b16229c245839d0732240c3fe45b9820e09c44fc86d7037e099c1488279129a16642b485bd088e217c28c8a0703aa0d54453839d07320a5448188ce8b6b0f942b2805b04e2041c13382790ad216f4223885f0a32176229ec4510a7910962ec8279084916160758134858f008402d85bd04e2041c22383e5076e155c2b283c104ce09e41298179058e04d41f780af0b6e1b1c32f83dd0ff514f6423855708f51096129882a852b16e414a4187886a1ad43378187164d0d9659389470b6d016e010805b067f233428e851b0f09016e19f80eb00b6008421287cb101a0d945934425867e03ac02d853d084a12f43bc453d8f86109621a80d2867f008419f85b50042016c19f87cb029e0a0c2ec433f80420cfc02d827108a6109413c826704d215940df847b050614f2099c1a3026514f63ab81a3062a04ca212c05b08a6109425e805b0a7a159423d88730b0a1d8a29ec27102b205bc09a80bf0bb2142621d86f4897b068c124c249115911ee05f840d0749109643987c2852b12342844177801622fa0a7c4351019016e083827107ca159423d8271020e0f942b283c1088e05dc133827913f206fc1db814f00420dfc1a2842506aa14f43608135026e02bc022805b0c460a542e683f10b850a56223810706fe02bc3118295068a12f43c985f10d26144444f88b2897b02bc223810706fe0fbc25e46238d361c1a2e6c5c308761e722e1c5070fed12f61a285f1097a1a3c21d8622897b0d1440085f1097a1b2c2db447b897e05620a7c021029e11ec2dac8cd0a3a1e122c2c43b0bb111ee0a782bb004211ec2c1c43b0ff511ee1f2814f04e2041c2b28159020e09c41f2856513f21b5c0df8557078e1584223802100e212fc005837f117e0d1402d865909261ce220ac5650755) (ReplayFast.packedGroup 6 0x4ec00a80a710f200e400e81af85ae006a07dc591035e03ea00ac019002a164c08b8a4900e2071e0e3801c86cb11444a84041892e01021a9c5d504890c0e12a80e485d309142d7866284970a0c12542e18eb60ffc3ac42b9892e0e1459c83e2853f1d843c183fd0edd010602083a884970a1c3cd423f827604e40b7811682bf05bc0af423d80b221020f6c17b053d066e1438790831f111c080837c82ff1134474413388a61212020c525092e0e14020834d07c600ec0d482d704ee0d9c2298851043e08f4048801b0bce029c09b40418a4a01040998525097205fc15c85910ad6149413b85c113c505fe24b8525070a0e5c2a0821f10a104ce24b8525070a02c40994173816e04d2099c05910a20d7410f823d00d205fc431404184ee07fc0fd804f008102c605884970a4a074c1c283a904ee016422988b710a20d6c0ff821f035208f4048801b020604da097c6a90b6502c60e984970a4a0e1405888b706b61fb2096c28f03d902c613b8265083e0ac44284045808a0fbc058800d089a16fc0c084810266121c1d683b304e21184083823f026e154402a836f10d5034e2c6847506a627ba058c04507de003406980b1025e05cc09683fb0eb904b60cd83ef089a04b20b9c04507de034c058800d025e05cc2d181dc82e70034226848d096104b605f893f068d02c6022833f025a02c43c5848d0eda0f643bc40b187de00340bd80b0825b034c022833f07de00340bd80b1025a200419f83e5102104b61f7800d02f602c4096818f080205cc3ec418f891a068c49d818e8163003422682710b2a041c09b80b106de0d8c09488a70a9e116a096c00d0ae60fbc1d780b1001a11340bd805b0b4a0ebc23f813304e2118403983950c621634359812d1211063e25e87b482e710dc125415987f61ed2069c0d30f1e12f43e840b1801a1134138810702e602c40ac4173801a09c425f8173053d04be341812e81a700342dd8271089a1654474869902f604cc1b28415031d021641e8244808b00340228085080e1654006844d0ada09c42df85b10302121c240836b06de04cc1a081370782034a097c44d05ee0ebc31c834707860b842d2837b06e604bc4f7829e85c31134243847d025e27bc1ba41dd83462aba0cdc4e70ebd061e0df83028253041c1be40d3889a169417480d2810b01141708085001a113412a8129030e1acc05f80e2830f09c4315412982f60032042c045001a11340c3800d008a16ec138844d0b2a23a4170856d010a034c08380ff08c201cc1d6839d07320a64243826502521b5c0ee8897068e066c17b83a7120613d2181c3450a150216006844d04e216540ac84bf02e60212173c4f909a5034e22680d302521202170c045080e003214ac39700e9053e273872881a70d1c1b5847c808b0114069814f067e0a5417085f9086e19220a7c14f008a0b9c28d892306d10b9e14a80d2829f053c02240d381a60cfc022814f06d20b9c181881086d31de4181c4370bf10b9e0d183d30bf1053e491876c81a7011413881070b32099a042c14f026d011602280d30109053e22685b106de2162042c5010aa21594006844d04e216540a781810b7e16c4402818f06061e3440981a3077210dc04282e700b61f92181c00d03021134138848d102a0ef421b841d08561974268817787ba02bc0bb8134831f09c4083838f06f902c62b280b0829f14040c78295029e1234414414f87b2053a14ac565001a1134058418f8ede12f43e0414f8772053a069c18f001a09c4226859511d21464181880106d2204421b83bb01a5063e0068271089a16544748519052a063c1ef83e087cb10dc4a743e18ef2068c28843df877610dc1d5c48d13b90a561b4876d0fde123414a4369801a063e138844d0b2a23a42b2810706fa0da43d7417781d61082069c67505ce063a022c04501a504ce13880ff097d034e414850104e220140698815086e0f82069c805001a1134138810704ce27e40df822302ee115c0b98647114e04d409b83b7068a0d8c05785f10d1e19841ef82e708fe1f9a022c00d008a060411f80d2808b011409984370e5d0c0e226817b060504ce0068271089a165447483ab10220034138844d0b2a23a41d5848d0fde0ee4099877881a7034c07f83658b76113434c841305d311841d6848681a700340c085bb04e211342ca88e9026e0dbc2098486808b0cfc022827107c10116006844d067e01140c0823f05d215bc18188110fde203c3ec83b901a50c0e2dd840f10890ba600685bb082619da11fc271020e099c147829102ed011619f800d0b2a09c422688e9075601120bbc271001a041c504807506aa1154453414f8b961dea069c2e709c61a1a042c431097619d438a880280b70ebc042404588ee144c2e1402187660eb403a400d801a1094010800d0e76053c21980d30aca0114006802107ca0c0c1fc861b00b61fb20a7c021067e08fa069c177001a00840698545029d05de01080d30a8a011400683f904e205dc1de85cc81a70034010858301a505de3b9851d0bf1034e0bb8021001a01141fc823f0a3a034c3b3423f8eaa01120bbc02104e2041c1338279067e1762069c773077217d427f861c80b70bcc4a5404580420fa4006c04500b6159411f8241001a034c40e877f0346091428986af02ee1144490857707de139c1d283410b721f6a0bbc00d00b6)) (q (ReplayFast.packedGroup 6 0x5de21d81768ca716fc0c1805a83cf09ec0f389c08a8b0fe4329432384ee0164295820082ff09dc294817e863f0c8c4b6831f137108961678385044a1512191c895064625aa39ac52705fe113c446434b833e0d2a08ec451068d000608e80008e671d0c38ac14f0e791c3e293887e8e170c6416646fd84de09921e4c9c5060d0b36166838915350f1e1e483c700351b5e2f280730dad1be62f68692818b226406283488def19241cb847a838b063410681c4876b149425081d1075101a6034807107691bce41a85748bb715b42ed46eb84da0992374c40107fe1d6a098c0b702610e0e1c188c8861b0e2418646d7812a0ed2369c37710aa0dca365c0590a561f22364c5a30ac210aa1a9c19f06a51b1620586608d870ae42f246c185f20282354c25501c51a6e28d8b048bdb14dc2f644ff89fe09722fac079158501f62fa843f08761baa025c07d009513463d080b30dcd11e63e5851b0f9d08162688478831308140c446779396183e14385b68bc302e4060801a87b71a2c34d435987e60f6a191c3210645043e1ac810e81f7165407d43698b2a0da2022c4a3008900060a380008b6316f433b45ad8b7e16b20d6c44f035907a652c81e88813113c204400b872e002a0c2c44b03091426221860e89b314842f0439b82a628ea064c5910aa6156c29c84d90736164c1c980c900390e9e13883a681170e0c04543698b420da2001c44d0005016e225805a8387118c2844195888a070a0c2c5bf030905d601b8194809f0984034806b06d605d4053804e854f0a9c15885b08d47109c4f7469b801a19ee29588688ca719ec2bc43db88760f6a1a0c1650b05020e2df844d04ea020c32942f185e20d0225fc407097d0eee2268a0e82ef0eec0bb4585815e16122d6c44d0b5919de2b786768c1b14ac30645f38ad621c2276c27b04ba046c2f9438d89da0e32219c86105ca243c35384330d4914be413852f10511a66222852706b20bd41bc4693870a0b3c11285408d23113c1a0468f83b20672345c52310d1028629080a08d0f068c41946838c8a1584288442d891610b2285c3c106ba169418344cd899a142a1a5c2f9069519fe2708aae857b0af4187403d828200f22eec5bf10bd0446053811089c7138c39e41e18a4617720edc01903b6078411286d08cfb0ffc30046758a4a074c13781fe8ce70c0430b46538b7e09d43294663878219b418383ef05ca17c2330c2f70b15197629483488cb70a1c44441c18382096a32cc0b70bcd0e3e1c7845e8caf057422f46498a4a074c1c24647883e0bcc00d84a103b219161ae85e285b709c42ca856d05b508f6295823c8c8708ac322464184ea0b1231bc5390a820e5c1c2463184e201541d3462d8a4617b22e2caf30a0a06342e2462b832e2be40ff40a1892e0d22049c0930722028211dc0950bca0acc295823a899f025410f8acc81eb03d41da41998332078a0ddc4cf037514c6224830681430cf4050420982860824298404f84ee013c09d4623874a12fc348462185060a1c3a2460b850e1e52135c26f04d5181622983728c0701e441640c5807203122b4c56904aa2492135c26b02aa09922ffc43b087a1b4a191c3230632259a2d7c0b30b5d160e2c188ac865714ac4f3432789be0c9c195426984da09a2263c527098d1026204868a8487006400b82428bf7149c1a645f7889e0bfc440842a821f005c1e38335021e0d3a2fac7b9087a1ba22f8c93d086117ae13781f5043a27e40aa80748bd305e405f85e68bab09bc2e681cf0fad173600d810d1075172e13788a103f90d562958235081e00841aa858c8b87126c0d4842a8b731be437e8439100d03f659580fc8b6b1c3439945ad830212022d5c5ab0b5a196a2d7c43f1425169619a8891069d168e22782ff06810e561ae88a6871f0e741ca85ec83f7055c1c740fb8b4216740fd80fa85af071c16b801c81ef0ffc07b425b850e096a118c62104610d2e293834a8b3308940f1458b889e0d1a2c1c5ff1099153e21f846e8a8f09d409b45458332076a0adc15504c217a2052c0e702b60292110c8ab00c9043e0ab810e832f065c11081b888370efc20d451186ba0cd2285c2290379141e3d285b68a031644291869689ff1904210449187ea12442bc44f58c6e16da0ebc1d703960032005c50d0015134650b824684cf041c1388266897f114430244bb8c7a09721f6c3b907d90c7e18f89b4886718a420e846f08660c22258c9590992256a248c6a70cbe21b2247c26f0bf511fe2948881069111f623d81d3128511ee2928602826701640994129888e04a223ac5bf113911ce37b86f288b714ac45b44318a36216a215c5270cad1096137888e883f148c42943d98a520f6220cc4430cf900562ca8014882b164c2c8894114560e4c00e440f846e08d403a43fd8166091a1f4c407112d0f96305857687c71b0c2ba400180fa000206fc6b301bd0f8613a81810bd50a5e0ae829687bf0f041e2811687b3126c0d483e287a723840f143b3820a02dc09c43a78036040c41d4003817e05ec20384810262000c1d2415987ea05620f4c0f903d207e20f3c1e7054105d60ba81da8733045c09b438f82ba099a10bc27d04b903ee07c801d01f6085a1bac43b08d50dbe2d88b23026d0ae610c821f075100ee24b83e3057200ec1a641e9948e1c4c0f4805c86d7055408b4369826e) (q (ReplayFast.packedGroup 6 0x9f42dc81250782027c1f2405b84fa016c140c02f0f9d0706057819f0c8d061e24682a5030e12ba0acc01f00f5032e1fd87d4808f0ef420e402f805e09f4023409f84f219cc2ea407d8502032c128405b8aee1a9c31486af0a2e08b2023c5a50aed00be02d827d038200bc03e827d080e15dc02386a6811b170c32a85a2808f18a4122819f0d9100be046805b04fa15dc3538629008e00bc0ac8610808f1bb41fe87ba805f0c5c2bb86a7008e0a942bb86a70d0212bc017848d0a361a940d08b050c4a0d2c04f83bf05d50236046807c868f123425684eb0839023613e8449080e221c057834705ca0a943e5407d811a016c13e807d03821edc181c5750d4e18a412386d504890b1e0cf85f680fb016c046827d0f6e15d4353807d089e0f843e5408d80b609f404681c18aee1a9c31486ef07fa1efa046c05b038215cc20582fd0832149c36285a3089e0f0c32a82550f92170c43b808d1185070613e85770d4e01f413e85770d4e18a447986c480fb01f448687c50f7622e4376405b84fa0b1c1bf80e102f6016c0ac85750d4e18f41e383030382183401f8b05086e1f0a1e3c9490ae90dfe38d80e181c216a4138800280b715cc3aa805a86eb0fec394430382f6179a02dc44d02f6104435486b3026a16a402d40e1889a05ec05f8407026a1acc07042c78bf61a1413e8573058e105c1ba83030ea21474327430388a615cc13b805905be04e4359830286eb09f42fd87bf070614641dc860d04ee106a163c2c704fa17ec34285750d4a0dd43dc83b908461f1c249841c86eb0b1c13e85fb0d0a15d435685030d4e108c16f87bf07060dd41bf83c686eb23bc2f3839f02c20dd2163c5fb058e09f434285750d4e1ee43e283b911750b1e2fd8685058d106e02c841a858f09f416387bb08f20e0a163c5750d4e1a34314851b058e0e0c2ff45fb8bf60aec3db45fb8bf602fc2fb86f5833e24822fdc27d0f9611441f041b5938a15942fd81cf036a23c437e46e9848a1c440f387168dab067c05785f68cfb12e4299464f8e3e0e0c38d46478bce024619180910d15188e0ff8b21040102ee06180bb0c31187629981af047918462ba851b0d4a17e41a5871a8c1b14743ab41c18eae07043cc45ff8f76247c3a742c78a360b1c24685f1030f067c17281868bf727140e780068b8b15cc31d450b88a61832263c3f90ec1126609d84c6877716fc1dd411382aa044a235c26f0c8d043e222810e86d3167c1b4413b893204ea0d6c3c3035910ee09f88b1028206cc44d441b887623d2051c0a308350eae28d83aa870710ec33e420b84160e0a202c4450a150826043820885c30f7c311403b8a4200ea020c52500810a7e170829e830f1a2c0c3813287c315ec35386290d02123430e843085c30b8437484030ec90f4613e8b048697123415283d108390d0e36e84390e910c9e0c0844d07c2029c2a3427d869609f420283270e6e11ac28c8597067e0d0c15d827700b21fec4e3857907721842235c2bb0e6e271c235872e880b0c9c13e82bb080a1c9c39783f5126d169619486a4880b194c193434b84fa0c9c327832709be1dec1a589208687146c3a0427d89be171413e83270b4a101417b83428b8b1cbc36d80b30ef620fa272c4e50bf1169619383af04fb09f41fc873684fb1d9c193883f081602bc330419b8f4209f40cd44e589522482178c9c508160e9420582f10bc10dfe249874486fb08542e2410b82160df41bf856503f50df6085837c892b1c842708722866b0cd42ff872a864f0c9c272446b887617e21e3c7cd0a3a1d4a1d1c7ff103222e43814327864e1ca21d0c5a50cd90ca64e588ac864f0f1c26f8327092a1e32193c4e70e7909fe20185790d5e145c35685031432059421e827f0502239423583a3074228da0b5c32702d6258c1948968878f1cbc1fa871509be24840cf870e866b10fc21d86d482130f1c084833481b3036406d82c28387070c37a84370ee104ee17a85fa806f014c1bb4033806600dc09d478d85fe17ea3c2c44d0b7e28123c1c52910b91dee1fa872e8ecf1d9c39747738e6e10ec397476f93861c4a3b3c73711721b6a272c72909ca1cfa32dc65b0039193e17e864e88bf0bf4205845e8d0b0fe41fa87b888bf137c34285a2832b065422f458984ea16222d2c3c10886169232dc04903d1195622783c3138a17841808346822b029c08a4543887e195223ec26f08f912ee14385b701e212ec3634167850e16dc36385830d42092431e81670a862702243c44b090d190602c8453026d18ee3f387330c7514d614380f10a6a12a450a463b8cb61e7a29ac0f1087214d229bc5bf0302190229ac6b50c7629ca041c181010616b21cdc44d02f604d41cd80e2807b14d429b80748047008c01e4433891610ca116c245048e067c057822c8c3b0b94184861c8ec310d4500422d8bce08b4191475b84ee016411f468b84ee1d6a08ec1551145000e2288003017e101c0bd811d06da121a306c60d0d1601123afc52b11f1140613a84530a011d6e295805903fd191e0e989430c9117463238301083d09862e882610a211746291835d0c8a0b4424e85d082b719341ca856102b50e761ce845e82b711141ae864502b60dfa3acc49703c104c6081813089af0bcc348411384c2044a048c09109ad184e04a86128eab02bc44347458772189239cc0b30cc9) (ReplayFast.packedGroup 6 0x1b6c01882a505ca081c2bb851b0d4e18f431486a5160a153c21e8121029a09cc2df89d50d2a14c41f782de82431e845398121048d00c60188740840f128c018833f0aee1a9c0ee82fb040e11ba17dc4a300620cfc0ee82fb089615dc35386290d021a942158407068d0bee0ee80310e2107a602b82fb083d044e1ae864908d61584089419583a6123c37b86b9025904be1ae852307820bdc284851102ae0652018c1e9006204bc12fc25f086a10e437f425f901210f437d42078f0210f4372412f806215dc3538b05155e129431283bd0e61043625d8718806b2c142bb86a710861de455784a5077a1892018c5230aee1a944e586a70c7a0d7401880350782144407585b7025e09e4296847d05a206fc12f8718806b00c40f4835d0aee1a9c31480350ac2192424684d1048d00d62bb86a513961a9c31e851101d629cc2db812f04f214b423e87a90dce22e43d04031806212742494031888a0d740f485230aee1a944e586a70d0201b42b08489093e128428885b704f20d0c01a8597095a0b9420282070c2e09b401885cc806b15dc3528677088a1a9c31484a3160a099420e826d021a17342e8803506110d0e19a85770d4e18a4421842a83d30d0c0f486db077e0fa63298728877f0ffc39743438aee1a9c1f4846f0c5211ec24e83bf096610fc246824703ba02bc1a144b3891a1b9a1dfc5bf0a46164413685db077e124e0f084918a5a04ba246c5770d4e18f441c825b0a5a06fc35e447b8aee1a9c1f4846f0c7a18a4246847b087e091c0ee80af024229cc1a1c74710960d0a246c5bf0896148c2c8826d0bba176c2a6806d077d11ee251847a87d3147c2bb86a70c521a941f4842a88f714ec55744478d9e238a1f4c247048a02bc252841d076e0fa2023c48b008d0efe0ee83be84ff1284347410985fe09fa007c00f02110b0e24f82c288870f0c26b42258b220892130c4530eb5056e2218662822709840ad404f809e044a047c08f0bd50ffe200844684d719fc3c341e98ada07a2040c52503a611ec135803d010107a62c8852503d10f5e1eb85b507fe11fe0ee870887af12cc34f85770d4e077426d83d70ed10a7e2b981dd053d027e13b809e88f311442c440bb88a2197405d847e88931db41c1878086671db41998778888f02cc441857488571db41fe86e487231cbc1fe86da829b19dc3d440fd81fa17d2074c0e901ca0534066406d86ba0784349806d07221b4a214c17b0b81106e2f2842904791066156837a85030a043a0435786ae01d2205c7310a7a1cda1fac9710b8e25fa19bc4f9066e13721f2c731137e1cda1f0c4df09b209f21e8c4530d950f1e010858c849b267c4c5824d1359076e0a281db0035032e1fa80ca86070c0c28f80f10ef10efe1df843f08721d8a18cc3f9063109963d6851f0e99085e10b826513810efe36f84370dc10ea63ab851f0f950e66141860a84cb06fc0758682822327e4132811086ff0bd400d431f893a1af445484d484cb09940aa89f88633147c3c043038a3e1b92180c2ef0a460d6c1d7860485d701cc47e42d7919e2002164c49f03b7076c161406d80d601b42a042c78b221722161c35b0bc50b062918080841f167c2ce82d706f506ce27c82c0828304fc0a080650366083a160c73303d50a86229836d00d20e62140c51b0e79081e291820684ff271434842318fc21f8a103c44f06f107a6224885c810318dc1d4407980f202044b941b584562b1a0b5c16b063d06b60f482c083130a1411983190471058e0ae854b0cad02e616482c3008608742c3409f8b26111c2f9408d820a006a02dc3af11dd00fe2fb842b0172030430c402f80b6027c046802f04fa15dc44386a7015e18a4122819f0bee0a0401f8189100100fe13e84a302c6221c05785770d4e18a4122819f0bee05ec3d9803f100210dc408405b811a00bc13e805b155e221c0cf80af0bee234a0c4c3fd0e09016e017805b013e023413e87250aee1a9c35786290c7a145c374827d110e02bc557819f0bee149c226817b04e204d40ea81030c322c141a4870705ca124204fc09f005e016c13e85770d4e18a435785170c7a1ba439241638aee1a9c31482450d5e145c31e81e702c5027e017805b04fa15dc3538629001a027c0c4802f0db106261fe872c813f09f444380af011a15dc3538629058e0912046c28104fa15dc353862900b600bc5578887015e027c04681890e020ff43fc884b101610e419f8b04831309f444380af0aee1a9c31481dd0dc60ff43b5884b07d21ddc1db84390c4a1294582408d811a011439d409f805e016c140808d04fa221c057800d104209f40ee877f0dc622e43b586c504fe1d72046c27d0aee1a9c314863d0d5e145c374405b80b600bc13e809f011a234c44341638aee1abc28b86a70c7a2abc443802d04f627040c482a0811b09f404683ef0605027e017805b04fa1c9444388d304fa15dc35286330d4e18f444380af155e067c2b986c50db2027c203884b07d2162c1db83010c4a06d431d816307a212943d583fb09d9058e21c8121042e1e8a04fc27d0aee1a9c31e888703ca15cc04f863b07f613b413f87a6813f09f4443809f07a2208413e8aaf089e221c05785770d4e07940d084a50c4a0edc1d283ef050609f42bb86a50c661abc28b8aaf110e00b415182a1049e20bc0b18207014608c204fc0af035a)))) (q (q (ReplayFast.packedGroup 6 0x8c2ab855d0ac215940388123057a0b9a003c5770d4e1a0400f800f08a609d402b819f006e075401c82e500460f24037830703be06f4003403d8ae60aec2e284f1062601a40b5403989460cfc43e843103ba1e1a01bc01f017e003a011c453004604d201ac01f001e114c13a80bf08f202f409a811d00a200e401a80450206051401e4035801e09d4229801f017e047409a847904f20a6c01b83df05c20c1c1f782e506ce15d42f686a70c5218f42f88687006a1d2a01cc00f04ea114c00f80bf026a177c05e8039008a040c1478145058100e6007827508a6007c05f81350bbe047423c84a30536058c01b83df05c208ac18383ef05ca0d9c2ba82d1069e1a9c352833f0be21a1c02385f9086a1dda01bc45304ea02fc23c813506e2008e1ef8616803f003c0bc80390a56003c02c84530a8e008c2ad854d003e177c15388508047003c01c805908a6151c2f3852b04ea15cc251801f02aa177c43c88510d721a2c11a862b05620aa402182a7006e00cc0d88193010201ec0358107124a1f2419b84f2803f003c01c80230ae6128c4e3801e80f7048c26780d10479007e2f3805903ca0a7408c801f09f20c5c04b828900f6028c29584530566033e4288323032217ba051c95d10f625da04bc33b067a14ca03dc84910f621ba00fc097131e26944bc814300f6007c4af409781b626544d5897f12e2050c0ac40398072008c251833f03ba1122035c5530a91015e25781dd04d500e6007817900ae003c035810d007101ae00782750046015c05c84a30022148c2c88453017a028c06a8319053e033c01e806b00a20ec43cb813108320ddc04b80d305de143443287ed0fae067415482a7099a2492067c4a30e3a0f5a051c27508a60a4407f80a3019e11640af40d5801e09d401180570172114c06a40d38da21af40ec801a807b00f406940a395da0a440334057801e05e4011800f08a609d405184a10aee1a9c05e81db016e04d408289c700ad02f605e81d48147028c01189c68147008c24980a2807309d4250849f0c620e9c08580390f2d042e250849f0ac6148c22986eb0c62143c1bc40d986ba04a206ac00f0af61a9c32f867103ba1db43c081770ef1034e29186bd059e075c1ab40b988a60d740f0839502160e72051c57b0d4e07740e180a308dd015e32f81dd03861bcc23784ab0665008e00781810b7e114c2b984a300460164295854700ae02e40ab80d510c6034c2e58235004103560c0845300b2151c0ab852b06aa109c428853704460f1a05cc1810bce16fc23a85ad075e13e40d9832b01b6249202bc45300b214ac2df89e50302151c19385e713d2048405c815700ae045c1aa8536817316fc13a864d0b5a0dac06c4023801e008c1f783bb075e1ca4200847e804715ec35386a5021e003c2df845304ea15cc25182c7004602e40868112817316fc29189e504ea114c1638475030a16b41d783ad09f204b4492853701b62bb415c85aa804716fc13a8453058e128c008818108c6046405c81110b5a194c06a84f9114a235c427802311cd044e2a8827503f614dc13385cf08c104462df852313ca09d422982c700ae14dc3298aed0b9e0ae427c85ab01b2254a087c68709460cfc3b6878b069611ba086c2791111028e251848d04c9015e0ae829b044608ac35e40378032231201ac2470b0a0972018c031074d003e0078035005e00dc0478057033e0922047c4bd0e2500de0078726806b00d4007802f0db600dc24e80a3011e1c6429a8730811f1274047871881471e6429a82870f860784322852d037e22ba01bc00f0db600d4270802f094612543d880370d56085c1ae83ef0c7e0e8450583fd0ffd023e10b81e10a2a14b42234035806a003c2bb86a503ba272c0178aaf033e015c456875680af09bc0e984250cea0b0c02b87ed0fae0bac0474035801e00bc01a81e50aee1a944e588ad0aee1a9c3528633155e06840d287990c7a13ec143848d04b6093c1288489038a18940518614806b003c01785770d4e1abc31e851703ba188444387570546043437281250069043644381dd0946085c13286dd024a2c12018c1d90fad003e01884e704fa044439486530b22003c2b6844f05ee04bc08681d30586043c24e81950aca156412087ed060e015c0ba8674821f097c2708819101e1c0c2a2853d07f2046c41f410d8062139c13e81110e52194c007812f04be116401b827d093a139c39482f7089e148c08683ef088619842f081d1076a0e1429683450b661b1c33883e4821b09f424e85230bf20cbc25384a90a5a26dc4cc86bd03ee07341bd8a27067100de270880f0f6214d4381400f8062139c13e81110e52194c08a849d001e00dc0e986f70d7204b413480eb081500de36d810d0e61003e24e8523088a044c0f4835d021e17b4316864503a2006c007803d055a00da08ac4e1074504460a6803109ce09f40ad8729025e097c22c8207022a09b427283ef088618e433085e10aca0764088411585ee09f426f84a309ca0fbc31c86610aae045418f852d0d62129c13283031319056e19a815b063210bc5058390840f1384480878882b715e42fc86a70a3e18a4215414d8062139c1f441218b2214ac225885d0aa215340ca40478efa011c3b840318aee1a9c01882070a5618a4090814d0ada113c2ee869b04be23cc0ad414d8aee1a9c31483908243) (ReplayFast.packedGroup 6 0x244027c05908a609dc25c80cf07660f4201ec17b0016016422982770ad6005c09d82f50d3204cc1c5804f006600f4214405192c221ec4bd404f8b2a08fc06b8060807b002c27788db0cfa0242011c00b019e0242005c1790015001e00386990119002e01185e704ee190405380cf00ae12e429981330716016422985290ad6002c12984ef11f216f402881ac8017016401185e704ee190405380cf0d3206ac0d4806500ae12e409989070a660e2c25a84530ad614a4005842300b6025c22e803d046a103c0a980e7001208ea01ec5e704ee19040538851012615c42b382630485002e2f4813305b209dc32085e7014e14cc1c5845309ee130c02888510016024c3c280f500d2117403b804f00ce03340cb803d07ee09344dd896f061a26da049c59511be288a028c237000203d2011c06508a615ac02c82770a521a2c191805102f2179c32080a7004618641a482f905ea0da400d87850ebe0acc0e78093022e0a8446f88408127040420b88c280cb015c24b845b04ee01942f38641014e024c34580a103a20dfa049c4b9004e033a032c59108a614a42b582b502fa05c41918851097207340998a7f0a65015e0bc8056805b277423b86b51426278416985130cde0914210818b005a0272022c56b00890066129838c802715ac1a4859d0acd00060308729002616442ca8017003203440618539019206d42cc81230a7e132c03f801d00ba288c14a8239035e019410f8233031203e418d8363051207e404980010425030e06887290026164c2ad85530b22005c00c80c300920afc1c981af055e13740c48233063a034a061c0d10436018c10a87290b22165400c80f9018600740b68293151a0aac1c3805d01f6084c558818d0a0a28940a081e514a5030e031821b0b26156c2a985910026005c00c8345072606bc15784dd031208cc06180d3863607ac16e828881a31ca400985930b22005c00c8b1f160e29b40dc805d01f208bc03f801d00de08a455a8345072606bc5118063055e0624119806507120d8c0a3888503f1008605881cb039e0f2c010861c8107094c2098082819f06ac0d4801a8197084416640c3898a1cfa05ec3f91209028e2b580a2817701cc07640b9843a1bf205ac4e30e7d028e29389d08137187c59281fc81031794428407b831a0834529406d802e016434c826080af04ec32c805587b2006c0d5849880a30bfc05d403b86ba00ea026c527092e01b2022c5910a421e12021c04309361e32021c13b0bc21cd201bc3590d9900d6229852706dd00ce229814a803f147c00f403183461c4a013c35b0265008e13a81790179007e0d1888a8023000c0178523001e114c2c885730946009c01183ef002209dc02c8037003e0ebc27c814f0ad211b42f381370066029c0a286c3019d007e01b823d06ba148c00f805904ee114c0bd81ed029206c409b83b50326055c08b869d091d004601183ef004e000c0078573002202fc25f83c504aa03a200fc45300aa22f2008c02700220ebc06580228023009c0078003005e008c0088301019500460078003005e009c01183ef03da05ec24385a9017a00d4229857309460954008801f073602bc39382050e31007e00f80310fda07ec00d8299044e09fa011c003005e003c0118277004e00dc251817b017a06c41da852d065d00e60e8868a806b148c1ae845508ae163402880750df215840a281050a21009e001800f004e139c39480350072010a01ac00f006a009a01cc2bb138d00de02c82770a46114c048868b0646179c09b81cd03a21794053884110ca0dea013c00f08a6000c08c85730946095401b81e504ee016401c83cd017e0aec09c86b309f226244bc8983004e026c05a804c8073003c01b8003007201142bb4039801e00dc2b9800304aa128c01c805903ca13e404b831712ee180c4ae4039801e00e401b40439242070441f40378ae6000c12a800f0946004401b89c705761ca427c84030e1a265a01bc4a30022000c2b98255005e148c007857b0d4e01ac01b82bb09f2265c2da846f086a07c41e0835d0c9a063c1c78042806f01ac01b80570bf100de01b806b8a3e1c4a01bc0370c01011635785170d4e18a4116868480871a944e580030ae617040178045001e148c16d856d0ae2010c1e0835d0c36144411281050289011600184a30089015e001800f005e011c2cb83e303360e0c1cc404784e203642b080b8808b22b41d440438d4a1a9c23781dd008e10d42198774807301640f2811907ea00e401ec0dd01b6179a01cc95f01fa25e201bc1dd0385000e00184e707d2003c0bc80370bd2179c05789c7107d00de0078003006b139c39482bb138e008e4918712803f040c0b9400791f6045a001c00f003e17a40078179000e16fc00f800f0ada142c0014007801e09d400f8023006a001c022803107860bcc1b2402381860752003c00f04ea001c01b87970072008c1b384910c59008e003800f04ea00dc00f84a3004601c4164857305761714034830f09f205aa01cc00f04ea114c01b81350f2e007c2b680070aee1a9c31e86810a4615cc2b8803905ca0d9c01e82250d2601c41ef403d81d6128c24484ad14e6099201cc00f04ea00dc00f80070592128c01e8022800f007c00782750ae6128c2bb86a70d4a1a044e58007006e010c21882e50071010e343860f0e9500e615d856d06ca)) (q (ReplayFast.packedGroup 6 0x1a9c340868d160a10dc398859301461cf434381870e25001600680050e86000c39e80450b5e1b6a002c5010db60ff43138667082616c4329873f000a1ca2006c44b003a112c28c85bf0ad6217c38c844b001a007639e82810b22008a006c00d0e62165c28c856b004a1e1436d80f1003900962c880010edd003628c85930882008c39e856b001a1e143b7803b0eb2013426f852d09d220e43a140238a32000c03588f90e85008627787288013165428c81ef0e2609bc00440018b36000200ec2870629006e001873c802f0bf41f04015806e22b2009c30b07d900362b5878280170bfc1f084c7017a0e7c1a2864a8013112c4744007808e0032002c3f310e900062ad8529000204ec1a682f9000a0db414281eb0e520c84198823905120b5400440058b26156c2a9859103d6196c1a2839306c20d7c1578285072e0c84269823100c500062cf85910b2a001c29481e500022c3400281a903e612e40fb8a8d0b3212141bd8311068a0e7c1578233044203e40fc8063071200ac196804a800b000400385a10abe156c2a9855d0a52004c17a8221001608040028048801716542c981e506ce014c1b681f5003a0a1407c800b00c6069c004400b81161cc407987188003156c2d08529000207fc35b812b06ce0122000c5a10b3e164c2ad85530b22001c29484b90002002c0fe848506f619441c9838b012a018c11c80750c26088402e821d0436137403f84c904b211c2005c5930016047c0058053000e2a84294859f097207941b98015004a0d14110805d01f20a141578a770436018c1c0818d072e190c03f8259028e05a200ac5930b22167c25c852906e60e4c1a28007154214b400a8a670466088402e80f900fe06241578a7704b2051c00d40158b2616442cf84b90a520dcc1c98345000e2a8429685530ab613742ca822101f20abc10d801509fa132453d400b8042001c55085290002014c0f2800b002e167c25c8373068a008c01280f90442017403f828500be0abc10d825907020f9a012c09900c5008e2c985910b3e12e41b98393068a08cc110805d00fe062402f82af04b2006e1a880ca802f164c2c8859f09720dcc1c98aa1003628ac5338325002e244c48b88c70876244447684c901121c2a00bca2b002e00860a08212803708ac14a40178b2616442cf84b906e60e4c00ac18904160a12005caa106c60074110805d01f2084c0b68ad7027e021c0318a670a0a0e1c03d821a800301c40008017038e05740044001827a14a42cf84b90352137c2ad845b000e16842c9859103ca033c0058aa1002a008400d82c502ba00042418317084613bc17888570a5e11cc06282d714d215dc46886ad08ca140c233820b1231008609e806f0ab615741b182e3003a05b402e80f904260c140dd815d15ae06dc043841506fa086a00dc4b9154200542cf8373068a0b6400d80090b26116200dc06f0b3e16542318483052e0abc07c807f03120a14109805f070208245a2401582a20022005c06f097216842cf80070a5207f4242837b0ca20d1403181f9055e08cc110805d071200ac10880ef04260adc03040078ad609dc02c800b000e179c32080a7004e006c33d832b013e00d41b5801500de01c410781e30101006e00385e704ee190405380270016016408c81e50946008400d868b10a206ac0d480cf0c32187458c80bb059604ec17a86990c26133c09986bf09ba00bc01186d7062e13bc12a882700a212c403c802510f625d2011c00b0b36006c428868b017609dc0038641163206ac2f380a70352187430980210c32033c17a813300b21a6426786bf09ba04ec02d817f09ed006e010859b000e179c13b8641014e009c02c856b0036033c17a86990266219c13188df0d75006e00385e704ee1904053802700160c8c01183cb0c32197417a801b039e00ca011c323043209dc00386410bce029c010859b004e002c2b5810708360662010c0070bce09dc32080a7004e002c2ab855508b6008c01083230932197410c857d05ea006c0e78039007a1a8c2ef802f049609544d1403d88a608f40e4834e8073008c13b80070c82179c053855508b6008432e82f50036073c191800b00672c6408b40218046001c2f382770c82029c0138059019e0bd434c81330042237c08b4021800e179c13b8641014e033c09d857d00b21a64011800b01fe00842e040238aaa116c2ac80070bce09dc32080a70016016434588510352033c58c861d0d32179405c8116800f001c01180b7004f009c24b845b019e00e400d402785ea009a011c007016201b413b8453000e00cc2b582c70016008c2e04033800e114c2b58277058e164400580590a5211b402085a7039a1822011c27708a6016409c80070b2215ac1638497004602a405680ab0ace160403240078016016422982770a5205bc01986f10a66210417a803d027202440d480cf0206041400388f700e62c5c428403d806614cc17a80b7004500ce005803d00ae00f41ec8055007a010c0b7800b00b2114c13b85290ad602dc09c80a9020602b408280ab0c46026c1e88361003a12dc0198567009e01962bf80e4808700f4021804f82f6114c005805904ee14a406b81390122033c027810502060f4417c88db0dae01cc1e98850808700f4032817b08a6016413b8055008602dc09c810501520f4407282f9082d0196005803d00af) (q (ReplayFast.packedGroup 5 0x10f400180af089e284c00e8009089e14ac13980010b861a5c08486070e8500260028737000602bc00386db0d121c9a003c0050e6e000c05780bf0cca1cba001c005001215b4008800d000e0f6c2de87430006002c39e4007800a1cdc008800d0e4e001c39884350232095c1de8013005a11bc31a807c8027002400680110b2e1c9c13884510506160c093831480170014008800d000e1cc4004800b0e6d001e3358006801b004c0068742802f005c39440138026002420688470aae174a009c6db000a1cdc1a08726802300242278719000a1cdc0068743002217dc39e80130e4e10341d2866d076e1cc421a83ab02cd004e00485f7108e1cf4004844f08121ca42ab85530ade185c3af8023016a0b9401880848023067c38c82450cee189a006c00900221cf42fb82ff033e0f845574009800a1cdc39780090e86271c45c86db00261c9c017857912421a9c357819f0c7a145c323800d000a1cdc45c86db0022011c39e873101420b9407b401380121d0c00287370e5e22e436d81790e5e00140048743138e15e435386710cbe18f439b88b90db609d42298177026a1cc4075810714e61c62004c0050ee61cbc39b8009062e006c014801909de1cfc39e83b907e2122c283862505160a3433486790026119c10184688037001439787370e4e006c36d816501660bb200dc727000a00243b9872f00361cf427783b9050609242ec8507033e14642fe401b8e4e0a0c00d85e70c8e05841a9401b811e1c9a004c72f000a1cdc00487390db5005636d872f01660014332873680130054393827502f2094c00440158e5e1ca400280150e6d003638c81e70e25002622980df0269001600280090e8600bc006800f0e7a148436d85430e5e00fc0cf8aaf1242117c1ba4009800a1c9c00d8731001a1b6c21c80210e320a0c12485d900121a82010c00d0db6006c3988439000a1c9c078827b077a13fa00dc00d0db60014393801b0e5e00941fe401b800a1c9c42580af004d00360108411089a006c0bd800d0e86038439780050e4e00bc1418027015e038c063882f05d209441e783d5033e18d42eb862508ee1b04252873c804f091c012c3290c4d0086226801b02f600343a1872901c21cbc0028401126e1c9a006c5bb0019006e002872702f60a0c12a8413115a13d436380c70c52288412340058b7e060c00282530896003620980a5090100163a180050e5e003401f801a801b194c39483fb0de9001600287430772003436d80b3087e0ff412984130b6218bc28983eb0e7e130421683dd0e7a0fcc010400d800a020c3a14005800a150c36d4005879a1dec00685bf04ea00143a0827d0aea) (ReplayFast.packedGroup 2 0x5800d0012000438980070db6001439b843d000602bc20688470aae007c2d1873c801b1d0c00380050e6e000c057891b0e5e221c41f800f0806005c39e400b800e0052000c003015e091c00180af000a1cdc31784c10002163c39740018006144c35780c10012001c36d80050e6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21214 : (runProg 6 (evenMask 217) (s21214,get4 s21214 0) p21214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h102 h107 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21214 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5783 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,Z2256,Z3456⟩,⟨⟨(R u7 Z339 7),Z6128,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u27 Z1559 27),Z2503,Z3776⟩,⟨⟨Z629,Z6460,Z629,Z629⟩,(R u102 Z1756 102),Z2731,Z5043⟩,⟨⟨Z800,(R Z7079 u47 47),Z800,Z800⟩,(R u7 Z1984 7),Z3104,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5857 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1167 71),(R (R Z2318 u47 47) u61 61),Z3547⟩,⟨⟨(R u1 Z398 1),Z6212,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2551 121),Z3841⟩,⟨⟨Z659,(R Z6552 u28 28),Z659,Z659⟩,Z1824,(R u126 Z2803 126),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),(R Z7727 u47 47),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2035,(R u126 Z3199 126),(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z6000 u68 68),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u121 Z1280 121),(R u126 Z2377 126),Z3595⟩,⟨⟨(R u76 Z481 76),Z6296,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1654,Z2612,Z3879⟩,⟨⟨(R u7 Z710 7),Z6652,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1866 u68 68),(R (R Z2876 u120 120) u127 127),(R (R (R (R Z5187 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z1032,(R u121 Z2115 121),(R (R Z3315 u120 120) u127 127),Z5615⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6056,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1487,(R (R Z2453 u107 107) u127 127),Z3710⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z6376,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,(R u65 Z1704 65),Z2668,Z4929⟩,⟨⟨Z758,(R (R Z6847 u28 28) u68 68),Z758,Z758⟩,(R u102 Z1951 102),(R u121 Z2961 121),Z5256⟩,⟨(R Z1074 u69 69),Z2164,Z3372,(R (R Z5699 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5820 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1137 7),Z2282,Z3472⟩,⟨⟨(R u7 Z343 7),Z6148,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u63 Z1569 63),Z2507,Z3783⟩,⟨⟨Z638,Z6476,Z638,Z638⟩,(R u43 Z1773 43),(R Z2741 u61 61),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z7255 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1996 7),Z3118,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5869 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1174 71),Z2339,Z3564⟩,⟨⟨(R u65 Z424 65),Z6236,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1637,Z2573,Z3860⟩,⟨⟨Z679,Z6576,Z679,Z679⟩,Z1830,(R u126 Z2816 126),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨Z897,(R Z7791 u47 47),Z897,Z897⟩,(R Z2055 u56 56),(R u126 Z3203 126),(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6014 u68 68),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u126 Z2386 126),Z3620⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R Z6312 u28 28),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,Z1658,Z2632,Z3883⟩,⟨⟨(R u7 Z722 7),Z6672,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1888,(R u121 Z2949 121),Z5227⟩,⟨(R Z1049 u5 5),(R u121 Z2128 121),Z3321,Z5639⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6076,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1497,(R (R Z2477 u47 47) u64 64),Z3718⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z6400,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,Z1732,Z2694,Z4981⟩,⟨⟨(R Z779 u12 12),(R Z6864 u68 68),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u102 Z1960 102),(R u126 (R u121 Z2992 121) 126),Z5272⟩,⟨Z1079,Z2188,Z3378,Z5761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5832 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1145 7),(R u76 Z2286 76),Z3505⟩,⟨⟨(R u71 Z368 71),Z6172,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1582,(R u57 Z2516 57),Z3806⟩,⟨⟨(R Z647 u69 69),Z6504,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1814 u67 67),Z2766,(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z7465 u47 47),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),(R u126 (R u121 Z3155 121) 126),Z5511⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5968 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1205 u20 20) u56 56),Z2346,Z3570⟩,⟨⟨(R u26 Z450 26),Z6252,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1641,(R Z2585 u58 58),Z3866⟩,⟨⟨Z699,(R Z6592 u47 47),Z699,Z699⟩,Z1835,Z2837,(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7801,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u102 Z2069 102),(R u126 Z3210 126),(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6024 u68 68),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u126 Z2393 126),Z3645⟩,⟨⟨(R u76 Z576 76),Z6328,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u1 Z1672 1),Z2658,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),Z6688,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1897 u5 5),(R u121 Z2953 121),Z5240⟩,⟨Z1056,Z2141,Z3326,(R (R Z5650 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6092 u47 47),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1536 126),Z2487,Z3735⟩,⟨⟨Z609,Z6416,Z609,Z609⟩,Z1740,(R Z2713 u120 120),Z4998⟩,⟨⟨Z787,(R Z6879 u68 68),Z787,Z787⟩,(R u102 Z1969 102),(R (R (R Z3069 u91 91) u107 107) u127 127),Z5285⟩,⟨(R Z1101 u30 30),(R u43 Z2243 43),Z3386,Z5770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5844 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1158 71),Z2295,Z3531⟩,⟨⟨Z387,Z6188,Z387,Z387⟩,(R (R Z1604 u91 91) u127 127),(R u121 Z2541 121),Z3833⟩,⟨⟨Z652,(R Z6524 u47 47),Z652,Z652⟩,Z1819,Z2772,(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7543 u47 47),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5518 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5984 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1229 u84 84),(R u62 Z2358 62),Z3579⟩,⟨⟨(R u76 Z470 76),Z6272,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1650,Z2602,Z3875⟩,⟨⟨Z703,Z6628,Z703,Z703⟩,Z1849,(R (R Z2872 u120 120) u127 127),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z7825,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u57 (R u43 Z2086 43) 57),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),Z5610⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6040,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1461,(R (R Z2448 u107 107) u127 127),Z3689⟩,⟨⟨(R u76 Z585 76),Z6348,(R u76 Z585 76),(R u76 Z585 76)⟩,(R u65 Z1698 65),Z2663,(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z6808 u28 28) u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1902 102),(R u121 Z2957 121),Z5248⟩,⟨Z1067,Z2154,Z3341,(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6112,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1553,Z2498,Z3759⟩,⟨⟨(R Z621 u5 5),(R Z6440 u47 47),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u102 Z1750 102),(R (R Z2718 u84 84) u120 120),Z5032⟩,⟨⟨(R u76 Z796 76),(R Z6999 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u102 Z1975 102),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5289 u56 56) u120 120)⟩,⟨Z1114,(R u43 Z2248 43),Z3443,Z5775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5784,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1129,Z2259,Z3469⟩,⟨⟨(R u7 Z340 7),Z6136,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u63 (R u27 Z1560 27) 63),Z2504,Z3778⟩,⟨⟨Z631,Z6464,Z631,Z631⟩,(R u102 Z1757 102),Z2732,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u76 Z803 76),(R Z7135 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u7 Z1987 7),Z3114,Z5296⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5860 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1169 71),(R (R Z2319 u47 47) u61 61),Z3548⟩,⟨⟨(R u1 Z402 1),(R Z6224 u47 47),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2560,Z3854⟩,⟨⟨Z663,(R (R Z6560 u28 28) u47 47),Z663,Z663⟩,Z1825,(R u126 (R u102 Z2806 102) 126),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),(R (R Z7738 u28 28) u47 47),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2048,(R u126 Z3200 126),Z5562⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z6004 u68 68),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,(R (R Z1282 u90 90) u91 91),(R u126 Z2380 126),Z3596⟩,⟨⟨Z484,Z6300,Z484,Z484⟩,Z1655,Z2613,Z3880⟩,⟨⟨(R u7 Z713 7),Z6656,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1870 u68 68),(R Z2877 u127 127),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R Z1044 u5 5),(R u121 Z2117 121),Z3317,(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6060,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1490,Z2454,Z3713⟩,⟨⟨(R u76 Z595 76),Z6380,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1706,Z2669,Z4933⟩,⟨⟨Z772,(R Z6856 u68 68),Z772,Z772⟩,(R u102 Z1954 102),(R u121 Z2962 121),Z5269⟩,⟨(R Z1075 u69 69),Z2183,Z3373,(R (R Z5702 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5824,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1139 7),(R u76 Z2283 76),Z3491⟩,⟨⟨(R u7 Z344 7),Z6152,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u63 (R u27 Z1571 27) 63),(R u57 Z2509 57),Z3801⟩,⟨⟨Z641,(R Z6484 u47 47),Z641,Z641⟩,(R u43 Z1782 43),(R Z2744 u61 61),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u1 Z821 1),Z7289,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u71 Z2007 71),Z3120,(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5956 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),Z2342,Z3566⟩,⟨⟨(R u65 Z430 65),Z6240,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1638,Z2579,Z3861⟩,⟨⟨Z680,Z6580,Z680,Z680⟩,Z1831,(R u126 (R u102 Z2818 102) 126),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨Z909,Z7792,Z909,Z909⟩,(R u102 Z2057 102),(R u126 Z3205 126),Z5573⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6016 u68 68),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u126 (R u102 Z2388 102) 126),Z3632⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z6316,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,Z1659,Z2645,Z3884⟩,⟨⟨(R u71 Z733 71),Z6676,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z2950 121),Z5231⟩,⟨Z1051,(R Z2131 u107 107),Z3322,(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6080,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1498,(R Z2480 u64 64),Z3719⟩,⟨⟨Z599,Z6404,Z599,Z599⟩,(R Z1734 u38 38),Z2695,Z4984⟩,⟨⟨(R Z780 u12 12),(R Z6867 u68 68),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u102 Z1962 102),(R u126 (R u121 Z2996 121) 126),Z5273⟩,⟨Z1082,(R u43 Z2198 43),Z3382,Z5762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5833,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1146 7),(R u76 Z2287 76),Z3519⟩,⟨⟨(R u71 Z369 71),Z6176,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1601 u91 91) u127 127),(R u57 Z2518 57),Z3809⟩,⟨⟨(R Z649 u69 69),Z6508,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1815 u67 67) u107 107),Z2767,(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7483 u47 47),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),(R u126 (R u121 Z3156 121) 126),Z5513⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5972 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1207 u20 20) u56 56),Z2348,Z3572⟩,⟨⟨(R u26 Z459 26),Z6260,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1643,(R Z2586 u58 58),Z3868⟩,⟨⟨Z700,Z6600,Z700,Z700⟩,Z1837,(R u63 Z2839 63),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7809 u47 47),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u102 Z2071 102),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R Z5581 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z6028 u68 68),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u76 Z1439 76),(R u126 (R u102 Z2394 102) 126),Z3649⟩,⟨⟨(R u76 Z578 76),Z6332,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u1 Z1678 1),Z2660,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),Z6694,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u102 Z1898 102),(R u121 Z2954 121),Z5242⟩,⟨Z1058,Z2147,Z3328,Z5665⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6100,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u126 Z1541 126),Z2488,Z3737⟩,⟨⟨Z615,Z6424,Z615,Z615⟩,(R u102 Z1743 102),(R (R Z2714 u84 84) u120 120),Z5013⟩,⟨⟨Z788,(R Z6936 u28 28),Z788,Z788⟩,(R u102 Z1971 102),Z3071,Z5286⟩,⟨Z1103,(R u43 Z2244 43),Z3388,(R (R Z5771 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5847 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u71 Z1161 71),Z2304,Z3534⟩,⟨⟨(R u1 Z389 1),Z6192,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1605 u91 91) u127 127),(R u121 Z2542 121),Z3835⟩,⟨⟨Z653,Z6532,Z653,Z653⟩,Z1820,(R u62 Z2777 62),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z7561 u47 47),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),(R u126 Z3195 126),Z5519⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5988 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1231 u84 84) u120 120),(R u62 Z2360 62),Z3589⟩,⟨⟨Z473,Z6276,Z473,Z473⟩,Z1651,Z2607,Z3876⟩,⟨⟨Z704,Z6632,Z704,Z704⟩,Z1858,(R (R Z2873 u120 120) u127 127),(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7827 u47 47),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u57 Z2089 57),(R u126 Z3302 126),Z5611⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6044,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2450 u107 107) u127 127),Z3690⟩,⟨⟨(R u76 Z588 76),Z6352,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u65 Z1700 65),Z2664,(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z749 71),(R (R Z6841 u28 28) u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u102 Z1903 102),(R u121 Z2958 121),Z5251⟩,⟨(R Z1070 u69 69),(R Z2157 u58 58),Z3351,Z5689⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6116,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u27 Z1554 27),Z2500,Z3760⟩,⟨⟨(R Z623 u5 5),Z6448,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u102 Z1751 102),Z2719,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u76 Z797 76),(R Z7000 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u102 Z1976 102),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5290⟩,⟨Z1124,(R u43 Z2250 43),Z3445,(R (R Z5776 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5786 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1132 7),Z2279,Z3470⟩,⟨⟨(R u7 Z341 7),Z6140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u27 Z1564 27),Z2505,Z3780⟩,⟨⟨Z632,Z6468,Z632,Z632⟩,Z1765,Z2735,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z804,(R Z7164 u47 47),Z804,Z804⟩,(R u7 Z1990 7),Z3115,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5863 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1171 71),Z2334,Z3550⟩,⟨⟨(R u65 Z415 65),Z6226,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2567,Z3858⟩,⟨⟨Z665,(R Z6562 u28 28),Z665,Z665⟩,Z1827,(R u126 Z2807 126),(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R u26 Z884 26),(R Z7739 u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,(R Z2052 u38 38),(R u126 Z3201 126),(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6008 u68 68),Z247,Z247⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u126 (R u102 Z2382 102) 126),Z3616⟩,⟨⟨(R Z491 u90 90),Z6304,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1656,Z2620,Z3881⟩,⟨⟨(R u7 Z716 7),Z6660,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1871,(R u57 Z2945 57),Z5222⟩,⟨(R Z1046 u5 5),(R u121 Z2119 121),Z3318,Z5632⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6068,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1495,Z2472,Z3715⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z6392 u47 47),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,Z1712,Z2674,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z774,(R Z6858 u68 68),Z774,Z774⟩,(R u102 Z1956 102),(R u121 Z2963 121),Z5270⟩,⟨Z1076,Z2185,Z3375,Z5703⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5825 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1141 7),(R u76 Z2284 76),Z3498⟩,⟨⟨(R u71 Z362 71),(R Z6160 u47 47),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u63 (R u27 Z1572 27) 63),(R u57 Z2512 57),Z3803⟩,⟨⟨Z644,Z6492,Z644,Z644⟩,(R Z1788 u3 3),Z2761,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z7374 u47 47),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2010 71),Z3121,Z5308⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5960 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,Z2344,Z3568⟩,⟨⟨(R u65 Z431 65),Z6244,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1639,(R Z2581 u58 58),Z3863⟩,⟨⟨Z683,Z6584,Z683,Z683⟩,Z1833,Z2825,(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7793,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u102 Z2058 102),(R u126 Z3206 126),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6020 u47 47) u68 68),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u27 Z1358 27),(R u126 Z2390 126),Z3633⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z6320,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R u1 Z1663 1),Z2646,Z3885⟩,⟨⟨(R u71 Z736 71),(R Z6680 u47 47),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1894 u5 5) u38 38),(R u121 Z2951 121),(R (R Z5232 u56 56) u120 120)⟩,⟨Z1053,Z2136,Z3323,Z5643⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6084,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1530 126),Z2482,Z3722⟩,⟨⟨Z605,Z6408,Z605,Z605⟩,(R Z1735 u38 38),Z2700,Z4985⟩,⟨⟨(R Z783 u12 12),(R Z6876 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u102 Z1963 102),(R u126 (R u121 Z2997 121) 126),(R (R Z5274 u56 56) u120 120)⟩,⟨Z1088,(R (R (R u43 Z2210 43) u47 47) u59 59),Z3384,Z5764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5835 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1148 7),(R u76 Z2288 76),Z3521⟩,⟨⟨(R u71 Z370 71),Z6180,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1602 u91 91) u127 127),(R u121 Z2535 121),Z3823⟩,⟨⟨(R Z650 u69 69),Z6512,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1817 u67 67) u107 107),Z2769,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z7484,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),(R u126 (R u121 Z3157 121) 126),Z5514⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5976 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1210,(R u62 Z2351 62),Z3574⟩,⟨⟨(R Z462 u12 12),Z6264,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1646,Z2590,Z3873⟩,⟨⟨Z701,Z6616,Z701,Z701⟩,Z1846,Z2863,(R (R Z5174 u20 20) u84 84)⟩,⟨⟨Z917,Z7810,Z917,Z917⟩,(R Z2081 u120 120),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5588⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6032,(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2429,Z3651⟩,⟨⟨(R u76 Z582 76),(R Z6340 u47 47),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u65 Z1689 65),Z2661,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z6700,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u102 Z1899 102),(R u121 Z2955 121),Z5243⟩,⟨Z1060,Z2149,Z3333,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6104,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u126 Z1542 126),Z2489,Z3739⟩,⟨⟨Z618,Z6428,Z618,Z618⟩,(R u102 Z1744 102),(R (R Z2715 u84 84) u120 120),Z5014⟩,⟨⟨(R u76 Z790 76),(R Z6993 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u102 Z1972 102),(R (R (R Z3092 u58 58) u59 59) u64 64),Z5287⟩,⟨Z1105,(R u43 Z2245 43),Z3390,Z5772⟩⟩⟩,⟨⟨⟨⟨Z35,Z5848,Z35,Z35⟩,(R u71 Z1163 71),Z2313,Z3545⟩,⟨⟨(R u1 Z392 1),Z6200,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1606,(R u121 Z2544 121),Z3837⟩,⟨⟨Z654,(R Z6544 u28 28),Z654,Z654⟩,Z1821,(R u62 Z2781 62),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z859,(R Z7627 u47 47),Z859,Z859⟩,(R u71 Z2023 71),(R u126 Z3197 126),Z5527⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5992 u28 28) u68 68),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,(R (R Z1233 u84 84) u120 120),(R u62 Z2364 62),Z3591⟩,⟨⟨(R u76 Z477 76),(R Z6284 u47 47),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1652,Z2608,Z3877⟩,⟨⟨Z705,Z6636,Z705,Z705⟩,Z1861,(R Z2874 u120 120),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z7829,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u57 (R u43 Z2095 43) 57),(R u126 Z3303 126),Z5612⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6048,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2451 u127 127),Z3707⟩,⟨⟨(R u76 Z591 76),Z6356,(R u76 Z591 76),(R u76 Z591 76)⟩,(R u65 Z1701 65),Z2665,Z4923⟩,⟨⟨(R u71 Z751 71),(R (R Z6844 u28 28) u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u102 Z1905 102),(R u121 Z2959 121),Z5254⟩,⟨(R Z1072 u69 69),(R Z2159 u58 58),Z3352,(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6120,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u63 Z1557 63),Z2501,Z3762⟩,⟨⟨(R Z625 u5 5),Z6452,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1752,Z2723,Z5038⟩,⟨⟨Z798,(R Z7031 u47 47),Z798,Z798⟩,Z1977,Z3102,Z5293⟩,⟨Z1126,Z2253,Z3446,Z5779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5819,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),(R u76 Z2281 76),Z3471⟩,⟨⟨(R u7 Z342 7),Z6144,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u63 (R u27 Z1566 27) 63),Z2506,Z3782⟩,⟨⟨Z635,Z6472,Z635,Z635⟩,(R u43 Z1770 43),(R Z2740 u61 61),Z5052⟩,⟨⟨Z811,(R Z7167 u47 47),Z811,Z811⟩,(R u7 Z1993 7),Z3117,Z5303⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5866 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1172 71),Z2336,Z3563⟩,⟨⟨(R u65 Z418 65),Z6232,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1634,Z2572,Z3859⟩,⟨⟨(R Z675 u30 30),Z6572,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1828,(R u126 (R u102 Z2815 102) 126),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R Z887 u20 20),(R (R Z7763 u28 28) u47 47),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2053 u38 38) u56 56),(R u126 Z3202 126),Z5568⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6012 u68 68),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u126 Z2384 126),Z3619⟩,⟨⟨Z493,Z6308,Z493,Z493⟩,Z1657,Z2626,Z3882⟩,⟨⟨(R u7 Z719 7),(R Z6664 u47 47),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1885,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z5225⟩,⟨(R Z1047 u5 5),(R u121 Z2126 121),Z3319,Z5633⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6072,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1496,(R (R Z2475 u47 47) u64 64),Z3716⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z6394,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,Z1726,Z2680,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z778,(R Z6861 u68 68),Z778,Z778⟩,(R u102 Z1957 102),(R u121 Z2964 121),Z5271⟩,⟨Z1077,Z2187,Z3376,(R (R Z5705 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5829 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1143 7),Z2285,Z3501⟩,⟨⟨(R u71 Z363 71),Z6168,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1581,(R u57 Z2515 57),Z3805⟩,⟨⟨(R Z646 u69 69),Z6500,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1813 u67 67) u107 107),Z2764,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7451 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),Z3123,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5964 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1203 u20 20),Z2345,Z3569⟩,⟨⟨Z440,Z6248,Z440,Z440⟩,Z1640,(R Z2582 u58 58),Z3864⟩,⟨⟨Z689,Z6588,Z689,Z689⟩,Z1834,(R u63 Z2836 63),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7798,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u102 Z2067 102),(R u126 Z3209 126),Z5577⟩⟩,⟨⟨⟨Z287,(R Z6022 u68 68),Z287,Z287⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u126 (R u102 Z2391 102) 126),Z3642⟩,⟨⟨(R u76 Z575 76),Z6324,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u1 Z1666 1),Z2649,Z3886⟩,⟨⟨(R u71 Z739 71),Z6684,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1895 u5 5) u38 38),(R u121 Z2952 121),Z5237⟩,⟨Z1054,Z2140,Z3325,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6086,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1535 126),Z2485,Z3733⟩,⟨⟨Z606,(R Z6412 u28 28),Z606,Z606⟩,(R u102 Z1739 102),Z2706,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u76 Z785 76),(R (R Z6878 u47 47) u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u102 Z1966 102),(R u121 Z3046 121),Z5275⟩,⟨Z1089,Z2242,Z3385,(R (R Z5765 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5840 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1149 7),(R Z2289 u107 107),Z3524⟩,⟨⟨(R Z386 u68 68),Z6184,(R Z386 u68 68),(R Z386 u68 68)⟩,(R Z1603 u127 127),(R u121 Z2538 121),Z3830⟩,⟨⟨(R Z651 u69 69),Z6516,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1818,Z2770,(R (R Z5111 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z7529 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),(R u62 Z3191 62),Z5517⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5980 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,(R u62 Z2354 62),Z3575⟩,⟨⟨(R u76 Z467 76),Z6268,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1649,Z2596,Z3874⟩,⟨⟨Z702,(R Z6620 u47 47),Z702,Z702⟩,Z1847,Z2864,(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7812 u47 47),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2083,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z5591⟩⟩,⟨⟨⟨(R u102 Z292 102),Z6036,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1447,Z2431,Z3663⟩,⟨⟨(R u76 Z584 76),Z6342,(R u76 Z584 76),(R u76 Z584 76)⟩,(R u65 Z1692 65),Z2662,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6708 u47 47),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1900 102),(R u121 Z2956 121),(R (R Z5244 u56 56) u120 120)⟩,⟨Z1064,Z2151,Z3339,Z5670⟩⟩,⟨⟨⟨Z334,Z6108,Z334,Z334⟩,(R u126 Z1546 126),Z2495,Z3756⟩,⟨⟨(R Z620 u5 5),Z6432,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u102 Z1749 102),(R (R Z2717 u84 84) u120 120),Z5029⟩,⟨⟨(R u76 Z795 76),(R Z6997 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u102 Z1974 102),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5288⟩,⟨Z1108,(R u43 Z2247 43),Z3415,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5850 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1165 71),(R (R Z2316 u47 47) u61 61),Z3546⟩,⟨⟨(R u1 Z396 1),Z6208,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1614,(R u121 Z2550 121),Z3840⟩,⟨⟨Z657,(R Z6548 u28 28),Z657,Z657⟩,Z1822,(R u62 Z2790 62),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z864,Z7629,Z864,Z864⟩,Z2030,(R u126 Z3198 126),(R (R Z5529 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z5996 u68 68),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u121 Z1279 121),(R u62 Z2367 62),Z3593⟩,⟨⟨(R u76 Z479 76),Z6292,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1653,Z2611,Z3878⟩,⟨⟨(R u7 Z707 7),(R Z6644 u47 47),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1865,(R (R Z2875 u120 120) u127 127),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z1023,(R u57 (R u43 Z2097 43) 57),(R u126 Z3306 126),(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6052,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z2452 u107 107) u127 127),Z3708⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z6368,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,(R u65 Z1703 65),Z2666,Z4927⟩,⟨⟨Z754,(R (R Z6846 u28 28) u68 68),Z754,Z754⟩,(R Z1923 u69 69),(R u121 Z2960 121),(R (R Z5255 u56 56) u120 120)⟩,⟨(R Z1073 u69 69),(R Z2160 u58 58),Z3353,Z5691⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6124,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u27 Z1558 27),Z2502,Z3763⟩,⟨⟨Z628,(R Z6456 u28 28),Z628,Z628⟩,(R u102 Z1755 102),Z2725,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z799,Z7032,Z799,Z799⟩,(R u7 Z1981 7),Z3103,Z5294⟩,⟨Z1127,Z2254,Z3447,(R (R Z5780 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21214 ok21214)
