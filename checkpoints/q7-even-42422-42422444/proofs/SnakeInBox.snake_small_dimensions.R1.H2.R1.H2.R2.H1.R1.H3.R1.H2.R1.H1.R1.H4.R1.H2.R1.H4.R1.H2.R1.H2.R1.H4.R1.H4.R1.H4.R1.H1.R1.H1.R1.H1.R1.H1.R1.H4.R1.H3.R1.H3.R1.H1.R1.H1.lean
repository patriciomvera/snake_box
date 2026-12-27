import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s36616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 1044939578295173158) (lf 90117)) (node (lf 14966579355) (lf 85767678754844) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 8412670160794827784246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973834954) (lf 8191264170624869285896) (lf 15973834954) (lf 15973834954))) (node (node (lf 81000834017453136398098442) (lf 1053936880133685292) (lf 15571026104) (lf 81000834017453136398098442)) (node (lf 88859811120685952352403462) (lf 10469965852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 125351037157440) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577773750) (lf 936849886958714892) (lf 16577773750) (lf 16577773750))) (node (node (lf 10403111059) (lf 112155958018059) (lf 10403111059) (lf 10403111059)) (node (lf 35737416572945) (lf 819749695953223724) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 126458065109076) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 972865490508840982) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007061) (lf 1026904284635496472) (lf 119309428007061) (lf 119309428007061)) (node (lf 104466155454618) (lf 1026922976333217844) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 828753601639006240) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 954846692946640920) (lf 114361557975082) (lf 1597579)) (node (lf 88521357631641) (lf 8633913981795782049820) (lf 88521357631641) (lf 88521357631641)) (node (lf 119311039013063) (lf 954865381221597242) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943823) (lf 6493920523659648335884) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187975) (lf 119852807651339) (lf 1071984267951456326) (lf 1187975)) (node (lf 58827831877675) (lf 426024) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 8633995070778330677320) (lf 14027448519) (lf 14027448519)) (node (lf 3260675) (lf 7674521155976508391444) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840614172431630340) (lf 1106006) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 1053936877918748716) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1053962167626055770) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244331) (lf 972874286601994262) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 1026904284635594776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 954875276826345524) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789605) (lf 8191047997842755108872) (lf 15369789605) (lf 15369789605)) (node (lf 3408215) (lf 127555698163744) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 936849889374634032) (lf 1122439)) (node (lf 15235063971) (lf 109961632350236) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1026922976333447226) (lf 1663051) (lf 1663051)) (node (lf 1712305) (lf 7305604284502109274124) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 1026920777309929483) (lf 2214731789) (lf 2214731789)) (node (lf 11068532859376786292772) (lf 13422362664) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396576851988690042896) (lf 954875276960628812) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 1044926382947483668) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 983047) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957927) (lf 954857684774584364) (lf 101717107957927) (lf 101717107957927)) (node (lf 761941) (lf 855760903269236748) (lf 761941) (lf 761941)) (node (lf 3473717) (lf 972891878788300822) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 125354526933016) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728707) (lf 128649974693940) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 6494001586253917896712) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457381) (lf 909817289648717860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109960827576454) (lf 128652189450280) (lf 1044957171152568368) (lf 109960827576454)) (node (lf 11544076450) (lf 1026906483659030556) (lf 11544076450) (lf 11544076450)) (node (lf 129207314768067) (lf 13422362688) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859795) (lf 7305658327697637818380) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 9060401216) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 128650914381864) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 125358016593996) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685128) (lf 774702701744554008) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651925158) (lf 126455380754476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966964382) (lf 5903588682303826657288) (lf 14966964382) (lf 14966964382)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 774704901304713244) (lf 2214846491) (lf 2214846491)) (node (lf 15369674957) (lf 102266795671606) (lf 15369674957) (lf 15369674957)) (node (lf 128108608659657) (lf 909828288926007304) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424627) (lf 999917875538673700) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1044943976341749798) (lf 155659)) (node (lf 8191210140627843104918) (lf 85769960456220) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 1026920777310191670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 999917873659625480) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 100064618266676) (lf 1044943977952362558) (lf 112711552966797)) (node (lf 819750800901554310) (lf 954857684640038952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 14630469696) (lf 1695823) (lf 1695823)) (node (lf 25233924212) (lf 7674737324360576057356) (lf 25233924212) (lf 25233924212))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681310224) (lf 100067101294636) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856248672278) (lf 1053962166686400598) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309861) (lf 972867689532129302) (lf 3309861) (lf 3309861))) (node (node (lf 119309428007049) (lf 819738699360550936) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 112155286831156) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 1044916486537379848) (lf 15772475619) (lf 15772475619)) (node (lf 3457357) (lf 1044926383752790048) (lf 3457357) (lf 3457357)))) (node (node (node (lf 873787397950750854) (lf 10201653272) (lf 118760006991914) (lf 873787397950750854)) (node (lf 88521290514584) (lf 954848888547180572) (lf 88521290514584) (lf 88521290514584)) (node (lf 119310502125705) (lf 12482773050) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411994831) (lf 7453151215494289850380) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 9060679732) (lf 127557845991498) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 1035927976698888232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8634031099575349706824) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 7674539170375017906196) (lf 3449251) (lf 3449251))) (node (node (lf 85772108734610) (lf 119856096542810) (lf 85772108734610) (lf 85772108734610)) (node (lf 1387172460461703204) (lf 7822320301741961707564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 1053967665184194660) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 936849887629803542) (lf 3391789) (lf 3391789))) (node (node (lf 120407194837147) (lf 900803496411463704) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 1035940071326974004) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808365639) (lf 6493974564656153624584) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 1044943975939096608) (lf 3440987) (lf 3440987)))) (node (node (node (lf 22541666164741) (lf 85770967646236) (lf 972881984928333872) (lf 22541666164741)) (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8634058113476532584506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 6125039685380314759180) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 954865381221548043) (lf 3288473609) (lf 3288473609)) (node (lf 11812577444) (lf 1053954470104891432) (lf 11812577444) (lf 11812577444)) (node (lf 14027432137) (lf 116561923440716) (lf 14027432137) (lf 14027432137)) (node (lf 3211535) (lf 7305703368091958116372) (lf 3211535) (lf 3211535))) (node (node (lf 100615985504407) (lf 702645107438092312) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 116559775957036) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820701) (lf 720657312494387220) (lf 6241820701) (lf 6241820701)) (node (lf 3522871) (lf 127557845565462) (lf 3522871) (lf 3522871))) (node (node (lf 10478164982626875817996) (lf 774704900767809564) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235342531) (lf 1035947767908483124) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 972868788104249352) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 972874287541518372) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 819749693805658123) (lf 127556101013566) (lf 106507)) (node (lf 15302230181) (lf 10469687324) (lf 15302230181) (lf 15302230181)) (node (lf 8634058123378647646346) (lf 1035940071326974016) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 991349) (lf 792710503452721164) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 524299) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 837764092583641132) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 13691191372) (lf 14698569875) (lf 14698569875)) (node (lf 3490073) (lf 8781587009179482718228) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462613) (lf 83567179005976) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416630936) (lf 837769590141796404) (lf 12416630936) (lf 12416630936)) (node (lf 193520355475488) (lf 828739306377019400) (lf 193520355475488) (lf 193520355475488)) (node (lf 3457347) (lf 8191210137324945391642) (lf 3457347) (lf 3457347))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 125358554316994) (lf 100061330014262) (lf 125358554316994) (lf 125358554316994)) (node (lf 1925227) (lf 127555697967112) (lf 1925227) (lf 1925227)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 102263641554955) (lf 8191291208715307974694) (lf 548883)) (node (lf 35736342732825) (lf 7822239228152575868956) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 119858981978166) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8781650052977196253192) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707914) (lf 109960223064116) (lf 972888583474593862) (lf 918828892453707914)) (node (lf 8486322024707295297670) (lf 1053936877918584872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 15301640256) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 1044946173620207628) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 13690830859) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 7822257251347178405932) (lf 1466419) (lf 1466419)) (node (lf 119311240331416) (lf 15301640278) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260711) (lf 972868789043773462) (lf 3260711) (lf 3260711))) (node (node (lf 7969822186296669536392) (lf 7527109335172172431384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356211759) (lf 125351036977204) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 828744803935240200) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 7305703374689027883040) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 819740903148535836) (lf 127556636950570) (lf 1409392645)) (node (lf 1335331) (lf 1035913683047809052) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 7822338323837052616762) (lf 14027399305) (lf 14027399305)) (node (lf 16040927441) (lf 1044916486805815308) (lf 16040927441) (lf 16040927441))) (node (node (lf 1433735) (lf 837769590141796359) (lf 127557846040656) (lf 1433735)) (node (lf 26941055131661) (lf 1053944574500093992) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 13422477384) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 972865490374623252) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 900814491527741484) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 15436021862) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211569) (lf 8191210135125922136086) (lf 3211569) (lf 3211569))) (node (node (lf 102815008776339) (lf 112160387203096) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047604256) (lf 116554004594740) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 7674566185375712411656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 1044949473497317408) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 3489988619) (lf 8191246178216592326704) (lf 40134926082057)) (node (lf 29140078370853) (lf 112160655638556) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 125356808634426) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007667) (lf 7305631306099873546252) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 1053944574500093963) (lf 5436219409) (lf 5436219409)) (node (lf 96768634421388) (lf 116556286296104) (lf 96768634421388) (lf 96768634421388)) (node (lf 941365585509941392) (lf 13690912844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 819738705199775878) (lf 702645109048705048) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 11543429164) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087631) (lf 101165137092630) (lf 6376087631) (lf 6376087631)) (node (lf 3522875) (lf 7305631313796454940698) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397517) (lf 85766202261532) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295834819) (lf 125352379449396) (lf 14295834819) (lf 14295834819)) (node (lf 131407143297191) (lf 101164196904968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211631) (lf 127555698196516) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1155211) (lf 918828891312324652) (lf 999907981276201030) (lf 1155211)) (node (lf 30239724216359) (lf 119857237147676) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 116554004594752) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 909804095509184524) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 981894678989979720) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 94563771777068) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 14227783764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3277083) (lf 1071984264596013076) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 774702703086764056) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515672) (lf 954863182198259764) (lf 1515672) (lf 1515672)) (node (lf 1859683) (lf 8190984947447971807240) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 1044943975536443418) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 8633850931400998748188) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 109963377180726) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 8191210127429340741640) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 891813892429758502) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 702645113813434392) (lf 1044957170481479718) (lf 1335431)) (node (lf 2214797329) (lf 8633895967397272535068) (lf 2214797329) (lf 2214797329)) (node (lf 14027399367) (lf 128655075131446) (lf 14027399367) (lf 14027399367)) (node (lf 1648378493627121710) (lf 5903624713299868942348) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647199) (lf 116557292929076) (lf 1044949476047454278) (lf 647199)) (node (lf 26940786647049) (lf 109955995041832) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 983104) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 127557845483532) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465157) (lf 14228185172) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 8486340038001930223660) (lf 3959873587) (lf 3959873587)) (node (lf 119311240331416) (lf 8634103167064992415834) (lf 119311240331416) (lf 119311240331416)) (node (lf 3457321) (lf 999881586956910614) (lf 3457321) (lf 3457321))) (node (node (lf 50031738724379) (lf 918817891968090136) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 954873077803057204) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134604257418382426148) (lf 1044917586049024008) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424597) (lf 909828290536620064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 900805696441352220) (lf 15571025962) (lf 73735)) (node (lf 3422871587) (lf 7527172387765978988572) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013001) (lf 8633995063081749282874) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040730801) (lf 7674521151578461880332) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695919) (lf 918834384642424839) (lf 127558248759390) (lf 1695919)) (node (lf 59926672416805) (lf 8053588008) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465225) (lf 125357748158536) (lf 5436465225) (lf 5436465225)) (node (lf 3326217) (lf 1044925283435839508) (lf 3326217) (lf 3326217))) (node (node (lf 47830836387863) (lf 15435874315) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 8412634126500250615852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761947) (lf 666609718516678668) (lf 761947) (lf 761947)) (node (lf 3326257) (lf 8191246163922941165590) (lf 3326257) (lf 3326257))) (node (node (lf 8043492070650799079562) (lf 954846691940007960) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 116556286296116) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 8781370829800298774536) (lf 128108608643271) (lf 128108608643271)) (node (lf 3514795) (lf 1071984265401319456) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014209030) (lf 116557292929064) (lf 972891880533131312) (lf 79791760605869320014209030)) (node (lf 29140078338053) (lf 8486457122796149047324) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 918844280247222336) (lf 129206375243971) (lf 129206375243971)) (node (lf 111830139851395718072385586) (lf 738667307521572876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 109960223064128) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 14630469672) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 981896877006602316) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 7674737328758622568468) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 8486204919017992585240) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 119858310889516) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967062734) (lf 118760544362566) (lf 14967062734) (lf 14967062734)) (node (lf 3326271) (lf 7305658335394219212826) (lf 3326271) (lf 3326271))) (node (node (lf 87971467575436) (lf 1026906483658653724) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369674947) (lf 15704342580) (lf 15369674947) (lf 15369674947)) (node (lf 9076843046387410583718) (lf 7674638242969750470664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342703) (lf 8191246171619522560036) (lf 3342703) (lf 3342703)))) (node (node (node (lf 42334217805837) (lf 1026915282369413164) (lf 127556906319946) (lf 42334217805837)) (node (lf 56628540203047) (lf 8634112140179386712092) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802504266) (lf 1053958868151468096) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7986798679) (lf 7305703363693911605260) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 94566053478444) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564368533) (lf 8634103163766457532500) (lf 14564368533) (lf 14564368533)) (node (lf 3490077) (lf 1044919786011836438) (lf 3490077) (lf 3490077))) (node (node (lf 101715631349909) (lf 94568200896536) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 1035927976698888244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806307) (lf 5903624711100845686792) (lf 6778806307) (lf 6778806307)) (node (lf 3490121) (lf 6493992592248802672672) (lf 3490121) (lf 3490121))) (node (node (lf 12819112095) (lf 85766202359836) (lf 12819112095) (lf 12819112095)) (node (lf 56630687883331) (lf 8412634131997808754742) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176132714901618730) (lf 8191246156226359771144) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 7674737338654227218470) (lf 155653)) (node (lf 12819095703) (lf 981870486713958428) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 8486457137089800208438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772434634) (lf 972891877848776712) (lf 15772434634) (lf 15772434634))) (node (node (lf 95118293082253) (lf 11543085063) (lf 130856380727406) (lf 95118293082253)) (node (lf 100617059360931) (lf 94561490010152) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980237) (lf 8053768256) (lf 13758980237) (lf 13758980237)) (node (lf 206716307161204) (lf 118759604977676) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 981896874993221643) (lf 12013723795) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 8412535047308448284716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1053958869091172436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178789) (lf 8191075027137100775446) (lf 3178789) (lf 3178789))) (node (node (lf 101715631349897) (lf 83570937200664) (lf 101715631349897) (lf 101715631349897)) (node (lf 12752216218) (lf 1053944574500094004) (lf 12752216218) (lf 12752216218)) (node (lf 15772459235) (lf 7674512142180183867400) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 7305658338692754096160) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 83571944112152) (lf 14497021994) (lf 1335443)) (node (lf 88521223381137) (lf 102265050841116) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107132035271) (lf 102260353269818) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943791) (lf 828743704692031500) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302673) (lf 119856096297012) (lf 8191291228506517274698) (lf 1302673)) (node (lf 58827026554915) (lf 100059853537320) (lf 58827026554915) (lf 58827026554915)) (node (lf 14966989007) (lf 918844283200045128) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 972859992816402452) (lf 3318163) (lf 3318163))) (node (node (lf 86321931657363) (lf 704523) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 94566053576748) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 128657491050586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260715) (lf 1044931880639922198) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 1053925882802470936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 112155958018100) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638241445) (lf 6051252706886319079432) (lf 15638241445) (lf 15638241445)) (node (lf 3490135) (lf 8191210140623480274976) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 1026906486007955484) (lf 118759605272624) (lf 1237127)) (node (lf 12013854883) (lf 7822338307344378200092) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 1053944574500323386) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857454665904) (lf 7674539165976971395084) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 11068532857727317475340) (lf 954875276826345512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858317001) (lf 8043735291414593568844) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293453) (lf 909808493555695636) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279848181766) (lf 1106040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 8043735273822407524396) (lf 101717107957911) (lf 101717107957911)) (node (lf 761933) (lf 891789699885613068) (lf 761933) (lf 761933)) (node (lf 3506485) (lf 8191291199919214952470) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 126454038577176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 8053768244) (lf 1859779) (lf 1859779)) (node (lf 135805324288199) (lf 828753600028393480) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506533) (lf 828759099465662500) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109961364447366) (lf 9060679720) (lf 909831590682116158) (lf 109961364447366)) (node (lf 125355869642914) (lf 1035913683047989276) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 954875276826345536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 7453232280287582666764) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 125353386082368) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 15704342568) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 126457528238156) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 1044946174157078548) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527668744) (lf 83566373699608) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076626847213796245654) (lf 1053936878858616876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 6124949611188743929864) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506497) (lf 118759605092378) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 6715389547731715719196) (lf 2214846487) (lf 2214846487)) (node (lf 116561924391106) (lf 900819985864589366) (lf 116561924391106) (lf 116561924391106)) (node (lf 15638257865) (lf 936849886690279432) (lf 15638257865) (lf 15638257865)) (node (lf 3473779) (lf 1044957170347261988) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 83571943604235) (lf 7674755353052736733222) (lf 286731)) (node (lf 1318945) (lf 10469408796) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 12214517814) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 127557845450760) (lf 7315693645) (lf 7315693645))) (node (node (lf 774704907479523466) (lf 100059182432267) (lf 972891881472655422) (lf 774704907479523466)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1035953265466703936) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 972886380558991372) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 1053954472319729740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 837764092986343468) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 14630469718) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407))) (node (node (lf 6789122479188201341064) (lf 7527091320773662916632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244535) (lf 116553870213172) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 8781316786604770230280) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 891800691847544864) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 85764591550475) (lf 127556100014122) (lf 872488965)) (node (lf 88521290514576) (lf 85767678853148) (lf 88521290514576) (lf 88521290514576)) (node (lf 128106595147913) (lf 7527172404258653405242) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411994799) (lf 7674512144379207122956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 1105972) (lf 1044957172897398858) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 12214255656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 954873080219074632) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 828750302298767380) (lf 3514795) (lf 3514795))) (node (node (lf 116558434312338) (lf 14630838362) (lf 116558434312338) (lf 116558434312338)) (node (lf 1387172460461703188) (lf 900814489246040108) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 128658162139236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 118759605059606) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 109961363914776) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1053954470104891444) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 828750301493461000) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 7674755349754201849888) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209157) (lf 10470088732) (lf 1044939578966261808) (lf 40133852209157)) (node (lf 29139809902627) (lf 8486421093999130017820) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 119859250413626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 720652909012058124) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 981886979388424203) (lf 5435957257) (lf 5435957257)) (node (lf 96768634421388) (lf 13690830888) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724066449) (lf 1026932871938097228) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244303) (lf 7674638249566820237332) (lf 3244303) (lf 3244303))) (node (node (lf 100615985488019) (lf 6346382606463792283672) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 981879282807259180) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 936830094205911060) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 1071975468637208598) (lf 3359035) (lf 3359035))) (node (node (lf 10478164980977407000588) (lf 85765396955164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161633475) (lf 1053962166686400564) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 8191102041038283653128) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 891813892295540772) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 837764092583575563) (lf 909835988728627270) (lf 221195)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1053954470104891456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958565) (lf 101164465340428) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 918844284206678088) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 900814488306352172) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 1026937269984608340) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162395) (lf 999917874464931860) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929289) (lf 1026904284635398168) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515702) (lf 100059853537332) (lf 1515702) (lf 1515702)) (node (lf 1585318752055590944) (lf 7453115184498247565320) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3162439) (lf 7453376403172240179226) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 7822194192156302082076) (lf 4228112411) (lf 4228112411)) (node (lf 125358554317000) (lf 981884780365217846) (lf 125358554317000) (lf 125358554317000)) (node (lf 61030211084363) (lf 1071957875511640072) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408249) (lf 7674638259462424887334) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 112159246352395) (lf 1044949473899970598) (lf 548899)) (node (lf 2214830105) (lf 819740899860201500) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453641) (lf 8634103147273783115830) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 1071984263790706696) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 112159246352436) (lf 1044946177512521798) (lf 253969)) (node (lf 26940786663461) (lf 94566053412904) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 15435874368) (lf 5302214727) (lf 5302214727)) (node (lf 1007709) (lf 8191291194421656813580) (lf 1007709) (lf 1007709))) (node (node (lf 29139004497941) (lf 13691347020) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 837764094462738476) (lf 3691421747) (lf 3691421747)) (node (lf 14564360344) (lf 15435874390) (lf 14564360344) (lf 14564360344)) (node (lf 3309863) (lf 1044926383081701398) (lf 3309863) (lf 3309863))) (node (node (lf 7969822190145161576584) (lf 8412553050711841521688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356211743) (lf 8053588020) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 7674521149379438624776) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 7674638256163890004000) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 819740897712504843) (lf 936859778536783914) (lf 2483134469)) (node (lf 2617548835) (lf 1053928081825726492) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 918836584336949306) (lf 15638143177) (lf 15638143177)) (node (lf 16040927409) (lf 8781316788803793485836) (lf 16040927409) (lf 16040927409))) (node (node (lf 1695879) (lf 837769590141796363) (lf 1071975472529522768) (lf 1695879)) (node (lf 24741897609229) (lf 12482723880) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 8634058121173113978952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227913) (lf 1044923084412551188) (lf 3227913) (lf 3227913))) (node (node (lf 30238247673875) (lf 15301640203) (lf 30238247673875) (lf 30238247673875)) (node (lf 30239992635415) (lf 109962706092076) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489179290) (lf 15704457322) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244337) (lf 7453376400973216923670) (lf 3244337) (lf 3244337))) (node (node (lf 120409073901723) (lf 954846689658306584) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 981901273039798324) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 972865489569316872) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 999917875270238240) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990440) (lf 1044943977012838448) (lf 79790579942186610048679940)) (node (lf 55528357437477) (lf 954848888681562140) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 126456320278586) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7453205258689818394636) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1053944576715079738) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 14227767336) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8412697194487219961932) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 118759605043220) (lf 3178773) (lf 3178773))) (node (node (lf 819742003801809030) (lf 7822122132363240767512) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015642841239) (lf 8412697176895033917484) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054863) (lf 101166210785318) (lf 6376054863) (lf 6376054863)) (node (lf 3244351) (lf 7674566195271317061658) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 918820090991149084) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576643) (lf 15301640244) (lf 15369576643) (lf 15369576643)) (node (lf 9076870068535266394310) (lf 909801896485928968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244399) (lf 972881984123027492) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1269899) (lf 954857684640038923) (lf 127556637884486) (lf 1269899)) (node (lf 56628540153895) (lf 8634103132980131954716) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688525) (lf 981901273039798336) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147495) (lf 936825693676060684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1053952273028038728) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 981879282806980652) (lf 16040583343) (lf 16040583343)) (node (lf 1531287651155091476) (lf 8412697198885266473044) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 3293467) (lf 7010456384819777716246) (lf 3293467) (lf 3293467))) (node (node (lf 119307280507017) (lf 7527046284777389129752) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 100061329932340) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1044912088490803208) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 127557845598234) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 774704905868115996) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 7822338321638029361206) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830516477995) (lf 1044939576281907208) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 909828290939273254) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 83571943735320) (lf 1071984265803972646) (lf 1597575)) (node (lf 4362346521) (lf 100066027552796) (lf 4362346521) (lf 4362346521)) (node (lf 14564270279) (lf 12214796342) (lf 14564270279) (lf 14564270279)) (node (lf 1648378493358686254) (lf 6051198665889813790732) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647215) (lf 116553870114827) (lf 999917877820375110) (lf 647215)) (node (lf 1333091880732508196) (lf 112155286732840) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731143) (lf 918844280918343752) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 1044957168736649228) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 14227767307) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 8633913990591875072044) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1026940569861783642) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 127553415495702) (lf 3522857) (lf 3522857))) (node (node (lf 50031738740763) (lf 954846689523925016) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732412989545260630046) (lf 981894675969933364) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603345245797105700) (lf 5903651732698609958920) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490133) (lf 936849888300892192) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 918820090991050763) (lf 127558247759914) (lf 188423)) (node (lf 6644097059) (lf 7822320292945868685340) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035209) (lf 112162668904506) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908945) (lf 972859992279531532) (lf 1908945) (lf 1908945))) (node (node (lf 7600842271574581133446) (lf 918834384642424843) (lf 130857454731374) (lf 7600842271574581133446)) (node (lf 59926672416781) (lf 524328) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 126457259802696) (lf 5436448841) (lf 5436448841)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 15704342535) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 8633995055385167888428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 666609718919331852) (lf 6241869909) (lf 6241869909)) (node (lf 3375413) (lf 1044943975268007958) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539877081226) (lf 116558433779736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11880144581317376917571) (lf 14227767348) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 128108608643239) (lf 6493992579054663139336) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539297) (lf 828753601907441700) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187435657) (lf 116553870016523) (lf 1044949474571059248) (lf 110511187435657)) (node (lf 55528894341157) (lf 8634031075386093895708) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 954873077803057216) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 6493992581253686394892) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 112155286831115) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 15301640232) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 119860458373196) (lf 6107619411) (lf 6107619411)) (node (lf 3293461) (lf 972886381095862292) (lf 3293461) (lf 3293461))) (node (node (lf 13745439023113) (lf 8633778871607937433624) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 8634103141776224976940) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 118761215451216) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 909811792090578970) (lf 3350935) (lf 3350935))) (node (node (lf 86321998758028) (lf 1053928081825529884) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295867593) (lf 983092) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266164902) (lf 972874285662470152) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 1044943976207532068) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 118761215950928) (lf 80999653353768227677749252)) (node (lf 88858040197222780681601030) (lf 126454307012636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285601153036) (lf 116556286296128) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798647) (lf 8191147079233580695564) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 13422911560) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 11543150636) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761551708308) (lf 1026937271326900308) (lf 118761551708308) (lf 118761551708308)) (node (lf 3522845) (lf 828750302432985110) (lf 3522845) (lf 3522845))) (node (node (lf 119307817394325) (lf 819738698689445912) (lf 119307817394325) (lf 119307817394325)) (node (lf 11585104749883086422042) (lf 12214255668) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 6124985639985762959368) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7305649331493499338784) (lf 3162443) (lf 3162443))) (node (node (lf 14966595743) (lf 900805692213329948) (lf 14966595743) (lf 14966595743)) (node (lf 56630687948871) (lf 8486421108292781178934) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962059) (lf 1044943974328483848) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375485) (lf 127555698212902) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 972886382303821862) (lf 286725)) (node (lf 14966579351) (lf 1026906483658752028) (lf 14966579351) (lf 14966579351)) (node (lf 127007486189767) (lf 116560447045686) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742821) (lf 8191291192222633558024) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479126669) (lf 11543830572) (lf 127558248497246) (lf 112710479126669)) (node (lf 127005875298467) (lf 837764092583575592) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432077) (lf 704576) (lf 14027432077) (lf 14027432077)) (node (lf 206716307161204) (lf 127555697999884) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161207443) (lf 981896878281670732) (lf 14161207443) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 8633895976193365557292) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 128657088397396) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195173) (lf 1044923084546768918) (lf 3195173) (lf 3195173))) (node (node (lf 119307817394313) (lf 10200973336) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550815898) (lf 12482723892) (lf 12550815898) (lf 12550815898)) (node (lf 15369789635) (lf 972858892499451912) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 7674593220167616217120) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 83568655269899) (lf 122058139484202) (lf 1597587)) (node (lf 725166411895472272) (lf 900805692213428252) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912455614601) (lf 1026922976333267002) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433745) (lf 125351036878859) (lf 1044949476315889738) (lf 1433745)) (node (lf 58827831894059) (lf 918834384642424872) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 112163608428616) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 1044917586854330388) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 1026940568519524363) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 11543248940) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 14630715482) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309867) (lf 891813891356016662) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 83570937298968) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844192414) (lf 981896874993221684) (lf 105015844192414) (lf 105015844192414)) (node (lf 127558718603428) (lf 6125039683181291503624) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359067) (lf 972886381901168672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 1026906483658555403) (lf 999900284157935664) (lf 1368199)) (node (lf 15235080355) (lf 918820091662532636) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 102262635151418) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007735) (lf 1044919785340747788) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 918836583665713163) (lf 5435957261) (lf 5435957261)) (node (lf 11068532859376786243596) (lf 981896874993221672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448525) (lf 8412670172889455689804) (lf 14027448525) (lf 14027448525)) (node (lf 3326221) (lf 127553281277972) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 983051) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 8412670155297269645356) (lf 105015777091751) (lf 105015777091751)) (node (lf 761885) (lf 891789700288266252) (lf 761885) (lf 761885)) (node (lf 3522869) (lf 1044949472826228758) (lf 3522869) (lf 3522869))) (node (node (lf 18143888187405) (lf 128653061865496) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 704564) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7453232278088559411208) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539301) (lf 7305703376888051138596) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900803498022609030) (lf 1105960) (lf 118760007991358) (lf 900803498022609030)) (node (lf 15302172834) (lf 1053928081825906716) (lf 15302172834) (lf 15302172834)) (node (lf 8634004080183119200394) (lf 112155958018112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 7674593209172499939340) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 9060679744) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 983080) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1053954471044661324) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 972891878654083092) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929301) (lf 819738698689347608) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 128654404042796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376005665) (lf 630578717441228808) (lf 6376005665) (lf 6376005665)) (node (lf 3522881) (lf 999900282681540634) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 6862963500321660567580) (lf 4228128799) (lf 4228128799)) (node (lf 125358017413314) (lf 918834384642506806) (lf 125358017413314) (lf 125358017413314)) (node (lf 15638241481) (lf 118759604944904) (lf 15638241481) (lf 15638241481)) (node (lf 3506547) (lf 1071984265669754916) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 85770966892555) (lf 1044946175365038118) (lf 548875)) (node (lf 35736342749213) (lf 819740898383806492) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035941177416278150) (lf 8412697182392592056374) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 1071975467697684488) (lf 7315693613) (lf 7315693613))) (node (node (lf 918820095555379338) (lf 102258474123275) (lf 1044949475510583358) (lf 918820095555379338)) (node (lf 1035927981061849222) (lf 1026915279751708712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1053967664244621376) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 8191246158425383026700) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 112159515148364) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 7379535393577343860780) (lf 11879686289) (lf 11879686289)) (node (lf 119311307448473) (lf 1053967664244621398) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559))) (node (node (lf 7969714099905612644488) (lf 819738700836945944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244527) (lf 5771886644) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 909815090625462304) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 774704900767711243) (lf 909835981346619434) (lf 1409359877)) (node (lf 88521290481808) (lf 981870486714056732) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564335817) (lf 8633977048683239768122) (lf 14564335817) (lf 14564335817)) (node (lf 1076488969238724782) (lf 972858892767887372) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695883) (lf 425995) (lf 1071984268219891786) (lf 1695883)) (node (lf 1417261) (lf 102258876825640) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 116561655005256) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 125353386246244) (lf 116558702747794) (lf 116558702747794)) (node (lf 11363716796102272647188) (lf 8043681230626878980140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 15301804132) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 999900282413105174) (lf 3522861) (lf 3522861))) (node (node (lf 120407060603027) (lf 918817892639277080) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 112158239719476) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7305631303900850290696) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 1044946174962384928) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 10469212171) (lf 7674737344151785357360) (lf 22541666230281)) (node (lf 29140078338083) (lf 8633995046589074866204) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 8486529196882861523002) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007715) (lf 6493974566855176880140) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 981886982677020730) (lf 3288604689) (lf 3288604689)) (node (lf 11812577420) (lf 981901273039798312) (lf 11812577420) (lf 11812577420)) (node (lf 14027432081) (lf 1035940071327055948) (lf 14027432081) (lf 14027432081)) (node (lf 3260687) (lf 1044931880505704468) (lf 3260687) (lf 3260687))) (node (node (lf 6715326495144419672198) (lf 702645108243398680) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 1026915279752052780) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 936830094608564244) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 1044957169407737878) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875768844) (lf 819740897712603164) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235375299) (lf 119854821228596) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1044926382142177288) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441003) (lf 936849888569327652) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 900814492534374444) (lf 936857586492899398) (lf 352267)) (node (lf 30239321546787) (lf 8634058096983858167836) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 112158239719488) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 855760899175432204) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 918828887084269612) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1053958868151484500) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 127557845549076) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349911) (lf 10200875032) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416630936) (lf 900819985864507444) (lf 12416630936) (lf 12416630936)) (node (lf 193520355377184) (lf 7674476113383164837896) (lf 193520355377184) (lf 193520355377184)) (node (lf 3211591) (lf 7674737332057157451802) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 8043555121041219354652) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1026920777310011446) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 7305766411889671651336) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424633) (lf 972874287675736102) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401163) (lf 999917875672891430) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 8412535038512355262492) (lf 2214830097) (lf 2214830097)) (node (lf 180325276262470) (lf 125356540198966) (lf 180325276262470) (lf 180325276262470)) (node (lf 61030076833839) (lf 5534689831825006821388) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385041) (lf 112155286732811) (lf 8781560015069509140550) (lf 385041)) (node (lf 22542605918217) (lf 11543085096) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 128650914381888) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 1044949472155140108) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 981901273039798283) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 8043618180232095678508) (lf 3959857203) (lf 3959857203)) (node (lf 119311240331416) (lf 15704342614) (lf 119311240331416) (lf 119311240331416)) (node (lf 3326247) (lf 101165136429078) (lf 3326247) (lf 3326247))) (node (node (lf 7969822190145161560200) (lf 8486340027006813945880) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576148527) (lf 524340) (lf 34638576148527) (lf 34638576148527)) (node (lf 59930162520101) (lf 972859992011096072) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375445) (lf 1044931881311010848) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 837755296490422283) (lf 127556905418794) (lf 2483200005)) (node (lf 2885984291) (lf 85769960554524) (lf 2885984291) (lf 2885984291)) (node (lf 14564270217) (lf 8412634134196832010298) (lf 14564270217) (lf 14564270217)) (node (lf 1958097) (lf 675616912738271244) (lf 1958097) (lf 1958097))) (node (node (lf 1433759) (lf 100064618348598) (lf 1044957173300052048) (lf 1433759)) (node (lf 59926403964965) (lf 125351036977192) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 119860189937736) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 828752501322055700) (lf 3260681) (lf 3260681))) (node (node (lf 47830433718291) (lf 15301959780) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307581975) (lf 7822338316140471222316) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 720650715424620552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260721) (lf 7674737329858134196246) (lf 3260721) (lf 3260721))) (node (node (lf 120409073868947) (lf 8043735262827291246616) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1026937269984591924) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 8191075019440519381000) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 127557845647392) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352424) (lf 7674755358550294872112) (lf 79791760533807327459983364)) (node (lf 29139809902597) (lf 8043735265026314502172) (lf 29139809902597) (lf 29139809902597)) (node (lf 129206509478091) (lf 128655343566906) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 7674566187574735667212) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 128649974693928) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8486484170782192386124) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 127555698065428) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 8043483061248158040088) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 8634058105779951190060) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054815) (lf 101166210834470) (lf 6376054815) (lf 6376054815)) (node (lf 3277119) (lf 1044923084815204378) (lf 3277119) (lf 3277119))) (node (node (lf 720662262378037388) (lf 954848888546983964) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867587) (lf 15435874356) (lf 14295867587) (lf 14295867587)) (node (lf 9076870068535266394278) (lf 999873890375516168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1663115) (lf 981879282806915083) (lf 936859785516154954) (lf 1663115)) (node (lf 30239724199971) (lf 1026906485001322524) (lf 30239724199971) (lf 30239724199971)) (node (lf 59928551710733) (lf 1026937269984591936) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147479) (lf 999876089398771724) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 109960223457352) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 1026915279751774252) (lf 1450033) (lf 1450033)) (node (lf 14564368595) (lf 8634058127770183745620) (lf 14564368595) (lf 14564368595)) (node (lf 3391773) (lf 7305604289999667413014) (lf 3391773) (lf 3391773))) (node (node (lf 119309428007063) (lf 8412490000317058220056) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576050203) (lf 981884780365135924) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 5534689829625983565832) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 6125057710773940551712) (lf 3342663) (lf 3342663))) (node (node (lf 10805829787) (lf 94568469331996) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 918834385313693750) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 7674737322161552801800) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539321) (lf 936849888703545382) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204363) (lf 83571943833624) (lf 891809487940616234) (lf 1204363)) (node (lf 4362346513) (lf 7527109337371195686940) (lf 4362346513) (lf 4362346513)) (node (lf 15638012103) (lf 900822184887844922) (lf 15638012103) (lf 15638012103)) (node (lf 13503516619794991923246) (lf 6124985642184786214924) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 9060401204) (lf 127557845958726) (lf 81605370723245044590002182)) (node (lf 1333091880732491784) (lf 119852807651368) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449862223) (lf 8043699260418551283784) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 1071984264059142156) (lf 3195139) (lf 3195139))) (node (node (lf 83417800140907063963435012) (lf 14228217940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 102266124582956) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905995) (lf 125358956118106) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 7305703369191469744150) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 83568655597592) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 109959216431156) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345246266892324) (lf 7674539163777948139528) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3539285) (lf 118759605141536) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 954848891969896476) (lf 1071978764487606314) (lf 319495)) (node (lf 11208532131) (lf 8633977032190565351452) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906121) (lf 8634031091878768312378) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908913) (lf 1044917586317459468) (lf 1908913) (lf 1908913))) (node (node (lf 1187857) (lf 954863182198259723) (lf 1071984269562069086) (lf 1187857)) (node (lf 59926403915789) (lf 1053952271081603112) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 128656283091016) (lf 5436448785) (lf 5436448785)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 15704342539) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 918828890037256236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869901) (lf 720652914447876108) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 7674755344256643710998) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 119856968712216) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 119852807929908) (lf 1630403) (lf 1630403)) (node (lf 135805726957799) (lf 828752500516749320) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391845) (lf 7674593222366639472676) (lf 3391845) (lf 3391845)))) (node (node (node (lf 83572548509830) (lf 9060401192) (lf 999917876343980080) (lf 83572548509830)) (node (lf 88255274378863047984037892) (lf 954848890963263516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 1053952271081603136) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 7674584201973245181964) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 116557292929088) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1053968763756265512) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 8634103159368411021388) (lf 5839151171) (lf 5839151171)) (node (lf 3162391) (lf 8191246162823429537812) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 702645112806801432) (lf 18143619768329) (lf 18143619768329)) (node (lf 135801968320663) (lf 1026915281094344748) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967062686) (lf 5460866824533992112136) (lf 14967062686) (lf 14967062686)) (node (lf 3375425) (lf 127553683931162) (lf 3375425) (lf 3375425))) (node (node (lf 87971467526284) (lf 85769960357916) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369609417) (lf 7527109351664846848054) (lf 15369609417) (lf 15369609417)) (node (lf 9076870067985174806694) (lf 8191147077034557440008) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 972891879727824932) (lf 3359091) (lf 3359091)))) (node (node (node (lf 81000833945388945089052676) (lf 1053936877918584839) (lf 127557308973136) (lf 81000833945388945089052676)) (node (lf 88859811084653856798556166) (lf 1053928082765594652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285802504204) (lf 14227767360) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7986667575) (lf 1044931879968833548) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 954875276826345483) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 7527091331768779194412) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232641470535) (lf 125358553464916) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178785) (lf 7305631311597431685142) (lf 3178785) (lf 3178785))) (node (node (lf 101715094446217) (lf 83567179104280) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 918836583665713204) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913024067) (lf 6493920521460625080328) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 7674584212968361459744) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 918820090991247388) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 112162400469046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139978) (lf 7674755336560062316552) (lf 130857656139978) (lf 130857656139978)) (node (lf 3391869) (lf 1071957877524906022) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 8191246172719034187814) (lf 548869)) (node (lf 14966841503) (lf 1035913683047710748) (lf 14966841503) (lf 14966841503)) (node (lf 927851487757353094) (lf 981884780365398070) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742797) (lf 1044949471886704648) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552868493) (lf 11543085067) (lf 130857454469230) (lf 112711552868493)) (node (lf 127005875364007) (lf 918828887084204072) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 1026940568519524416) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161204) (lf 1044939576550342668) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 1026932871938015243) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 819749698234925100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 14228062292) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227941) (lf 7674584207470803320854) (lf 3227941) (lf 3227941))) (node (node (lf 119309428072601) (lf 6863008534118911098904) (lf 119309428072601) (lf 119309428072601)) (node (lf 104466155454618) (lf 109955995140148) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 8191102054232423186464) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 83571944390680) (lf 15570763818) (lf 1597603)) (node (lf 725166411895472272) (lf 918820090991345692) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128107668906183) (lf 1053944574500143162) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 7305577262904345001996) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695889) (lf 128651921014836) (lf 999917878088810570) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 1026920777309929512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 8043735289215570313288) (lf 13893198023) (lf 13893198023)) (node (lf 3416479) (lf 7305604288900155785236) (lf 3416479) (lf 3416479))) (node (node (lf 117108525703317) (lf 119855828107354) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 7527172396562072010796) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 126459138850916) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326251) (lf 909828289865531414) (lf 3326251) (lf 3326251))) (node (node (lf 102815008792731) (lf 10201071640) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844126878) (lf 1026932871938015284) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892455) (lf 720650709988802568) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 8191246169420499304480) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 1035913685262712860) (lf 127555698294832) (lf 1630343)) (node (lf 1017911383462019235) (lf 8043699236229295472668) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58829174300739) (lf 12482953274) (lf 58829174300739) (lf 58829174300739)) (node (lf 974947) (lf 6051252709085342334988) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 918836587893719098) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 1035940071326973992) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 8634031101774372962380) (lf 14027448521) (lf 14027448521)) (node (lf 3162383) (lf 828759098391920660) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 1138808) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 8634031084182186917932) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 118756652048396) (lf 6241820749) (lf 6241820749)) (node (lf 3359031) (lf 999917874599149590) (lf 3359031) (lf 3359031))) (node (node (lf 10478164982626875818004) (lf 10201530392) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161600707) (lf 1026940568519524404) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 7674593206973476683784) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359079) (lf 7674638258362913259556) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1138699) (lf 94561490010123) (lf 999903583229689918) (lf 1138699)) (node (lf 125355869642914) (lf 85769960734748) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478226456714) (lf 1026932871938015296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 135255098540210) (lf 1044926382410612748) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 1105984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 819749693805723692) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 128656551526476) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 1044949472692011028) (lf 3326231) (lf 3326231))) (node (node (lf 84122774184073) (lf 837753097467265048) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 11543707692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520355475536) (lf 6493884492663606050824) (lf 193520355475536) (lf 193520355475536)) (node (lf 3547567) (lf 127555698114586) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 774704902110019612) (lf 6375612447) (lf 6375612447)) (node (lf 125358554284226) (lf 954863182198341686) (lf 125358554284226) (lf 125358554284226)) (node (lf 128108541542600) (lf 999900281473581064) (lf 128108541542600) (lf 128108541542600)) (node (lf 3252619) (lf 101166210170918) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 9060024331) (lf 972891879862042662) (lf 286739)) (node (lf 4362346527) (lf 7527091322972686172188) (lf 4362346527) (lf 4362346527)) (node (lf 1035941177349128326) (lf 8634058111277509328950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 1044957168468213768) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 9060220980) (lf 127557845893182) (lf 918828891648401546)) (node (lf 1035927981531652230) (lf 1035922479140667432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 125352379449408) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 1044943974596919308) (lf 1007675) (lf 1007675))) (node (node (lf 29139004465171) (lf 13690830855) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318457409680) (lf 7527109346167288709164) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564360392) (lf 125352379449430) (lf 14564360392) (lf 14564360392)) (node (lf 3227943) (lf 7674593214670058078230) (lf 3227943) (lf 3227943))) (node (node (lf 7969822190145161576596) (lf 8412535036313332006936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356244511) (lf 119852807749684) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 127554086584352) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 85770967089180) (lf 936857579513495594) (lf 2483101701)) (node (lf 88521156264080) (lf 1026906483658850332) (lf 88521156264080) (lf 88521156264080)) (node (lf 15638077641) (lf 109963645616186) (lf 15638077641) (lf 15638077641)) (node (lf 1958121) (lf 8191020978444014092300) (lf 1958121) (lf 1958121))) (node (node (lf 1302663) (lf 1138740) (lf 999917878491463760) (lf 1302663)) (node (lf 26941055131685) (lf 1026922976333217832) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1053952271081717832) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 116558702772373) (lf 15301640199) (lf 116558702772373) (lf 116558702772373)) (node (lf 1387172460461588500) (lf 8633977040986658373676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489244874) (lf 128658296356966) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178801) (lf 127555698081814) (lf 3178801) (lf 3178801))) (node (node (lf 120409073885339) (lf 8412634115505134338072) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 13690830900) (lf 175926223028256) (lf 175926223028256)) (node (lf 65427854647335) (lf 7453205256490795139080) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342687) (lf 972891879459389472) (lf 3342687) (lf 3342687)))) (node (node (node (lf 40134926016521) (lf 94567328481320) (lf 972886382974910512) (lf 40134926016521)) (node (lf 55528894275619) (lf 918820093944234012) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 8634103149472806371386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 828750301761896460) (lf 1007699) (lf 1007699))) (node (node (lf 5436088337) (lf 1026922976333217803) (lf 5436088337) (lf 5436088337)) (node (lf 11611177100) (lf 1053958868151468072) (lf 11611177100) (lf 11611177100)) (node (lf 14027399313) (lf 1053954470104973388) (lf 14027399313) (lf 14027399313)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 711652314142883974) (lf 6715317487938654404632) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802102669463) (lf 94566053756972) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087639) (lf 999880489391865876) (lf 6376087639) (lf 6376087639)) (node (lf 3440955) (lf 1071984264730230806) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 837755296490520604) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758963907) (lf 14630469684) (lf 13758963907) (lf 13758963907)) (node (lf 135805726941351) (lf 8781397851398063046664) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 118759605174308) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 918828887084204043) (lf 118760544862278) (lf 614411)) (node (lf 56627600613411) (lf 981870488727535644) (lf 56627600613411) (lf 56627600613411)) (node (lf 59928820162635) (lf 13690830912) (lf 59928820162635) (lf 59928820162635)) (node (lf 958517) (lf 891789696731267084) (lf 958517) (lf 958517))) (node (node (lf 3422724115) (lf 109960223178824) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 954857684640104492) (lf 12819226791) (lf 12819226791)) (node (lf 1531287651155091538) (lf 116556286312532) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 3244315) (lf 1044957169273520148) (lf 3244315) (lf 3244315))) (node (node (lf 119307817394327) (lf 774702702281457688) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416630936) (lf 918834384642424884) (lf 12416630936) (lf 12416630936)) (node (lf 193520221159456) (lf 972854494452875272) (lf 193520221159456) (lf 193520221159456)) (node (lf 3227975) (lf 8191246166121964421146) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 12214337590) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076801099) (lf 972881982243979272) (lf 61030076801099) (lf 61030076801099)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 1105931) (lf 127557845696550) (lf 1204359)) (node (lf 4362346525) (lf 8486322014807327686684) (lf 4362346525) (lf 4362346525)) (node (lf 180324806475784) (lf 126456051843126) (lf 180324806475784) (lf 180324806475784)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385055) (lf 112159514787892) (lf 972891882009526342) (lf 385055)) (node (lf 26940786663433) (lf 4295393320) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 15704342592) (lf 7449731147) (lf 7449731147)) (node (lf 1711434936395595868) (lf 999917873928060940) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801155093) (lf 1026937269984591883) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 8412553061706957799468) (lf 3557187603) (lf 3557187603)) (node (lf 14564262040) (lf 983126) (lf 14564262040) (lf 14564262040)) (node (lf 3375401) (lf 909809593067323414) (lf 3375401) (lf 3375401))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 918844280247222324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603345246266892386) (lf 8191029983444245594120) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3391829) (lf 891813892027105312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 837755301926486044) (lf 127557308121130) (lf 1105927)) (node (lf 2886000675) (lf 10469507100) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 8486421110491804434490) (lf 15638012041) (lf 15638012041)) (node (lf 1958065) (lf 7305586270103599759372) (lf 1958065) (lf 1958065))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1071984268622544976) (lf 1695903)) (node (lf 26941055082509) (lf 128649974513704) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 8634103157169387765832) (lf 5436465229) (lf 5436465229)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449))) (node (node (lf 30238650343447) (lf 15436144742) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 8043699245025388494892) (lf 65424633159703) (lf 65424633159703)) (node (lf 999919527894007962) (lf 118756383612936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 972886381230080022) (lf 3309873) (lf 3309873))) (node (node (lf 6862900449933387776138) (lf 8634031073187070640152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 1035944469373550644) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1044923083607244808) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490145) (lf 1044957170078826528) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286634507) (lf 1044946176036126768) (lf 79791760605864921497911300)) (node (lf 55528894308389) (lf 8412670146501176623132) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410282221763) (lf 12483231802) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 1044923083875680268) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 12482723851) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 704552) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 8634058123372137234508) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 7674701299961603538964) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 8412417942723020161048) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 981879284820557868) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 111058929401898) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887))) (node (node (lf 87971467575444) (lf 85767678656540) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369609411) (lf 128650914381876) (lf 15369609411) (lf 15369609411)) (node (lf 8781695141208057757862) (lf 828759097586614280) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309935) (lf 972886382169604132) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155085) (lf 1026915279751708683) (lf 118760813297738) (lf 1155085)) (node (lf 56628540137507) (lf 125354795368476) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928820162573) (lf 1035944469373550656) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147447) (lf 127552744407052) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 13422362631) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622125) (lf 1053936877918650412) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916693) (lf 119860995244116) (lf 14295916693) (lf 14295916693)) (node (lf 3440925) (lf 8191048005539336503318) (lf 3440925) (lf 3440925))) (node (node (lf 88520954912905) (lf 8633850929201975492632) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957909034) (lf 1026920777309929524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6778806339) (lf 5682263782215928414216) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 738678302637850656) (lf 3457353) (lf 3457353))) (node (node (lf 10805829783) (lf 819740897712701468) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 972886380290555912) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 118759605190694) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 900803497418096664) (lf 108863999754282) (lf 1335435)) (node (lf 87045020344130017658339344) (lf 7822257242551085383708) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490512009) (lf 918836583665762362) (lf 13490512009) (lf 13490512009)) (node (lf 16040943847) (lf 666609713483513868) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187979) (lf 119855827861556) (lf 1044957172628963398) (lf 1187979)) (node (lf 25841543503907) (lf 8053489704) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027448523) (lf 8412634141893413404744) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 828744804740546580) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 9060679766) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 1026915279751872556) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 126458467762266) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7674638250666331865110) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 981868287690801176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 13422362676) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241507) (lf 972862191034384392) (lf 15638241507) (lf 15638241507)) (node (lf 3359063) (lf 999900283084193824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 954848888546885643) (lf 891813893100847152) (lf 581639)) (node (lf 12013838499) (lf 900805695434719260) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769480) (lf 116560715481146) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638077617) (lf 693631311247785996) (lf 15638077617) (lf 15638077617))) (node (node (lf 1140957193) (lf 1026920777309929479) (lf 1140957193) (lf 1140957193)) (node (lf 11068262641749675245580) (lf 109959216431144) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436416017) (lf 13422755912) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 7674593213570546450452) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 15704612970) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 112161729380396) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869853) (lf 101164466003980) (lf 6241869853) (lf 6241869853)) (node (lf 3424565) (lf 1044946174291296278) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 8634103130781108699160) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663171) (lf 125351037157428) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 972867688592605192) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424613) (lf 972868789983297572) (lf 3424613) (lf 3424613)))) (node (node (node (lf 900803498022609030) (lf 119852807553035) (lf 127557845778480) (lf 900803498022609030)) (node (lf 125905692565667) (lf 116558702215196) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 109959216431168) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 116553870213131) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 15435874344) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 1026932873280389196) (lf 5839151123) (lf 5839151123)) (node (lf 3211543) (lf 1044943975133790228) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 85772107743256) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 125355869110316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177917086) (lf 5682227753418909384712) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 7305703371390492999706) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 10469310492) (lf 1302559) (lf 1302559)) (node (lf 15369674953) (lf 8412553067204515938358) (lf 15369674953) (lf 15369674953)) (node (lf 15638257893) (lf 891813890416492552) (lf 15638257893) (lf 15638257893)) (node (lf 3391859) (lf 1044949473765752868) (lf 3391859) (lf 3391859)))) (node (node (node (lf 81000834017446539126980612) (lf 1053936877918584843) (lf 122060287705182) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553286) (lf 128653330300956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432139) (lf 119852807929920) (lf 14027432139) (lf 14027432139)) (node (lf 16577781943) (lf 891813890684928012) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 112159246434380) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 7822239236948668891180) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470487) (lf 1035944470581657684) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244321) (lf 7674566193072293806102) (lf 3244321) (lf 3244321))) (node (node (lf 119307280490633) (lf 900803493190074392) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752216242) (lf 981886979388424244) (lf 12752216242) (lf 12752216242)) (node (lf 7181459523) (lf 828743704423596040) (lf 7181459523) (lf 7181459523)) (node (lf 3260747) (lf 6494001599448057430048) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 954848888547082268) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 954863182332723254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973834978) (lf 972888579313844232) (lf 15973834978) (lf 15973834978)) (node (lf 3416479) (lf 8191210143922015158310) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p36616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe036919889fb13f486e478d8ed61aba363c09d0f1a1b1a351c03900de1a8c8f151fd8dda1db28fdd1130bb947e602284230b8e10328efc3b723bd46068c0809ca2c30b748b051f78eda1df63fc877c88cf01d423351f58072027436387f70d5e015c00287dea3e70c3405d5183813a460c0a0446b80ea11aa8f8c04505d202ea8f7c1eb00d647ba8b5c33522d547be07991ed866a46628f5c02b00fd1b3e04e86cf23d31eb43eb861aa3cf1acc39051e3891600e41db91e2a3cb00e48f1c41307fd1b2e04e86cb0d66015a368c6d10139144627c8510a3c300e40ae8140a3bf17c422747918d661e428eec6c701392c2e1ba8b0a8fbf458c13e47138ffe1f7c32c46c38d861c4a8edc039052a00bc02947338d661cca8ecc48509a1475e0ae80c7052e0b5c8b5430987560c228b5c03923121eb4389827b001e00148b5518980721adc3729188a303460413f47558faa1d528e6c0f303d201b41ba8335033e473437086eea2db005404e916d0d391c963d6872482a3010c0a847758eb61dd2385c70b01391b26364809ca3ab035c187519da33a087a8bbc23d22ed474e0bc8370a3a300e405f807b00aa473e35986bea39b03cc09f42a786ea0a9a8e5c53909b6153c2915159808a45628e4c1ff238f0bac1d351c580da0a9a8e1c2fb07651d363ff874ca3831f5439146c58f261d6c3624407808e12841de8406a37f1c94361c7ad0d8546f606b82c7061d022e03880d7058e022a8ddc7ed0ec126de4db8113022e296a4dbc9b70236256a8dcc2e905111a1634291b78d2e1fac3ff87fc8e331f6c38c51b5808603e40a846ab8d561e6a8acc2e922b146ce88f85688f4f1ffc3d347ed8fde1fb28d8c6cf01391e5e3ff8796a35f19bc0ac832aa35b19bc18a832aa3570c5419446a78d4e1a5a3a5c669062a0de43a588090fd21a128d4c0db02d601728d3c4b10abd469606986a4a34708f413051378cde0c5489b51a185521c7e04e916d0e3d1c763fb871ca33f08dc2d682808e1f1f9c387519d8dfe1ace3f386b2a32700f414b9192a337057410f5199807602748c18144a26f0ca489b8378a32f20243a5519581c608b28a6c66f0652453434247318e3e1cc41825193805a014a35ec7f90d79457e8af8304a1bb196434b90dd0fb9463e3fc871ea3034604387517d807a463a385c6c70fee1aea352c07101151a8e3ba809d0d4a1b4234dc70b0e261a6c35186af0ee645f28c8c6cb013945f68be80568edf1f9c3b7518f846e09f28c6c3b70a06100a8c5c0f322fd46260298003027d1cc63fc8730a30f01d424f80baa30b460c04e517fa2fe0272370c7e70dc1460e37091818fce1b2a8bfc6cd221604fa183c09d0d9e0c1c39bc6a30e6d45f600383fe8dbb1fdc36e517b807600bc063815d22f3014c8aec09d22ba1aba8bbc2ef008a0d1414451758faa1bc28b3d1670e1545ce0f4813ea2e31fdc385516f80820172376c7f90dd91dae3fb876aa2db1fe4364471181460c3a371c6e30faa1c428b5c13f00a645a636e91678fee1aba36ac7f90da943ee03a90faa2cb1a8c38947cb8ffe1f2a8b1c713013a1a8c3675161846e09ea8afc09d0e5e45763fb86c6a2b701141779159847a0a22031c04100c5455e02383bd08151fee0138260874b1fec34b41bb80e606ea1d1c3a5016a0e8a3a4c0b7074d1ab63568748a26f44dc3a551558486091433346ab8d561fca8a9c545042615a28a8c6730d05453e086818ca25b44b43a5514d8fd61cf63ff873c8d531fb435487610759452e17a83ac8f1b1a6c3c684c0a29319e41fb8506a28f081c1d3913f817215822b5c6970ad644fc3fe51458ec60eba8a1d0ff0051450610d83ae8ebb1d743a3c8090e8d44fe3ff87b2a27b085c1d75139844644e289dc20b2273049c0eb473f8e7e0ebc3548760a26f202439d51358656440634b91010e7d44ce09d833a8fc31f8432c47998fde1e62374c6ab0dd144c63ca87a590121e92897c7a5225b20243f4512b81c20c3a3cfc8090f3d44a637b91278fde1cfa892c67d02761422891c6832243159c88fc7ed0fde1ed288ec66d09aa13ba88dc02507c5446611f8384a22f010406e805ca22b010421e8062a22701d425383c508d5444605180a70ab5089e05380b7044d443e0238406a21b1dc4885c7d50dc544262dc85c30ccd441e05680b300514416335859d22071a5c3df91018fde200287fc23f0482199a87ec047094e101a87dc4a908d543e625880baa1ef03fc27550f583f6156a879c0250259060e06d80410306017202fc0db0082061421a805e845f0284057822a845308bc0518228a1e3010421d8060a1df02d411550ed8082037403050eb808210dc030422583f60892872c075077e43922aec4a1008e10641de84088ab3157405b8558a1d3010406f843100c1439e02080df0862017a872c47f093e118a863c697075a1ff43ff875e8d4f2004354873f0ffa1a9c3f590c6a1c714f434684450c0e438629090df8d2e1e9486ec8090ff5436e33486850b3243663f587bd8ffe1ef286bc68d0a7a183c86ac2c121a71a5c39587db10054346346853d088a149a867c5390a45433608481b88d1319a434446878cd219dc34350cb89c6139401450c98cd2431e343864b06514316347831907160dda861c5390d1a153c26d8520a18312ec85f46838cd21a0a85fc3f70829) (ReplayFast.packedGroup 6 0x3bcc0f88f689def07bc0f581f31ded4a560f681eb1e611e361ff878d00ad4a4e0fd80e324094a4601d85030ffe44340a2528f806200ec060928d0fee1b7435d528d838a01ea1cbc2d907560e5a945c5890bf94a2616c83ab23621d5c1cb51dd8f1a01520b5c10102d51f660fe8101036d14a629490cc8fab0bac187474f8cce43fc014858504cd13660f78335027d048614b91dd05ba08dc01c806d005a464c07586af0d621a648b8871d0daa45848be82ab0cf60ccc19a857d0fb20de4090874f09b21f521f4c5a307ca0fa421984faa50f1abc02b52858872019290fc591243d4a0e28d855a8b93128c2b043c98b92173433343c787920f1c33346cd80da0b7c1ba86cca0c7463c1554e918c7e3a42793cf2720c54a061e183e2a4ff1284204527d8faa1ea4290527ba232099293cc23323b6459e8b3827aa4ef107420452758086080c05d5273a39e01f2938d265074d49be29c87dca4db05c488b526b85da0c3a934c2e12321499e1ba81eb033d49961d49263863a0e12930c2eb040e481a87cc20721f11c1e11a82a90e0e097292fc5890c05497631080baa4b70f0c1f3525986b60d4c3335257895a103a3b4c3bb0ed143e617990f8a4ab160c30152538dae1afa928c6d5023d493e1de84ad221d493637581a0a3af00ac05f91d6a4970c541bb5249886a018a923c4a1221d491620e910ea48716fc2075241a216005291fc4a109a148f61de910ea4770cc41b55239804e0f9291bc77b0da21abc3ba8057246b001c1fe52338a060512918c17d22dd48be1de840ea45b0ab4047522b895e10328eec0c905aa0abc8ee522984c20904301521385e60e9a905d1030b3147be2d183e6a3d71e8c32c51e581e6078435f86bb0dc21bac09f819f066247861b983a0a3bf0364242808ea3bb08d401782a923ce014a8ebc07b237e0aa28e8c6970eca0eba1e1c3c30782199a8cfc05322d245ca8c6c2f307511cc616a82af046a1cc415447078e0e1c820bbc0db02ee45ba8c0c0e309a145ee07c814ea26f05748b943658822145a1afc35f0cbe0d92867c49d0c351c2e034870a8fbf00f43ef4809807a46023a5c6770e951a8e24986a28d3700fc34d480783c645ea153c06d054d0c2616c8308900b01bc8ef480385c647ba400c03f233d1ffe24a918c8ff301a48e847f783c6484a215c04708551fbe023920a8fcf078c8f047e583c6475a3f0c48d23c91f6e03491ea8fb31a3c89b40578072015a029c03900a5015601c805480b300e402c45f98d1617e22fbc68b0bed17d634585f48a4b1a3429245218d1a14822cdc66b0b35067e035819e84f700f413d407f80d201fa154c06d0551068603581a0834701ac0d143ff807e0ffa03dc06900f5112e037844a87fb00fc1fe4403807e100a200c03f08010a0601e828084fb00f413e427f807a09fa0a2c03b0289050601d8140828700ec0a1413f807604fa224c06f08911136037844c80fb01a403e408180d20202196c66f06590cae337832a865f19bc19744f38cda13ca278c66d09e10ca63378328855701b4155444f80de113a1bbc68f06ed149e34685268a471a3429147d78d1a433a1bdc68f06f50de6347837889df19b4277459d8cd616722cbc66b0b2d1666335859880bb010c02e47d58fde1f823dfc7ef0f7d1ee63ff87e48f0b1ffc3c247298ffe1ca237ac7ff0de91a7e3f3869e8e0f1f9c38346d78fce1b5a3bdc7f723b91a663fb86988ecf1fdc3bd47658ece1d923a8c7670ea11d163b387448e5b1d9c396471b8ece1c6a37dc7670df51ede3dc87b68f571ee43d547a38f721e8a3cdc7b90f351e2e3dc878a8ef31ee43bc46f98f721be21ddc7db07751f3e3ed87ce8f931f6c3e447898fb61e223bbc7db0eed1f063ed87c08d43202435047c790121f1a3adc75b0fb11ebe3ad87ae8f271d6c3c947ad8f5a1f5a384c7ad0e111c063ea87008d3b1fe434e47058ff21c1234bc8070d2d1ff640286968fcb1ff434b47e390061a5a3eec8010d2d19663f286588ed31f8c32c46a18fba19621ddc7690775005635080148d3f1a7c00a469d8d3a005234cc6990029467606380392339489e1ba81eb05be0e5a8b0c03d22c145ce079803b22e548860f09220a44b034c8b751f9894247e28dcc045237146ae33791aaa3971a348e551a9808246a2231c07508c502460388090811f01c40474289808a0a22232c07508c911a603a846885230114148428d808a0a32145c04505150a3e022828e8813011c204414d808605320aac04302a901960208064811b01c4046414f8086053a866c073219906e603981b8836f01cc0db440b808e102a206c047081943f61e290fca1e3037c878519da33a014a911c2ad04c1488603580ed037e067a90fc58f00511cae3a087db0e55487614b8308a32703248c941538086054a0b5c04303ee05ac0a6521b85b203341d58302a4330a4c18252178eae0e6a207c047081d47060fd85608de3470437847578f5a1d5a793cff3066a3c9a3c1c75b0f051bae3fb86eaa42b01a406182b7006601ea909c0eb02b204fa908c0730402481a907c25721b5483611e82648e3f051c08546cd8e3e0aaa030c04100c10276366809ca39b00f48e6442b88560182905c0e5094202ea904c4db21c5481e0729205894602ea385c70b00fd01760b3805c8db31f5436c5203855a0c12900c3ab043d)) (q (ReplayFast.packedGroup 6 0x95c8d54d77a71e1a226afcd5f1af235740e08d769abf357c6b081c31b35357e0e281bf1abd505e05780a102ae08b4a0b525380fa494c08f5437808201a403788131ad2120c6f05435902a460aa19c2e505ae37ac3198dd6a86301046f4542f80823622a16c5410ad11e3600980050f1950ae0208db6a82f010c0209416826704dc099916ca853011c020909f284f104c7075425808e010470484132135508e023804308263cdc0ae8fa4a843476c35782790ef53fae2a084ee9f7b01140208dc71f7a0a647f5538785260a546ed50b3a70e0ca2399c7330609422e057804700863d0484b83350b5a422c8c690b2a83f02cca0ec0af0ac1506e0208e08a82f3beca0b8d7f00860104a0cc1591b21505e0218efb008236aa77dcefb02ba057c74f4efb9d56056c77d541585021b8c0a25413802e04aaa08c0af014208b2a07c0430082365c19a8df0a81b406484f85ad2179502e0d781d6a813010ca03c15d02be3a92a02c81f04362362417c15d02be3a8240cc82f1031500e9b791aca80301140208e0720260a547ef53ff80a236aa9fec0450082370c7f482991f753f0e14b82951f854fee02180411e52378c0ae8f9aa7f3011c02293f78b0217629fac0470082377c14b903ea7e7006413251498cf247ac8a453f18d6a1dc420983fd000e01521cbc1e5072d4fbe16b87de8d371a6c13e475d8eba0eba9f6c6610cca091a9f5c10701fa075a9f4c31d07014f9e11993e585ca09f29f1c0d300c94f868838408a7bf12bc20453dd9f2a0a5c7c453db814e029431653d989064f5e1df8462a7ab038411553d385b6030c8c853d1a2aa0a223c0c44b0c2e1eb43c053cf8a3e068a9e6c1f305ce0e6a9e5c1e901e605129e4c03b03e246c29e3c0d503a21a921e6c3cd0ccd05960b2814ea78b0b7414053c3820a05529e0c1d325e94efe0698060a77700fc2d682fd80de17c411b82fd04fa4eec38a42fd85fa4ef6154872727771d6c30b42fd85fa4dfe9bf8616a773086c41ed1bb0d1117ee25585fb079a11922fac7e30f9e17d240cc8191042046c40e482fa77220bc08b883ca77304540898898a76f0114145801f01754ed63f587bd0b2d4ece3078478a76315d42cb53738c92192c9b953af8f161f0a9d6c5830bfd4eae307807927531f8c3c4847ca74f115424353a581120b329d1c3d300514e86306825305f60b129cfc66f26f54e767f38ff30be23ff29cdc7dd224e0ca29ccc6690a8a1a129cbd0271d0a0ac4823539580ea01cc2995393a64215a232cc6590f3613ba9c8c445218524263078908a71f1fac39e91ac90f301d443c538da6b20caa43cc60b0c0e21e492a8880a71701c400f8265059d4e2603882cca70f1f043a053858626044c195538386260caa9c0c4970d9d4dfe3d691b0a5e34bc434b537d84a24dee88091aaa583150433487fd0fba1e6c960490980ea18243068908a6f31114290537789ae13c29bac07500e64daa899c67d22654dce278937186564dbe3a2879ca6db01c403981d8a6d7138429a45b78b6e199a9b4c01f04c9242e9b2833a9213242c92a8908a6cf1a3c3dc53598e8a4d629b2c6830d5b1ab43fa53638f361fcc3435361862a44d29afc02b00aa473c3ed4e43838a06fc721535da5d613ba9adc7bd0f7219342cc53598fea1a0a9abd169027d4d56174934e857b19bc39e87b9057a0cba9a9d0c30a9e1e9c3d98568a6a301b416a91b0a69f08f414551f789260edc20191f7089d4d3601e82330d3149de1de9276a697125c1db85ad08054d262d68400a68f03cc8c1534580de12543bd534385c607cc8c85341818603346b0533f81c24cf60fc80baa67703840fd80baa6730ebc99bc75f0ec21cf43f690c8a66b42ec80b85ad21394cce86c8682a66315d42cc532f81764cb60398384a65719a4994d1b70d0d47768ee83fca64f038c06a8e2aa64b00ac238807ca64707a4079819e8f231e4426053218f6e1ff298fc5f10c314c768728e28a6370bbc144531981d603cc70b5317820e06ea98ac69d0d61460e01d9182a3cf479c8e2531385624c4611b91c4a61f168c132530d846a0acc8e2530b8b164c2633f8666a60f021c166530585aa08d415782a8a60707f40808154a5e7129c979518583c646140a153018a82159c3d992ff8f2e13ca97ec0d7011d4bee04481dca5f315cc2cc52f789aa13c297ac0fb036d4bce1e28408a5e31bec0e552ef89064bb61df83e2a5d71e6c3fe52e98a7215a2973c4e109f54a76302929ca5cb1e5c3de85970ca613ba971c54708f54b8604481af03b54b7e3f187cf0bed4b761e083e2a5b706bc96cc45b0a694b5e96484f0a5ab160c2fe52d388b614ba968c6f90ff94b3e3d98566a59b06bc29852cb8b0e00a2964c79b258f1fcc34152c58c1217da961c7eb0d054b063f684f10c921a0a95fc21b0add4af62c392bb8b0a00a2952c54525494ae6270852ea3e70c2c8f9529b8a764a6a8ddd1bb075d4ade09384faa56b046c0e552b387120eba958c18103ad4abe37b86fb0fda4ab634b86450d054aae1d28315232e0dea954c31506f54a76037806d25394a9e94f86f6a54b01ac03492a3842e0722950d1cb0f524a7e3f68682a53b15d42fb529b89ae149a94cc03d0ee61dbc8b29297a322002c13e529580de125c3bd4f6980e2035405d4ef7877a106c8874ef39de607a494a4ef39dee) (q (ReplayFast.packedGroup 6 0x510c76480af0142503ca124ec9a6023ebc02390971d9215947d24faf808a010c209900f1e8241647d788149d1750a428894450c763a2a40ac499006e07c428188151db7032414b82d70ef6460c357800300a53a2e02280431d16417c80b94471e913a2e20880b3014213442368047008a010c01b80171db6413c79b9005019207c414b82d708fe12148488e8b268a00ac35d86af00fa014c0de81570251511e281829710b95116020863b1c15510e02394431db6104c772544380823612980c047260241bca1fc41320f550a602386410c7a4274a0ed409283950960208db30aca380aa0ec0411c15502620990b0a7fb08dc3ef517d85ba45f29f9c29524f14e0615b87db239e014a9acc33107514c060208de487eb0b5c11982b70e1601fc1fa86bf0e1e09f297fc1af27d1494e29d9376a3df4d648d6516b89f2504a845c4f92115448627c81810255422e0c094129fb315847044ec9815e0284a074deb8fd61cf49c14d87808e01148024779a5fe1faa11dc23b04721a82288c0410a221de4a0f8d86905f1dc43b7910b232200240a047798ef20dc43bc851100820604a0f8e08901f15d430285988ef3104402085111d1a37922d7c5810b4916ae02280430082370c6c88deb1bae08cc0f1849b0b5a0a4c066880f27dd04ce3bc87f281eb0b5c01b86c923624fbc34e91650b5e16ac07a80f704f61a8409987e90d06209a288c82f1d921044a1f85109d933b2436c80191fb21a243f987f50f6e1d942b685670a8a4c3c0228ed70c76401a835c77d0e1941462b98596a00f031c02280431e82403c7ee815d03c600bc1198053233a1abc8b89007075a407e171916aa00f011480780431e820b5c3f2827d0662422a7d7c0431e8202bc050815702ba08b47d74fd99d921b640228019261e218c76bced7052a0a64807863f1fd93b5e7df8fdd052e18fc7e44ec9905e144475e8411287d3af6059941d217120be417941f1ddd39fe01b940903c645e22edc73d065d175e2ed865b0bad20be36c882f008e3b6431f8ec9008a3af414b886310ab1a2420ac7f10eee1052417c5110db218ec73f8855105e4fcc75b482f808a3afc0218ea1052a20bc765880f10c61a2431987f31dd21edc24d82e5100e15b2417cee5008a3afc16b80c904660a540218ea1015e3d84757882f03c61f948ed916b06621abc76b9171231a09f42d68ee89ec302bc050944090ab011475f83e10b463adc14a886310aa1a242a191209cff104431d80451d7e3ce475b82951cfd144636c85111da218ec76a45118a223d847e5c17b28213d8636c90810c7641ea288c41100863d840ab85111e5605747ce4f618db2104405980a1008e01140218041006e3d840c9880b20de3cac7fb907b1f3a078c26880c7210218c423f908320ee0b942d693809ec310447464f39803647ba76ecfc327f939fe98088588db3104402382fd0db241bc73f8ecf1d1b13e42874e7f8db2011c17e80411bbe41bc0218f25097212ec25f8411015e04340ad802d01d63a3435786b10d6e1af436a87371dba39fc79c8f6103164f540de8f6f823e13b42874f6185fa011c36c836520dd3ce602180471e4a03ac0208ddf005a056c08680451fe2028401b903f27ea0b5c18282ad011e1a9424181bd20d6047c03784ed0ef614640f4818b03a23d8276ec041008e377c01680af00fa1f6c0de81c51f2e4f5480f82b1207d3a3602080471bbe010c792815b20e601147f891db1f9620762d193f28db30bf402380430db2507c79c46d985fa207405980af008e1b642b08edc9c23168c1638262904301a4015807d0d7e1aec35986e10ef6014c138813e8db3104425f84bb05fa37144108e110a1e13b40c38157015e02840238017005a03aca0f8fa709ea3d4474686d9037a06fc0468f6f090614bc0dc46d9808a011c803802d0162047c36c86b523b6464c7ec91bd20a13d460e292529c8339047a881c31ca139060e281bf1c81384605980af1c21208640e8dc505fa104405980af008e010c28b94251e6e3b6c2ad815b25ce209c411882128471a242a086ab2239207605780a1103a503e0bc822c903b02cc057881d030238462b09424903b04346e282fd0822145ca118827104619d434487eb0fd21cf43cf881d0656195c2834e01808e010c77e815b1d5937769da86889b9f203c3bd4dcb88b617f26e2c2fd1b830104023941f1bf1363e295855e9027104428742fd85fa507ca1442fd882612e425d84bf082202cc0578043008200dc317863d05fa38046c785611c12379c6cb8ddd0a2e143c27a81570302061c2978d871b6a03ac0f188131b82384416d917e9b8302c405783310752503a409c04100d2204c2418d709b1f146c05780a1008a010c02080371b92370c6e58d8f1b9e370429582db1b8a01bc1db84490f061b440f18da52883061c1164e01882212fc25c84130c5e18f417e80b3015e01042b08e090a62368627a850e85fb02cc05780450086010401b801b0abe38246f38dcb1b2e38446ee82e50b5a38046d0806b03d21b443ad86170bd211ac17e4e018082011405980af0abe372c70885ad05ca010c6cb8037002e06e428b8181030e07746da93d903c60bf670082fd1ba950fe0c08516a87b0edc224534783d24d1a3cac4d709de1e543d291970a4606fc910821f06ef0e341bb543b8fd650e639e8328a71f) (ReplayFast.packedGroup 6 0x3f5c91d92789a87028400d808d07c606f46a14e37808e4272700c01b08fe439497383e29bef011c0218f369bbf0adc03d4d8383e204fa6a2cf610241111e31e80471ec24272090c0470242111c7c8863d1f51111e07a8047024201147c1810d0b563804057801723260b5c357871d088e06f46a28e511c8206dc7c583732625351607a85ab0242011c22381bd021a38040228f8323261adc39b82d7052e032405092030d49111e02380431dfa03ac0868e01008a3e0c8c986b10e0a1b54016811f09da01140238f83052e104400d8fa91e720f9c7bd8593046609741578f8a8243360c09084470b5603d40af8411008e01140218d7d20063cd48269193066e425a6a1c4ed023d1da6023804527ea3fc2223cd7d1b06011c31e9098866f03ac0af802d041b1ac436a8f6e8243360c2d580f502be031c05780a1008e011400b81bd038a06fc09090031d123db435281b7055a0dcc106808b1faa40bc8ed823305ba479a106c017015e06dc1b98047008a400c8268e8b23261abc38e9311205d048607a81c5037a16ac0af80c7008e02840228043006e04847868e371e7602343528483055a18f47998f1d1d1601bc2459193052e1abc35b877b0e6e08341814121802e06f405780f50b5637dc0dc81c5008e104405080450242361c7309009011a1a94241863d016602bc1648f3909ea1584297412183c603d407581bd0b5637dc0df81c502be031c0168047006e377c6a28d431d1e18f473c8e8b23261f9435786b1066e0ccc36e87e71cde01b40908d7b0ef61374223857f0ed1377e2d580f50142023473f808b008e3a84241863d1d3e3f6c818806f052a377a750c48b09063a7e023863d212539fe00b80af036e0dcc0238e8b1d6e3a7c7508e7f0916424a75bc0a109060232750ce8b015e005c0db8373008e3a7c73f8491091618bc84a4e9f80da01bc8164e8b808e0b5c16e901c9cff028435282ad03c603ac0af80c7005a011c01b877b0d9245fc357918f00a6464c13691c5203937de0df81bd02be031c02380a1008a010c01b8e411eb23bd47b8808d03c6120c7b5863d00de122c7af919305ae45726efc2dd100d1e8e28387a3258d370635e807a9b0716ac07a8411016602842688d831b1611b4023863b0c82057c0168e8f20a635d46d6d1cf2325362e05980a1082247626c1c0b30142104426885ab008e03d40228d83090a39826c1c043008e011478680eb01660284268846d02be031c0168f5109da143c8024d81816202841874d7d8aca1b626bac1c51ae935ee03682370d3935e60188d75818201f26a5c03110bb03047a845ab8b5618ec02080471bf5205631c85d68b5701040238df51bbe16ac6fb81871b5a15946e041338d0604cc20b45ab8082011c20885171bed144619a87e487eb0adc03f42778fe21a2207ace8b082202cc050801b102a03d41f184f904ee0fd420984d11dcd0fd6208801b07c613e4a1742779d16104400d80f507c613e41f288150b56144405980a10082168c13b818709a20fd46bc85651b050fd6022804308263a8475f8eb70a06217213bc3651d1503d62d58e8b002e448474f88150a22010c07a85031d4218ec75240f59d3e144440a84990b563a2c02280431aea35ec31d8ea11d7e35346a581f107ea38ac2418ee1076e18f4765806f05ae0a5c06480371db646440ab804b0ede03d4201800f04ee46621fac63b08da00ac05f83f51d96011475f80b1014200dc1878633055a3ba4172870a87eb02fc01580451d7e00dc00c829705ae0fd43858eb7055a168c1314d7b9aea126402280431dce3b04752847f090a07c47718e3100de00ac05f8d7b26963bc431c8ecd052e0b5c73f8f611d6535ee05f806f008a3b0401b876f23220b747624d75808212640218d831aea3b3c23f848503e236046ae8d89008201146bd80370c6218fc6c58d7d26961dbc9e94ecf80d201bc6ae84831b013a7e74585ab102a01042098511015e02842b294411af120562d58e8b0a2202bc0508047102a3a7c76c856528823ab2763c27b1d6b055c198836c9d3f16ac8458e8a90c70a8486248558d561a2240ace8b082214442a680b30142134423f850f09ea14bc25a877910aa249a3bcc54f124116ae0238ed10b5618ec83945ab9da2104440a80411d161de46bf80411bd23ce47e586310c7e36f42d58daa8ef3144424c8ed10822006c40a83e3090a11fc7458045008600dc74f877920f23cbc7fd8e8500de07c428180bf10c6411c76d815722d5218e0228ffb00863cbc00d83e308fe41e401b8639210e504c172934b02ae20ba3bcced10822205479c863f1dba216443186890a821de274fced10822006c40a83e3090a11b42888045008600dc74f8ebb1c463b540f8802b017e3ce475a829507ea18fc76348159da201047458511008e011402184f91afe3b3c74f8ebb0a063b547cb8eab282218fc0ab88151d8d3e5e0218e9f008235fc105815d0316208a768ce8b008e01047cb84f91afe3b3c2098ed09f2f010474585110822011402180371f2e12647d78ed11bc63ca47fa81f10a0641f479c8fcb1f9a4fec7cd802f052a031c02986af0ed61b740a187e700120044a1084029f5f14447cb80411d16104c6bf8fcb0aca36aa7cbce8b0a22011c767906d1f9615947cb4fa58cea1a0a764c6ab09dd217614a885c9d171444a148e8b2602)))) (q (q (ReplayFast.packedGroup 6 0x4d3219bc0c7082600b40758411006e50047ef805304661abc35884470dba120c3f390a507de01bc34e4271806e09b4209881d20b60b1c6c0426d83c6031c0759193052e0b5c35786b30dba45c43f383f707e64a5a106c413041a09b440e8e9484db104c022826d103a404a136c1c500d2031c0168411006e006419b805304da1b7c35e922300f509b60f180c7005a03ac3fb87e704e209b41f783f322d908360638413005a03ac02280371036083480983f11fbd206e0638413016602bc0228e651cba476c35786dd1a8a1584749420d818e1044209802d01d6071440d8821041a014a410c63d1f79206e0638411082600b4075803707e20cdc8c9880b8c7a3f1a19bc1c5066d0fc603483f08f771044209802d01d6011401b8f851f621eec72a8069017e20747be83f184660fc48ed83ef26291eee3dd881d1ef91eee0228f85005a00dc14a8233088e120c31e8fab1f2601bc1db931523250fc6119829500d202fc8ed86af0dba45c49a6814107e2025c13e44d98f2e13ba1b2c4eb0ccd01f6090836500fa140c48f407d82420d9403e80f502b6104c075810d008a010c0208827031a082c2b687bb0eca202ca0e900f11ca18f482c91930d5e1b7426c83ae901718ec75e4365882202cc050880b09a211b4090807d01ea056c20980eb021a011401b86890fe61edc1b290171c021b6c8548e9909260edc05f8dcf0ada15bc0f8854510410d96090807d0d121fcc3db84110166028440584d108da03d40ad8413021a02bc02280370db6206c973855b06ca0fbc28183f3202a3a5c6e7856c9037011402180411e723b5c42c881b0a820634105856e9017048403e8413283a03d40868411016602bc1b285030a0a42bc341855b0fe61fd497387b70eca3ce4022900f1fba0a542b685670a8a401a1b2c0f500fa056c0908413005a03ac08680430082208c344818d0fe6082c3db856d0ade35142a0854524a21b7a03ec0f502420434021804106ca01f40c6880b07e6208a405c365008203d4086807d1b6601146e48121082202cc05080371016380436d8dff1ade0edc6e7846d09a1202e0208db31afa380a03ec12100fa50746c380f501d60d940208e03091a02cc05880af014200dc11581bd101635a46f788e11b8a0cc41d083731b2202748c191750a06506c99190f5035e367a6c8c04100fa36447014dc5824201f4a0e80411c0603d40758365091a238405780a10456202c6c3803722fe36460f88dc49b0f01140208dc905ae0b946ed86331c19238602088e09ad3010405780a10456202c0228dc9006e0b8c19a81ef22fe2386068863d1bb5202e034806b1ade07446cf407d808202bc05083650456104405984d11b1635bc0de846d096a082c7ec80f5006203ac09085031a8a238436f86bd0daa01f408f80c30a820ecc2b787b70ec50d9602080f502b20d946d945ab8cba19941b342fd85fa03d4086941686cb055ca0842fd824203d4021804100320d946c880eb1b0e378c246943105fa07c42818e371bae16ac01880351ad238446de45ab8b5639440208365082203d40218d9101d6361c6f18121091a0bf40f885031bee1b7c36a8dd1286201146e1803710163ce46de82330d3a0edc6f084831ad20314a199182901701040218d9101d6202a2d5c04106ca104407a80431b2203ac6fb86df0daa3744a18801b07c60f9427685a31b7a00d42d54e519bee1b7c36a8365008203d40218d9101d610440348001286e35a42368d429c6f01040218d91008a370c16b80d128690bf61b280410242361c17e8de29bef0d9402081211b0e378c07a80431b2203ac6a282fc9ba30d940208d871bc635f46d54d8781ea010402183651b2203ac09084110db635a40188d8708fe37841db8dd10dbe37dc0f8941f1bcd374602280411b8600dc6bd8dd09bef0d9402080f50086364409080eb016602bc0a085030ac2379a6e7c03100d203ac0f18d7501821afc35d86e10d3e1dec13a813e9b0f10443b4c0b30142134236dc0b3014247621b2c121082202cc050841306ca02fc36d907d23b23a1236dc36501920484209863d0c764102223c0a100360f940478d430b260ab436d870904b90d960908413008a0d942238ff520fa476c40e8fcc888f03d4016836500a6111c31f881d1db9111e1b280f5008a3fec8c98641208d0d96090841301ea00b420880b30142011402180370d620d947fd8f2f20fa03ac268847f20f20edc6bd902686cb1ac41b2863b088e03d4090841300863ca407584110daa1af4016801b0ed20f8c405c4ed0b5716ac08f476988da120c3b48e80888f03d4090841300863ca407580451fea1ac4016803720ea0edc6bd902086cb1abc36e86b101ea00b4090810d082201140218041006e062c4058d8706ca3e747958ff71c021fdc0f180eb20ee124c1db84469b0f010407a810d0086062c40586af0dba1ac40908413005a011401b8f9b1e523fd43fb81e301d605041f783f3088f111c34e4365808203d4086804303160d926a2c1f10a060502223c2750ef504860238121088e41ca3b4c07d0b5706f411744478b56048402380f500863c940ad863b20da032c0228ff1006e111c83881f1091e18f481f876905ae464c6e786ae888f0484023863b20da153436c41218242011c2238d45209e351407a85ab008e03246fb815b1c6e361c14b82d7103a) (q (ReplayFast.packedGroup 6 0x1c2a405c66707861eee2c680288ed312a46c747058e0a1da44f0825713dd1da6128825314091c164e489d904b6272a36cc0e104591b0e10183a88d6b196c33091550d3f0ba414544478c16165a1f9c6730ae64ed434142fd8c16436a090c5730d061fac3de87130d22165a07ac5ad27c901f605980a1008a010c20880f5024201f417e83f3005a104c7888f411e921b6c31f8e3b1e4202fc14b84d10c6211b47a585ad103a3c241fa86c327cd0fce02180411b290bf6021804100fa0bf409083f3088e3d846c644478086111c7b0863b1e09111e20980431ec23bfa1f9c04300fa048407a810d008a082c1f9802d0826057c223846d0d3e077435a8f0f1e8a38e431e8d751b5a3c7a35ac043008e011431d86351c7a3c4c7a785d7038a16b4423469f888e104436d846d02be031c2098043016602bc02280371e1e3d14241863d1e7a3c7c0378493076e0b5c8c986af0ece1dec22481e70a36157c7a144478822057c0638413005a010c05980a1008a006c2688f0f1e8a0f942c985a30c7a3c1c78f82950466476c35886bd0e0a0fc412e922d1c710fce03e8043008235f46c98041008618ec6cc43f1838a377a19bc1d101190c6e26984ee84e314ec26b84ee84db1fac106c53b09ae136203ec2fd06e2048407a82fd00fa083418d826d030e011402082711afa369213ac6a90d1109c609080f505fa01f4106831b04da12340c3815701d601041388daf285601bc36c84bf03e2140c8c182d70c7a36a2138c0f502420bf403e820d063635f4136c411030e055c020801b04e20f942368275066e111c6fe8db104da03341f8426d81d601041f881e3076e124c03780b3015e010401b82d7054609b4281877d07e63812223c41102ae061c138801b04ea0cdc1f2846d01d602cc0578041006e1b6c6b584471ac10cde02280411b8e1b6c6b142758822006c1f2846d07ce13b40758045008200c413a885d1b4909d603b841100360f9423680b3015e010401b869f1b6236bc1db8275066e36a49a086b503e215846da4337808218fc6db427585ae0b946d486391b7109c60c3815701d610440228041006e006c19b806900621da46fe8dc71b62124c1db81e3038a030434f846d07c613b408f82710da61b7434c82750fed1da6208876907c2204a3cad3210add1ad601b869f006201a4075804104da35ec6d3469f806201a407581e301821a7c6ba4337830e055c0758411016602bc0228041006e0cdc36d87691ad635846b1846d088f01bc24983b703c619046b380cd05ae0a8c13685030efa35c41f9d28308910cde0c380411b620cdc1f8cdd90c7a381a19bc0411bfa124c03780451b8e055c07582d70546140ca0f8e048637083403e82fd030e055c07a80eb0242043420880b301420114020801b06360cdc1f1846309da111c6e38db103c60fcc6ec83f105ae03346b6808d03ae14ac70284990a0650d21f9c3370822006c1f280b308ca111c2c1831b041a02c402083f31ada18f48de85a4888f048425d88ff0a061b621f9c41100360cdc059807d07c613b4231831b041a0bf40c38157024203d4020844707e300c428d80eb1b62078c0e2811f0da61b743758d45034238142958d9c866f104403e831b041a0bf40c3815701ea03ac0908045008200dc2368483066e0fcc1f884471b8e36c40f181c5018235e434fc6bf0d7a1b84136814101360fbc6e74447841a01f417e81870c7a35f4a1543f1841a01f417e818700820fc21f9c04100d218f46b943378906104403e831b041a0bf40c38041066e01a41f8cd6d1afa358219bc48308da104403e831b041a0bf40c3812101ea04340578041002e0cdc6d88da91ac21234a1580d107e207c40f48db51b3614ac0ee81b887e300c402080451b4a0b5c01b870b056e20746d14337890611b4208831b041a010419b8d7d1ad90cde0f1820d02ae03d40758121008a010401b81c5018235e435e8d7d04da371c16b8dd8863711fc3b442a383c603348c1426d8dbe09b4364427181d61dec3698f6e84db0fcc0a0420d8822083436d826d041a03d4016807d05fa061c0ab8411008a09c47c48e49103a1da405f8f7508da18fc7bf8299270109c6106864104da083403e82fd030e048407a8271017e0324726427188221da423f818702ae09c401680eb006e39347ca83f1103a3de2138c02d01d6464c14b82d70d5e1adc39b830504e2395c729881d00de0edc9a68e4684e303ac016803707e20ac47bb881d1f1d09b6106812101ea055c1388d8b082202cc05084d108da00dc13680c7005a0a8c36f910b0d7a1ad46ba91db0c8239f440e8e5a8547104405980a109a211b401b826d01d602bc6a287e707de0fcc6e785611d3618fc73d4271841a048407a81570822078c063802d01d602cc0508045006e134423686db08fe09c431d8e67201a35d47a88493076e1afc35d86c10dc21a7c37587670ef61c046a287f70636112c22482a30a721e52138c06900de398a106c121082603d4016807d05fa061c0ab80450f76031c106827120260cdc029863d103a3ef219bc413008a00b40758411016602bc35786b10dba1d9c36a8d450fce350c80883ef07e611b4241855b2016146c2244271818e104c01b826d04e20cdc22391db1015111e19b803704da1044209802d01d61abc35886dd0daa1f9c6a183ef090618f482a8fc700de) (ReplayFast.packedGroup 6 0x209e883846490333674240c81919d63d641c489b50902206478391130882266c4aa8e931c72190c186830b090608ac1d48fab059e0c7401183dd0b420e14030850f219a38dc41386670692254a71cc07509560bcc7bc4955903226d42408f591c72266c1c48f0700ea11047d7831d073a0e147bc8fab032e3d047a18e37095604047de864305ea120c167824907ba0184287818d075a1d7c39e87a7065e4a6c08d811712a93ef61c4911308823a4a7d7c389222611048c683a90616190c749c5df0bca143c749499b9c723d644da881909023ebc18e8325231a0ea40aa812d014a0c2c11582cd0c8617941b593bf13353ebe2408385219a06e47a18e37004a040423580b90752120c16682cf07ba168487686670692266a7acc8191e0e01d41bf8323064a3d627d5c1b924c93e5e30287b89f270c4c26d90dc936b26d440c8ceb816e33aa7c7cc110d0e349275bcc8921863212740c31d073e0dfa71cc81914d7110473f49b5936a0e0c1c28323063a0ea41858a2d84ca0b224dac8190882065c0dc8f431c6e0c941bf8389145a29ac740868b18fa38e430289b49c7319bc34b87651a9344f452f4a6b97663adc5c54a2d8882009423584c51cfe19b40118e390d1628b47c982f504ca0b3c03b8f8f218e0eb4302875f14d61e9c94d4a2d8d1619b413282cf00ee324430287fd1a921eac94d8a2c9f1f085c9518f8f07613e4e6b682c89f230e147bec37f03fe06e240ccf7d090201d422b84531b3606d40d98f9107ba38dc117850f10313e468f9802904be0b227c7c6f50ebd3df67be801904ca120c167448189023e2e32082cc9f0b0dac0c54f838d1615d4302920a9eff0c4ca1d4f7d80ea114c6cd81b31ef747cc24182cc8beb1a2c2ba86050be93de68f993070175235e6c588d69e83028c7a04f778fd61e9c8614f75a35a0cac1898bde9edb02247b5cf6b1ed93dbe52b86829edb01d486584fb077e04940144f6b80ea0efc27c80290356076a7b0c67718153d7e03a8f59877e00a2728ce51145d3d4605b83a89e9f085c4ad4f4b8ad2447c3414f4383ea08ac7a0c1b9014e00942354f3d842e34449a98d1c9e7319a43358bd09e6f0e2c73c4f3580fa23e2799c07d11e9236603e88d891e701f44794f298cea1a12792c1ff074d3c863d392ce9e3f00940954f1d81124bec0ec810d032e0cac32b85268997132c05d4f13822e0caa783c01b1e0d3c4617a83b29d933b2434186751a213c3e0cb929a9e1b3b243444f09844202ea77fc08907ae3bfc783c0b308d53bfe03a83d708d600a405380b70356076c0ec812304593bf6345857b0ce63bd638992c29de31a3c33793609dd307f408081b89dcb1a0c3f5873d0f2e353a771d0c32262369a770d43b0d113b769538e3a9db30e2489e4ed78fd61a22768c1971c753b3e97584f09d970e943d290c31a293b16139833c9d7f046c08b895e94af176c3f549b594ae26d46794ebd89ae4a6c89884ee9d273a2c34487eb0fea1e9c3b2913d14d2430c5384e8b9a4a34c465f8d1707ee153c84d4e7f972a2f3c5058e8b178938e669184d71d2533ae1df846a936b085c9a98cea936739fc1d94953831621744a989b31d1626d24cdc18b0a2e21744cd8e3912a11ec63d287b09d6f27fc5d88e8b842e4d4a44ec4d51d152226454889d11124d8c6d34ea1a23e1a22749ca7f02363a4a74fd2c909dd3a4e68a8d331d1719d496b4e898e8a0caa740ca5b18f2340c676913d0cea39fe94f87609bd737ac3434e7b842e39e68dd86869ccb449c1954e638cd219b45dc4e6183ea02ea72ec03b2309224603e88909cb718f42d24e5385a2168c3214e5184262682726c18f086a062a724c4f326de0cba476c07d11d9391e3358e109033010c020818d1032383271dc217038d38e608d8e0c929b086c4a64e3781f604b2708c68b0c0a3842706ceb11dca15947754d4f89e2195c1954d4d8d1e4aaa6a4c11b1c1a353c6a685651a9138462ba92de9c1b19b408d92f09c0f46dc3444e038cee2dea700cbd10c0a2f5a5c1c68f0d162e0a6ffc68716f537f63458bd89bef085c3ca4def83ea08aa3c0c4970f01378e16a93ba9bc3152c9d54ddf8cd24aba366c1eb0d991d2e347874a87e303341f84dd981964fc26e8c06927a5373e01e93428d4707c4948450b81961a8a1fac6750a1500ce01983f49b8b07b49e74db98c0a4ec26d8c49b269136be175933e9b5b00c494642a785be0a9a184c0cd06112016249880490030b8440047ff807e1ffa3fcc02b0ff135ae1218d6a8ed308043b44d75806235d20b2c1f702c936a6103918c9b4f150497b47f780761fda3edc0bf0fb51ad62dd86b490f3183c43c4529840214a26d1c3bf08c9089e0b782268d3716b434d4d9f835e14ca6cec1af1b3714c46c8c6650709362e035806d2551361e2568ef69b03096c1614d7d835e20726bdc23d051135e63df85989ae3094c30692f89adf0ba41474d6d804609926b5c341051935a611e828c9acf198c2ec4d638b0616926b0c0c90d35350e332836293c345a402a478d855e486a34dc78d0d352766258855f840e157a48fc237278923fe83c90870be2409a285c4d50a1523868648a0a90bb3bec6f248598cf219d469848478cfe16042e9482780e60d6c08092bb0ccd208e705940921392086069808c903b1384298481b84024bd2409c0c50922))) (q (ReplayFast.packedGroup 6 0x1f4453583b108823c3c7ea85410d1619b40888d2d16ce181412d87dd074a449c3d2908b253645a460d411189ae1504345866d06e64acc30285f51c8e45743ee83a505c204443f687a50a424a6c24e81ed033e1bcc3d691510c354ace345866d16be18241d28e390f4a19dc94d8c1522d3065c9314fd58a821a2c3368d251a3a2d643028f1d84b61a9a787c5410d1619b43ca8bcf17b645a41d2831d0f4a3c3a764d29b032e49c41c147d18d1619b41d8844125661f442a084811d924e946968c991a4a0bd430287dd0f720e94893875f0f4a384478e4ec98762120404482cf049219b476486050d161a9a764cd1d09ae3b223e8c68b0cda110423384890fa234b46928cdf0a761f743df8fd5101d1f461b987d125814b1e08b8cea8fa30ab430285410d1619b472387dd0bea449c3f682e122a2186c3e8918f238a08d486452c18cda347467084d721c6153c68852b387622f3c5ed8f0d8a76135c7864ee3832e0e0a535d2b314d60ec42208ee2a577096c7c14ee3823634947718d16a5674484535515d8d1619b48ae52af863a0e1474081b8a557182458f529f8c0e33a294bc11513093c3e78783849f5706e47d54a6b876215240de8a6aa523182457d528d8c0e2eba7d5cfab070549e671385031c5d4996337939aa4a34dc4279523b84ae2a52916c0a7093e0c3c321522387ee488c34147c78f8e1fa2911c7f10f9216c290dc20b2565479e2b98b798ce6436a3e7c3130cf61a823cac6050c122bd2278c67316f10ec61d884f11b3a297a278c3b118fa0ec43ca84410f9e13c28a5d2cb0b49425e1c4914a91c315143dc47cf8cde34145a48d070d1618242a282170d2e1f8c3ee93990eca1d143e787ed0c8e0ecc2fb82af219113c65dd83b18f2a0ec46ce84f10cda27d45408a7f0a821a2c30486970fba425c3a287ed1e86092447051cf97b615048f344f18f2a486c08d84f10a9219b464b8b250d1618243fe879b20ab369c64244f1a4361e548e78b67042e046c69985490cda1a2c30486970ffa1bec3cd81c720aa13c290dd1cf17b5479e6fe866d15f62f6430487fd0fba45a43cd87ed063a45445ea85810cfe0c6c33351cf8a9240448e78bd9076218243368dfd0a921f743f69169063a45445ea85810cfe476e1c2852d0ccd473e3ca8afaa30b19b49ae43b1a30a34cc8c283b10f2a34b46ce8a0913e6096c302868b0cda15048985185876246146ce8a7ea36f096c7bfcf7f0d0d464e12d8313229946161d891850c0a1a2c2a08fdea30b367453b516b8a8233aa8b4c66d16f619dc2a08684a2631f8c3e0880e9da3035c32143b18f2a0ec476891211a653b463ca83b1226245a4345866d0a92181434b86fb0fba1efc08d90751da145a608d868b0a9219b45ae86090fba1e646d38d0ea2bb18143ee91270f32353a898c795076244862a4901087630ec45ec4e1184160eca1d8c3b11bfa15243368bd30c0a1f743f68dff17b50ec66fe8b950a9219b42208bd30c0a384434b87650df6366c0cb831d06fe0e242a48afb042e4a8c15883b0a23f19ec3358684a1bb11ec9d78598a19b0bd432150978cda29ec84ac6730d09424612d908b86260ca283ac25b101d0ace159880e879b0f2c1e650718bbe3d0c2eb8643108e4562836c2491e85415626981970a613b466cd8ed116452ce63028b38a09b18243038aeca0830394187503fa07e18343058b3aa07f2d6c3078cdc967318243038b38a05f434c16150218c1e01e480ec7fd0f1611ea80ac5a50bca0f8a808c11b19d51e563ca8d9b035e403e2a0854514bd290e2a085450a86290a40cc21723a11e563ca8d051b3a1e5452f88190f2a2eec63e866f0d163324303900b8d2e401e3a28765042e3f341d9831105ea3f2c1945005842e0eca801cfcd0d2d3f5612b8ae49f5f095c55d4bd785ea0b225d3c6070c0a319a5b6c6070c0a2e9a3cacd9d17ae20646ce879516d93d66052830b190702341664b6d95021a2c50589b51c7219d453449b58c0e29423cac68b136a19b440c879516da31b45c9860702361ff43cd8da719052db63458b9502363f5463747958d1619b410b879517b6046c67486070d2e1bec3a28fcd039a0c4403b900306591e567d782170d1619b45d786070d2e1ee43ca87eb09761a1c7e68323063a0c944558f5916d93f3637d8765042e0e141bf819707124a8c1d8807705ea0b324dacd9d136a2f5e6998a7f192e3ebc5ec49b58cda20646ce84410d1626d466f8bd714ea3f345274bd799be1a2c3368bd7191e3f346364bd799be1a2c3368217200a1a5c08d87650df638ec0e6819700ee0e0c166838917ad337e303860519bd4016345866d17a238045d68fcd8ffa1f8c3c587c108f63f34407500384920b3a7d7cfaf05ea3f2c7b74bd785ea0ec24dac68b103236744da8bd71fb23f7e33687fd0d0a1e6c32484ee9fb3181c3028a4897af366c0cb868b02362f5c7ea868b18ce18149604fd58c0e4b025ebc11b17ad3f361248077059d3f2e12482c8936b1a2c3368baf17a626d45e24fbd8a1e3fda7d7c11b26e63d027b7c11b26e63dba7acc0752745209e1df88269e8716042ef85a49e83085c4d94ee589d206d42984e938e861d143cd86970c9e13c271cc66f0d0933ae9b98ee489b3135426c4bd7a6e63b724dac4d50c164d724cdc3c5094e11924aac6650701254e5e88e4717ad) (q (ReplayFast.packedGroup 6 0x399629c854319b5391e25d85668beb17d41598e470aea1814334868b0fba1efc2cb4e478a724b3c54dc6751a1517d608885f507c232422fac5f50222391c54d808907c24e9416782f504920994191837f07124cdc1d64a9b85662a6c08886690d1611041f08d1d16be18241d287a521863442729c6730cea344a723c11107c229da54dc1110a720f8468e45dd8b1a19fc14285dc9017008c191880b06fe19fc1d445f5856606f42fa846708d202e405b80251f551eae33486848beb2a6c15985450cd21a2c30287fd0f56110475b84410cd2181434586970eca11b41b9913d07123b8c2fa4a9b85662a6c77f4e01877e120c23582cf017202dc675cd6d1f552e9e331837e953704442a2844107c23cf464848a984a62a6a413c10d27050ace08884e10a62065c7728d7d0566209c5d3931317b633ac540866f19321a2c45486fb253e1a5a675c66f0d1633a430387fd0df22d9c64c8a8117a301e49514ba782220f841594b238a8a28d2413c2b30222209c1f081111afa4baa57cc3e1022129ae71c87dd136b192c7324827856604441f082b3104e04446be89b513361a2c53583bf08ca127c25590711c7219cc53d4a6b822235f4505482785661a2c413895293e731bc03c8b2492a719a470348278c0e31bc3048607167e181c0888ee5104e238c2708531032e4a9c45448e38ce6338a413cf4304be209a454d2a300ee368c1df849f0956441c729858704be396a159c11111c60acc6be8a808567151415943b1a1fa175a159c1111afa0ec4270853111c60acc33788a912a633ac64c844109c214c4236819706e617d6302866f0d161f743fe85f51c8e1efc37c82e1254638ec08c8df7101e031412d930d237e01fa4a9c8a90c0a04446be83b109c214c447182b30cde1a2c4a989f304b644c24a9c11109c235f429888a90aea18141d888e3056611044a98c6d164601e412d90dc92a704442708d7d0a620ec447182b309c214c40cb8ba69153238c69642b3832e110457c88a914122f445c98e011e721a2c3ee87fd12a6085c3df86f905660722471c8e30d2a04445358f591dae1ef49d84f798af6488a7accd7d14ed29ae2a288e38762238a496c6050c1227ba472c6052555238e334868b1c0e1814424c60916bd210e334868b1c0d20e605c922c876304442708531036635f403a83b108a620e4421854510923dea454c5451411210e41c83b108a6115c08884e10a6206cc0cb8ee51afa1a2c03a88430cde22a464788e51eb122a63378075115229d44248f58915319bc34580751152181480548a9842e24b48f98029059a0c8c03b837f25460e2437c914490873ce470088a91726282434b802906463f3241cc3b1022213842988ee51afa238c34a845308ae06cc27080750a8a20e48f9802910860b242ba8a6a907301f41ed883894d7092487f867121b5238e1d884530222138429881b31dca35f4535900311c6181403a88e71f5e3de498ac31d073a0dfa471c07511c63dea801cd7d20064c52421c07510863dea98ac6690d1629dc3028e06a00f1fb43445003a00e1fd43444a6b972a29ac5054f59a3e60b241248f8294d719a422b80750d1622ac5e980290c0a0c8c80143b18222138429881971afa0ec453593131eb23262989c5450a86293a7acc4e115022e9e66f868b0cde1ff437c8e3b021a044c27d8df719d2271c25d850d197d29ae1d881111afa3d6453592f114d62e9c7d753118a1a13ea7d7c66f0d1632445f787dd0626449c7d7832894d704446be92eb14d54c0624f84ab0c8529262a18545149129ae0888d7d0d1629ac33787dd0fda1a5c803868714354bd63438c14a5e3150c2a28a269eb335f47ac866f18de28dc648854b1f5e3e0a7accd7d1eb24bae2a1854514a1447e2a18ce09eb329ac18e866f0d161ee43af837f07120eb417a82cd011a029c6d14ef58cfe202a1d8c1111afa0ec25b6c5430a8a27f21d8cb6d1e72266c3458441175e2f6c5ca8a0b17a6152c2fa86970c223d647e6865f0cc60c8c18e8ef516f6447c5ea411182220ec468252cb85f6431a959ccf70a7a33227c9c6070c0a33125a1c53916852d0626d8b4094ab14e42a28a548d5314e47c944818d521a0a1d8c3b121ca0ec408892b325963bfc2408d06a5bf444c83884ab07ae11aa240c66f0d1604441d8911319ee14e424083bf169211ac30484ab0f7241c43f591511a014b2e08892b307624b2c67b84410a721814345866f25af1ff43d590c319e14b3e302933327614b2e0888cfc9c230bd470852c189b633ba959c1111775473e30687b89eef3ddc34151698a76151c6694f1da2064ec2786c53b0a8e2e9277ac2890bb93b262a0866d1a462f645b28d330d1a183478e4111876204446918f0d1a6533ae4f992bb14e91d863df876094d7181c3028ce0822329ac1d881111dea0efc2359113095611a42629071016e02e4345866d088215048e78ceb16ce349430487fd0f563b22675c54108824574675868b0cda38e43fe86730cee1eac60b9169253533ae26b868b0cda11043048b61164a27d42bd867319d61a0c08687eb0f4e1c4c94d8327032e0e0c0eb838904164ce28aec68b16b2347c3048fd58ce638e277acef502213c3e26b91849deb150424083b11dfd120677a84809dff0efc2344ef587623bfc04487d184be0b3a290c3131de9067e8618bc48223) (ReplayFast.packedGroup 6 0x2a405583a90705383619193b1070a4ecc981819297830f5c2ef863b0d02121c5498071269123b699f9341070a4c0c1b58bc0850715643c483dd0a1e4db41418017014202bc095822d03ba121470688ed00fa045c40f4283a6da0c7499685590f1204441eb9349004604ac1b883dd063a4dc40d393c503ba4f8c011814f07ae13ac77a840b0ab20a0c9da93baa78b074411684cd090d4eee28781dd090a208c42e89aaa76b18ec31784b3090e021405d536d8ab21e2408883dd0a1e3cd487b4f21832e010c020818d03a223b403e84870a8223bc47884b51e4143de18e932d07ae4db49a490f715264ebc18e932d07ae4d2454993b127660dfc1ad8192a7670e140e990e9090d4ec60e78384a6db0c741ee83d7267e4d24011858709d6199c9b693af86920dfa9b6c31d06fe0d6c5e0c191266e01825d5d07f21063cac8378ff72086408c83b81f11bc5229e33b8673182d227e0a7835e8f131e242708d7d035e14d4449c4a91c751e261ec83e108d21e241ef855917824e045d5819722724d4c28b9341214e227c4538445112544e60939139011e076a5e0c78907be0f845d5819707092eae9c093611bfa2eac5cf84bb26da2ef45e08445275d4db62b38f210f662bcc5e6860f175b19a43dc4bab974a2e8c26d936117562eb49b6904d0cd2437a790d1cb0a9e3c825e5c68d0d162f2a9d7c5390ace1ec429253ab895215829c0cbcf0a9e2f129b9c37106be1a029b6cbab26da2e929b8d321070207e40eb536da39643445d153638c1e2eaa9b0c5430a722e929aec07307054d4e04f80a9045a4db29a4d34100524d0e0d58384a6830c8c1928028a67f01cc03881daa66f088c0ee80d303194cce3418be98cee19d45f451358cde44d2990c1d703b60354116530d8d1a1a2c69052ad8fea4ab2953c5430a722fda3c4c78922bb13846be81af1f1f14d425491bf0ac138ee1f08da295270c8c2c386668f131e241f088e391c6181c3048b3e91c72d943078ce68f13238c1f08e651a4a19bc34683df07c21f8c3c48d3319d22d9c65f844509764eca535cce91a660e9422287a51525238e71d83e107b20f7c732866f0d161f743f68a6b11c64c34495915d254e3e3a986c68b0cde0e943d287e30f12111423d807703b6065c71c86490a4d238e33787dd0fda1a5c3a288e320da432296fc54f1e42430a535c10d14d5238e4718e389c7719bc8018d230a721ff43db83e107be339c65e84bb0a7238ec2b3518b8076462a59ed2df0c0e182459e52df96c6183c67252af96aa183c66b52ab84a20ca2953c31d0bbe160433f83850cce01cc8658285253f17642ea922d895e443a8dfc20707054516086938ca12b43fc130500b84ae2a42801c68d1a453eae10581d69edb09448454f6b8cee38e2787c68d1e1d3c1e3dc8edd8ebe0eca765c2b7065d39fe2a28543149938ee2a78d149c0319dc60c4d1b8cea38e2535ca6b0c8a19449c64af98ce61eaa52bd0db0fd61954a1c47d18c9642ca1f7c3ef0fa23bfa4daca570d111f460cf8bd907de1f444da8af91c0126d608883ef0fa2067c7838089192e34cc4da82cf059a3dac17a832321fe0dfc3388389090126d604491130cca138c23580a7098a0b3c166837f049218f41c483db09ea13dc03092fb1046082c99c8c5c8fa32be40cf83ef0cde1104691845d0d1a14e4765445d96ca183469543ef833e2f640cf81111afa0fbc2708531032e3b943e88d3309c214c46be8a7f192e065c4da810d02264b9c6d1845d138a14341f249b58a8a336476e89b50ded23ce33786f70df6449c34b865106551f4603a83bf07be11944798029014e02343e883df11e60efc03a80290b0e138419186670ce234cc64b8a7f0d061fac37a854519ce2f445b24cd98a8a38ea1f7c19f022235f41ed88f308ae3b9403a83e100522f6411884e10a62065c22083ee927718341f9457794e618344f843ef992e34cc6958a7f127a24ec65e82170a8a1a243f587f10fe61fd437a87b70eca38ec95185690ade44f41d9810f023203140f9848f05b21b2434e8d150aee13741f783ba85070a0c1ce835e8567150c29c8cd2833f0acc0cf8efe94df14e42a18cd8833f067c5378bda9a1f208c65f4a6f94de346c04482b30cde067c3458e7f0c0a0b3c1248d0f226139fe73f81109a3704440cf82b31a3539fe1f08d2c9a3719bc34583e11a5a18142ba8d0f0fba2d9c12d8d789a1f14e46924b798cfe16343334a6f8222067c1598b791a1e29ba549d0c31a2d29be537866f0c0a1a2c3ee87bf101e096c12b8a9296f30acc0888b791a1f0f847004a6f8a7215145374b79822219bc0cf82b30d1611041f08d1b16ba14e430483a50f4a430c687419f8566067c77f45f580a2058a0cfc1110bea0acc8898e7f0046009c23580b9016e12ac0cf8fab01120f849d282cf0c7a092411e85d717a62f54302857516f1067e1598e7f0bea11047ac8f6d0c0a19a43458bcf074a1e940cf4f6d9eb2009c23584c50cd21a2c5e98afb25be182484a8bd49ea314e45e44e7f82220acc7838f511eda39fa7d7c31d255e03ec1c24f51822217d41598e7f07c23d447ac87950cd21a2c7bdd32916f53d6629c8bce9ea33c1c18e838503563d7a73fc5f5056639fa79ec0b91ea139fe2208e7f140714e42a28a0294d719a45354c0d8a7230322fac2b30bea3bfa75bc54317f9))))) (q (q (q (ReplayFast.packedGroup 6 0x470c569446788ce067a436c07d10d92d060d78534960f029405183a895cf04ec7954a8b85d60ea2493c67f0ba921263458d048d53135c5a0445d89ae4b02088c11108ba34ac22e81110d5214e4424915d1a3921262a0845d022233f2354c6a90d16117408888491ef634423e8c54119f91aa69f8845d8d522a2c18e892715ce1f4422e8539181e46dc5aa445d95161aa44938ae70fa20c74188811108ba19ac95687450652096c9b5941e8fa30c741888665035e4b3429a84a90fa20434700938c95cf249c35493e516c63ca48928d210a725042493cbd90d531aa4545831d224a249c573853920ea464c5ac4ae7960e249e8928f5915160c743549125124e2d5c5738af296af44943548a8b063a3b245e54927a24a4eec4938b07a24a1aa43028a8b063a0c44a0e93c50c0a1a2c494c66b2619249e89286a90d162a2c18e936d1bfd1aa65ed85750c0a1a2c545831d0cd6249c5838b4f0cfa3e3c3548b56924f2f6c9f385750c0a1a2c5458325064619ac12d8d790fba14e48928929124e29bc1ea8028a24b3e3c54547d183b6120c6d147bb8fa216622c5c58b0f752a2e89d912515164ca49fd541f9ed62c12a09c60d28214ca629c8b650cd61834994513ba24a2a2c9fd86050a721a34a0986052275504e68d8b50a78b1a3468d8f6b160144ee3359328a24b2f6454593fb0c0a14e43468bc51ef719d43d54ae78a722bc4573854f09b61a1c95087e90fe6065c3cf87b7224a15a489d896e9d93181429c868d0cd63dea5a5c2770b312b362a08acc9517504c9fd81111d92457422e93c516aa2d2c2ba8675241e2a2a9e2c1111d92457422e941327f6096c6918d0b0aea19d486d51938c1a096c9e29192a16742cc4075193a0ea464c607541da0ea2f2c9b58e38a8273b248ae8bcea82319ac12d940f8fba50263df912728030ca432a8598a7f74fec1c281970a721a349f2866b074a1e948e58d16a7f74f9c8ae8d24a57718149e250758cea19dc6034f0f8bc6145a22ec60508b93b269f3866927ea300c9dd92bb1d9218143f187c11e1e2d6483a8bce9bff19a430287e30f821ee43f58dff1ed641d458452bba77619a45a48d0525762eea9fac1af07094f9e9f393f1822234b29f3cb6727ce34ca7c7c6651f1d4f9e9f28d070a822f6c12d9130a7cb18343028b62a7c7086c8e84bcb8c1a19ac5e5932984b62f025e5cbcb26522dd213bc7c104ed4cc69988688a7a7034416d915e8a4319dc29053cf8c1a18145a353c58d064cc686c93309e270c4c789523b84b648ea9ddc5410a7233da9dac19703ad4e6e1928384a47748ec57d50d784a20bec86b4b438a822d0a7c7c1af1f1e4b3278ec68b1e391cb639687c4994f150429c8ca6a6db150429c8bb292c7094c4b1536b8d1a1a2c5aa53638d1a1a2c68c44cb84e616ca0b4c16902da075a1e6c4ab079a11aa261c4c309954c3612d939aa07f06bc9b54b39967240fa984c3c7081d3e0e3358f82a2631a2c3369130a5af0bc49e852a18cea4a82233c4a908cd4ace10d9392a563136c2a791249e43472c6688f2119e143de3fd83e2a0070d141bf4faba75614d217fc18725610bde17f82f701392f362a18541174119260538560822304445e686489e531a2c6994bcd835e36741c286650a6a0efc535c4a908c91e2633a92c922391926088878920ba19247318af714d62f345e58f2917792eae0cb8faa94d71e240888649177641748014649822219245358d24967b0c4c89a4a6b8f124174337930d167a29aa324c11121ee4acc3c4905d175619bc60192d70c921a1296bcbab18064612959c78919ed43de08890f70f1241744718f0ea55f0c4c19d50f7a1ee1e2459a868d0cde4174682844525ad43de3c48cc8a193086c1d9505d8a824aca826c677259209c259acb350c1e181c5a34b35998e182459a50039e1e2bde826936315ed3f860eb81db01aa023a790c4d721a13a061068baa9c1b16049844c038d16400a5e0d2ad0e8a0ca4328864b0d092eae95786070c122cda54cd0772106125c5d5497f8f3a1e6c3a287f3219123b632b864b1d3d2266346868b19e9222633b867318052176191837e90170c4c33b833885070bec1d64111822236740d791bf0ac2114c0e7cd910a6904462ac878907ba143c1eb82831016044418e81cf265a22441bf88ed26910446405810d0ab21e24088828307ba143c42e8e0d178121764448898839f044418e83850356073c09590f70082010c0c9480b85060f741eb8789267e202c4489341269221741bf88ed86924db2405c28307ba202c448885d8f120f7428783d711da2f02405ca990ab21e24088828307ba143c18e8e81070a202c9e28f2121ed202e3c483d7267e0c741c281ab09d60dfc1ce8e810ab204441ee889103ba43dc9a4880b090a4f8c0a7840b104621744bf4a998f120f7428783d70b460a0c2ac81110bbe18ec31e840b090e4efc9c0905d1c12426c8578fe108260a6454c4ebd8a763af29d9d0b11f6a159485c536d804613ac549481fa6820dfa141c78907ba143c141936d06da2f0400b804100860284057807d025608b442e881e97834d4c2ac878902220f741eb93412692008c2c384eb0256199c5e093710d02452c0d3823d06fe202c8c680b92763443c2eb536d850615643c4811107ba143c79a8e0d87ba0f5c476936d26920dac706536d80e6) (ReplayFast.packedGroup 6 0x15047948d171a661354304918496532eec5e2889f8a8244721e0c1690a1e168c156808f07c60f041de80a70146227c2b0852f1d15227e156808f07c60f0405380a322362ca41e18561113e2cac297834f20ba4cdc086941e96530ab404783e307822ca4595d0431f9e0abc8114b29814e028c1b88343266e1584086852f20ba507a589cfc71f8a104c6dd486d9a660a8462b4659855a238c33486890fd61fcc3db858504a251342b384bb159516166fe944d0f7105a60b491df0b0a035c047830f07c20f5c05c886d0cb12c3684f94272169196620493bf0cb121b631e858582d2477c43686430b0a4bbc24184ab0bf64f642d284e10492098487f867116ce1a0c3f887770fd61cf458991ab15f516160b4886d23be190c92a93db011e0f842c2485986d6515a2c2d1df277e16142d28261004e4f7c32cc50f10462cca2c2d1df277e19842b885850b064f7c89d852f0a1e300c4118b2b15d62ca45968ca7161a216426d866f062a1962436c1690b3e21b47b2d2ef0906023c0538e3b163318bc2ff4b13961a2c6458990c1161d139618f84e49de70114058912490db05a4779886d07c23d8e5a48f6509aa2d42436c16910da3bcc2cf8071011e029405180d5074e40641ec902528c650bc0118b0b837644e41b88f632842408c5859064a04b406404780a301aa029c27c84f51fc2158429781bb27d6199c3388c0316ce238c73287aaa0332c745b38b6111c61a3ca268af8a003051c0c64f65963a2d9c5b28afb16c20c5477ec6691df93bce31792d49baf2d642a78b5083a7511c6eb416983a6168c16385a102d24bbc6ff93011c7537fe6ff85fe9c1f1564270945289cb0c8401441a5894613420b4c1d324aa168416385a304be020c044807102d20f640d284e52196441c05886db153318b432141a5849201c42059453034a0dc428b942f0086011405880b30c5a2a620d2d45308164efc03881bd02ae049c27d81a50db6134401480b9016e0a2c1d38e0f2892075c0b78ef31ec9383e297836b02ea0bfc0c383310642065c33386711c1e4064800850b204a50eca2a83ab27b940068258df3052e4002812cc031cca41820d2d45308164efc3219437034a515a7b2d0251ff23cb47b291cd20cd515e6f49073208e41f47fd8413052e2b020d2d4370a5e4efc1b5817505fe061c19881a51c1d41868308cd0834b065ca1b8c0308164efc0388f350a16399480c8029181e0c840d28667242619c4830943b28aa0a5c9ee83ab200151566cc85031bf550ee791850320a5418668b8d15178a181c71c501995ae2b949508ad89c1f383c7a68fb720c21f9480c543785e20a2a779cde920f2409c82390691ff600e4064806f092a0b540f9943682d3074c2d182c724aa097c041808925ba05a46f1c3710a3242020b4c3e3077a446c12493bf0a1e514c297945509a2129405c80b709120a2c1d381bb287605a4779905f217640e4854909d1bc6405aa2ac50f2203208c88054538ab214d40d485610962128c321543b9ec6408c83b904320de3fdc83f908303da378a89dc4b10ac202d43165101995a32f465f8ca5173e19b42a0860717813b6e30391009cb700f476d450ba8a644ec64c41d3811201c4a2581d325de0efc71d8469016612a42708531035a00a42c3945c83a70b2432082c9061651541ec945728764efc038840b0a2e396c0e983710c7a16942c3942f051602bc1d3850a9cb713ec3308e5aa8c7138429a81d325cd518610d90458a86517a6f3cff91bce411479687e51f3d517e25d856ea8bb169483dc63d0591142e83d90771fee41948378de521063d8c17285ad03d6142aa2bd43b010601c4164830b28aa0f6409386410c7a1694330858728ae13eaa2cc02928b6516425954578816515c2a684b30a5e1de4a2dc029017608840d281d6a8af102c79a802928ae51662ac81ad0a69515e25990850176069417f5455859202241f185851cb5514e64c8c2918de325c334868f0a86181c34254438ab2510c2b054518c0e3152a27c4bb275151362a085431991512ea1d93aca8930744080818aa88f0a641498dc2a88b43149548b7aa88706a411081d6a87718dc16447798ef224aaa1bc29722bd50d66f4904728670a5c7fd54319e6a50be8658029024a13ea607cbaf18764c346744bcb987e46ac5dd426d8d122f2c1368c0ea857022424354298cca0d826a6c66f1a99509664c8c9318fa32241369150a843419482183ab1f39375e7f48fc31bad507e34487eb0e7a1e5ca0884f3235a2eeaa0ec1a90a695046623911d187d4fee07e80ff0ccd4fc605380b704594f9e27d818703b94f16030822300c53c261118f08a6e707e41d347f98a1e208c70587f91d314dae8398de920fa3a1420987f8a653422c5f04dff9d92160c3018075095618bc2d283bf0492097c30f8623051637fc2318637059a4ca40418029017606b4274853121f208140fd93eb03ae199c0919372a65322ac4a188d5261b0c5477052c1808641a47fd8f2f066a230a8dbc6810ccd464e2b08530a2bb08dc366513b8ce6324a892c043015e0e9c1af507589d214c244fc371113d3e3e72986829d93160c2ff8ec9035e366c1c182f3040e49c2764cec916ad3d6608681d49d93160c2ff8dff8c6e4e92690c38506fe069c8c64c0f9dc22eea5e5cee1179d2d5e2c186030bfe12ac9eb4b5598fa)) (q (ReplayFast.packedGroup 6 0x40540b48af907633d0c2ef83d704c208f49d88639090e3d0c130823d0bbe18dc1d84ef59dea32ee1b58eda95f349ac0888c2918fa15043478af88cb341d429893ed0051161632084868a174054935871105ea19a40b490f71b46142c96e85850416238c1d98765289a4ab22c2c11103b2077407d810d037614bc2a688e30cd21a2480c87eb1976161432c89b48a1749ac87b81110a1541d60d69074a02b02e480a526b8b0618dc2ff51cd85da17fa8c9c5832277187c2ff50f7a1ee3d0a89cc1fd029d1c4605a8710a2374f6c93551078c1e336a80ac0a7061d3c0611f82609d6307f4080814c9d47008c1304d95804e40526c2cd951d6236140ae8ea29d7b341c75e8d248eb318643ad87589b6703ac0a04d959b6636540af8f009b6705640ad8db287970f2c2314dff8b0637fa39fc73f0651398e3378e62a1af0d840ba8366a16b0bbc145507b85e618b2830cfb51c16417c7a487e5202d3b4628193469a43315c1c58c1a95f3325c5928c991926182457c4a99a20e00a426880b115312c2e27481ad0db6224e53585348db714bc2988465035a441a17fc1a90a6105a6038816916160f841ec82ff0bbe0cfc36d811123be023c30f8ed08db7177c7a1808304be0b1c80086270c4a0e1469081a7265e19fc9fc433f8cbe4fe49a042ff96160f641f0816905fe044404780a3014e0cfc2319254867f06bc270919285ff2c2c0b48ec905fe224c1f742ff82d23b240418b0b07b20f8403885cd05fe097c163833f0c861b6c2689341219623d219fc33f070a0dfc69081ab073a441c316433f864a0cfc9a042ff8b9a05a40418b0b07b20f8403885a50cc2198c32d858711ea1344164838506fe0c2c31b81a724ea0ea414582ff06c523d6059910711e350bc09281ab0216075c0b7937085ff01c41b8840b2862049c17f84f5032e06bca2c88ef80fa23d447792a111e141267958de520863fdc3f28f9c9fab12ec23e4b0b82d22c2c08892ef24a92c2e0b4808907c617345858edb8a1e4202585c36b063a4ebc1e145cd8b4641ea104c1a7073e08840a4820882d32c2c7ea85cd055a05a47a185810bbe098411e929f0cfe0dac8404b0b8b9a0ab40b487fb1e85216660182ad11c639943dc45cd82d2177c0388fd51db6477c2e683e107b2023c05080a3014e035406b8ca7285e190c011861f1c76518c58545cd9faa3b6c8ef81690b02177c7a18261004e0f8c0428859061e173242cc0270172189c88790708b9b0984013823d0b9a1d3e32e929e8b9b477c3218261047a08fc0118019277e01c43a78b790b9a216276dc1691e8601c412f8edb07b250c276dc1690bbe3d0c16380830112097c800862509a216046ff8249277e0f8c1de8823197e2e7c65e8ca5185e19a418a8329289a1a2c76d4fd582d2177c7a1850f07c213e47ea91df011e028c05380d70c86187c71d8fe104c2008c0dd8e0f25713f5628784f907b20f840b48f430106097c1638fd5200140a633f902589ca199a800c5df0c86134405c84a10bae211c1444f27983634cc6748d25088a3c9a7eacf4301061894313825f00e2145c79a945a9fa739947e98b9f1efe2fc27e9c6890fd63f4c39e932917093f4e3f587f30e7a1edc8d5945f175d303e5ed8e491a0d2cae66486071a090cfe88380b10c5905a619f8169055a477c7e983e1011e029c06b864327b6160c92a85a527b2092413084e121fe19c4156808f01ae477c03b8b2b181e32fc64c8ce905f612ec82d4c0f8d061fac394873d181e2e548d58c28981f303c17d860f05893f4e19f8169055a4bbc92a8fd501ae023c18783d70172143c15691df08124efc7e94fd5867e05a415691df0c860ab4977925527b6023c1eb93df23be4efc2878fd3904632ee6568cbd19762e7c2a0868b0c123f5465f433f8c7a0cfa7e1c38b05423062555caab15660e2c55d4f65977609c45e7433f8b3e05a41568f65067d36f630786858a8611ea19fc5a302d20ab49df8077067e0dac34283e1011e029414781d316572a845608ab3159619bc347860f1fa51a1619f836b0b4605a42878b2a83a7074c6de8fc31f750cfe19f8169055a0f8404780a3014e158495c868524aa21b64368ce919322f6c5728d250cde435a342c33f02d20ab41f0808f0146029c2b092b9014a168c342828b004606ec1568fe1227213e41b88b2a8d0b01c41ec8169055a0f8404780a109ca028c05385610d093f4e2a1944e8d0b0ab41f0808f0142168c2cf86849f8b0944607468580e21a149f690ca8d0b0ab433486670a5e19c4732925511c6300c3424b2d84a20bec15f433f8b3e05a41568071067e01147e284e5165a0d6417786671e4a0e9c1458207004614cc2754b2d82d20ab419f8fc500e20114272925504d6168c2cf850f16563f4c1a6866709a62cb47c787eb0f2e2ca47f58b558fea1d943f8871916aa2b4c63e83ab0537094414d4fd3a0923f4c15790289f8f09448d54fc5804e0f5c14580a5011d2c4e1b183c1820a199a19fc3c100e205a42cf85a3055a329c04783d723be143c2058389277e2cac79a833f0692091c333802909d250947458689197e2f6c57282fb04a22c4a745c7eb0fea1e5c3b283ad05f636ee569827115b1329e05280a3074d0f060b4850f07820f5c2d1859f277e01c459583711e6a139412380290246051c800836703a219740854b2d9a0e) (q (ReplayFast.packedGroup 6 0x3c9e2e8943687e300c41f847e782b21f9a52ac54114a900ce06180329b5b03046d64efb8cde3ce20b2c0f902c93b7617390ce824319ac0904ecb807645fa6ecc1e5251120be01d882e8fcf078c6d942bd82ba3764209910b0fce004400191dc85773b2c34882bb057a3b72765c7b90fba1d7c8938ecb07653bd633591ce9de719ac9ad4e838a7a1f72740c11b2359383e2a3911c97671bb49914a99a25246b2549d1bb0d0523c6176933a91df085c2a2856891d701cc03a8534916f0d2433348918dda1ac23fcc5cf0ccd0cfe3f58e811669088e10383a683ab19fc2ec41bba68223ba0b4c7f907c20cfc0ea81bb1e86097c12487f907b2177c0b488f511d6088c47884f9285e2244799807d1efe3bcc45b48f183b607740fa822d061a0b32111c16903aa1fe40dd85df1e86097c47a88eb067e0f642c082231de619fc8659024844706ec7a1824904462244799807d1efe22da111c7f903aa05a409381dd03b623d40dd8f4304be0f6401481ad044618943138f0884471fe40dd81d502d2049c0ee85df1e86097c47a88eb03b64c0c19f83a30446082c1249001232645647418fd31e4d23ae1b8836b024e19fc5d98a92867f07540dd8f4304be1fe41ec85df11ea0cfc47846d98c0e167e2a18f7a837723ac3fc81690db22a6400b80af1de60dc42cf8127037613845494a9983aa1fe447a816907b2383c6bf88eb219600a409281db02022a4c54c8e4f86160b3254ccf2505160d7a549d3e706e11b660ea87f911ea05a47078d7f11d60dac1d1828d25821b6247ad33f024e4d4a36cc1d502d20b340ea83d902d2383c6bf8029024a076c08381ad03ba07d4865830d0616190431b86d90d02102ca2c86670b0611a2478cf3511dd23ae0ea8ef51afe2a4c18e932d1d921fe41ec88eb11de005c0508a9891df432c478802891d71fe41ec81d51dea35fc549831d265a3b240b4830d0616190431b88f511de02bc059807d280a0dc41168e3b11d63e6472784711f3535fe2c3825f0b4923d618e932d1afe432c1cf88f5265d23be09381db03ba102c0cb81af08d2156425988ef1e112a4e0ea8f3506d63bd43fc816907b22a4c9a982cf04be4d22549c3d903aa3b241568169037a055c093933f03b60774340840b03564c0c9e28223032213d45498a990c824daa741d0fd1d051fe60ea8169059a075477d87f90c823a0c87e942a9d07190431b90708ff307540b487f91d060b3c7b193f1059a097c36c86411bfe02bc0fd942b1ebe0f5c83a846a9d071fe41b881d502d20b3c16681d500c60ab40b481bd1d053d8e0ee81d901f604aa741d3550c6e4bb428c902320ee3fdc7418de521060b7411b85f123ad34866908c988ff307543fc816905991fe60ea81691df60b3c0ab85a307ae102c87682ad037a19043fc4f0d898a4e9a77dc1d502d20b3c77a8dff059a43b4320850f04920f8c1de91009deb05a40ea8e0f8b460b3a6cac5871b2935fe01481ab07051c7e091871e97674fe48654b29869e199a160c2a105812c667868bb30a7a2e82436cefb1b5650646bf485987ee345a41cc25523551e0615783ac83ab07543c085df232620e408883e1163221644368b6690b33af44718b290cd2216476b4b298cd23bd459f47818f02044475e81d507c22ca44718e0f15ca2f6c6748c570cde09442a1937a9c1f04441f088e31d7a19a47078ef58a86381a75ec68f0d1631525b0c53925bd1e060ea8f3507c21e045948b6115ca2f6c6748c570cde094430785430d1e4dea5b0cb291c1e2d84745c44124a92d8634487eb0f0a19a430785431c0e11e434784bb185d2ca65b38b3f16c22ccc34487f10eee2ca2707cbaf1f8a2b2a5aac68d0d1e312a594d0c116a12c6627092b90a6a080470790150ac12be63078609187120e671d84ab107123b680a86428f97183c3048c6a8f030f6492a807526824fd45ab429b83f2329c11641d58536398c0ea81111e5234cc5ed8b671a0e2b9462b86090a824df20eac29b1e6605a42c183b124aa1694220807525da116c22a82490bfe188c5ed8d072776303c75e810d022e065c0ea8f09138d19669ed86428abb081c1c0429b8f020a6c7a190f704c208f400f8f011d460f5c2c08f3511d90a6e3c0855d053605a43e5865891db1d3c77a47cb8a1e417c74c82b120711e062ae85df0d121fac39e87970cb20444594878123560944569889f15ad1e0661f8541282119660888f628b3f07648e981da8abb0a6c2c183b124aa169497682491e0211fc22d86430c3e167c1c4837f04db21541368f65062a15722cfd3bb284a1a241368e8b0cb115766258271187d142e0be83708763160c58c429ba02a05a428583b10a1605a414d848701ca0c3c17482d324d6157431f911b08da167a32cc8ed1691167e28790a9213a40e485d9017076e17c42d6878085371a2414d901524d60efc23592f30882044479a911b15f20bd40b487eb0fea1cf43e587650766082c2cf824926aa19648d58c530a1e4cd232ccb8517aa2f6457d857b05424b122cfc075229606b40ec429ba02a0efc93581111e6a2be438882f50d121fac3f887f50b3e168c39e874d0f2e1c643b283ad0cb209ac7b18b2916aa0a6c5598ae315ae1a3c2a086091ef5196623580750222158483a86590052065c123831f20320e2ca228fc3161140665c28b1d156609449944af98a16) (ReplayFast.packedGroup 6 0x1f143258e88a68f19d49674d7d804a139c29a8d7d0a5d4cde2a28a28a66b0bac1c281ff01754cbe34a913aa65315145385321805206d41c153118b06009419285ff24aa0e1425581b508c54c0603a9254a5df0b2416792e981ae023296fc317021e0caa35ac6b50bfd1cb630682c50e5a1662962d0d90b354b063de92a9a8724a2632a859aa1eb14ac87a52878c161eea11cc23304720ca2942ca7704ae277a920c25713b948ce2cd8655065145163069144a40b1abc02951ef810e0b428eec4850119475e0f78db2a3a72f6c08d8d06a39f0fbc2974f1d8c0a3c728ddca5d022e28228c5c14d00460a4233dc31505420dea265c67b099545fe1c58bd70759453e04182d086c70d841b182031626053a40dc535103614ba8a2c25b0f7544ee12b87ba91e312c4478513988b6367a2aec2010ab9408e1399022a25307a40f68f4ca24b19d42a7912295d32c5c57482571509446e26d9378a207162489d510181f603fc29850f78cba50a27aec06d00d63d72867c23d06ae4c6a34dc49b0d3542b605f8056a0cb19ec1398f38a01b3f4482382931ff53ffe33685490f713ab680690930b5a42b2753ce271d5a07047534f55838a070c7aa4fd3852e399a703c02f1c0d3e9e01780549f3f0a3c145834d22a93e1e015807a9f0b03cc0a04f6581e60682781cee708263b7a76cc4a927ad38fe2dd86669c0f0a640294de78832101a6dac3b709260ffa6d3c02b00a9361624f8da286f30c641bc4d7d840206da6b5c20502a53586036806b1c7d099e2d082669a6b00941f24ce581be4a124acc959043628c25d9c08b048d295e6bd80a522dd075e99081f703ad27860809138934f036c116495582a6250e0518064926f129c1e2840e9263003400987de925724ac4d38213146d24ae10d821712bd187624e861c924300ec01e833c86730cf419c803b24812466178828e8f77246432387ba9233295c341473381921ccc02b48f98a9e4ba2355c6ab1f491486337852091cf0a1413048dd8a8a4e4a19cc339067a07bc0a048d98c4217fa46ac4610a5d096612c91aa918714fc3dc48b58cd2152c70348ab824e510a44fc5ad20e5223e16b8d60910b34a43058ce490cb07d40db46cb80721b2a3c9c5c724ed1ce6068830509821e4c39c484b805a03b40df80c70342224402a48319ad6103c9848027069a0a32414c0df0082081c902481789260edc1fe480d8832493a3bcc0ed03c206822b6c1f12465159e21c80df034908be867875e826b3fdc19a9064816746b49b78da680fb032402b40438a9a15a200dc8ab003602cc4a1892100860dc47d287eb0f2e01f447c850d0acd02c606387f7005a2782021c0b111863e943f5873d0cea011402180410626239c845938d04920434a0b88290316082c4d982f503a62192058c0b1008a010c892831d06c502ce0598043008204d40c6820b1286248433a8fa50fd61fcc3cb87b7045e1de49738567913e2462117c5691fa614e448c92e7125504d605780a100860104414822d1b0902ce00d8017021a22ac09a822f105204a44a18921016602bc2b080430cea47bc7d288d50fe635f43db87791256506c7a3853902ba15a2117c921021a011402181271096250c33a938d1f4a0c4418987f511861d941b38ed911cd04d6490810d1232369c3cd87f312423e944a14037835e255200dc94311ce04d43bc81351156006c10b8036803704d4455801b0a8a04d445580378ce21a0c3f5873d0a9a212c40b8864803719c434187f50eca0ecc3f987b70ade034401b83af05b207cc247865d0a9a1fac37a874d0ace1dec3578531032e14bc03e80b30082006c363846d08ca15b4117884b25463364089803108ee015469a8e388adb17a432e854d259a19c434187f50eca0ebc1d982d903e6123c06880370fd61bd43a68567013a1d5439e856d071623522b6c54d05b207cc1cd881723561cc49544567a54a20321b6c5430f7104d609a80b3015e24841b6856111ce0cc433886830fea1d940228043008222ac2b383af075a082c17a8de706923ffc6f887e51e61159e33886830fe61edc477884b0ada0cc43f4879f0fd61cf40ab8865102e24ac26d92a10a1207a48b985670dbe0e345d948178cb6197496688d523563f1c1248257110a517449845678d061fcc3db87e90f3e1fac3d3853909b64a8486185670a1201ac245918a86db22ac461836d0ce21a0c3f987b711de01f409a865d0086010418988f9271a20c40868817123115b63fa87650fe61edc10e856d01a20eca26fc0eb09be142213cc2790b6520c602180410a1a4adc1178831031a0c4c8a2436d924204d4338865d0086010444788b511b20c4c1b688dd0a1a4adc117914f27190db634187eb0f2e010c0208da71fa604341b64817a85a0db61058f84826b248405080af045a19c40598047008a010c020836d0cfe24dc47385611156205c414821b00fa3c0c7c38fa71b6a26cc09a83f902b60a5c0648f6513690db605080af045a02cc1b688e70ac220a410d8f9ea19f1d3481250838332472a83bc11b270520460939310901b20346c592cd1021409618a8378a0470c6419c5019a206111a800d1b322a13f4e2a08f4a9f8b15242794fc39fe23e6e2818ff882b3056c0ac8db69f331a3c18a86a09ecb00bc9a692869ec7140c15e4f3986320e2c19c4f35863a0dfa799cba70bfd)))) (q (q (ReplayFast.packedGroup 6 0x50e1b58e22809f20c470c40119c4e140c71985a703be0cc40a186e70eea1004201804f001a0044a5ad4b51d95530605a9497a92e0a2aa5fd0e91ab952f670d829926a152ee71681571c6210cc28b54b9a97238820a8c34b02a13e9e24d8491092e389c7158e29084243f2200c5030801201e1988e1f05c201b405a8289047a386c14780a31c46529c6ae88071c62126c2e38e26906338c46ae80c71c4a077c05a803910620cc46bd828f1c36387c2e385c10532389c7198e21093651e43598fa7082652e631f8e2a906338c46ae80c71c4a02dca5c8e1b0532388471186331c6652ec71385c7106152ee0ef82e7093652ec2818e2f0402385c98c806b1d9552eea238e5ca97338c4987c23d261d52dea488e26a96b0b8470f54b386620a229f9ce150a0638bc14282ef040e0ea200cd4971c3e08f470d8027003e0064a028e270a0638bc25890f9040e4fcc8e0947301cd52c62e89404a95f0b8471982d51c42525c9f954ad84060552a55c2d905ce388471980e5094a47c2a54c157027e38b40f181871c31529e8b781891c590546144802302a152961db83fea6a3520471051e98b4e387c1748e2105e238cc01d82d323d24d42a51c375034552860f7803b066a50548c891990e1e003c14054158012002ca0a549f85de16f470e53cb85021b8c9e5549d87561dec37e91b10eae0cc41a58397244e38541b98e1702ba3b2c8cd80e928f5526e0f181e5293338541ab8e24a92f1704718549585aa0abc18243c186ae055408183c0a9233bdc71653f381ca38aca4780bd01ba35740728e2b01c238649f98e1d014a52547139491051552560708e1901ba35740728e2b017a029c05182bd0a06524e2b08e2ea923009c053840ea91f122c246948d9c5224dc71353f380da05740f182dd052a4fcc403901f0662123c2488e251c5e36a4719548b82ae0574a32c14d1c29471616a82af23c247128c5c50328c905ae0f881ed03ce385470b8e1902d6462c6ae54899c56521e2108e2ca90b081c2b054839c4645dc70d4429885238b2a40c6331c6151fe02080dd017551f61b9947b837a06daa3cc06d05be4642a3bc16d1c4551d616e8e1ea8e712942b0501da64e12342478e27203a38baa38c2951c460d2c70e546f808a381c70d946d847a51ae1e18028a8d3388c1a58e14a89f04040a7542d8aca38baa0cce2d289e49228f1ce2d0822513c031518ba8ba00fc71080d1053200bc02b86af22e2462c70e82d704661a6c13d8e33066212c42558e2f1c524d140f881ed285a38528c5d45d1c42034414c802f00ae1adc39b86af0ed612248f185a7288638cc25884ab1c5e38a403788170a063854716816f231627841ab8e171c4a07aca0c54439c420a6406882db28860c128f1d1e31c5212ac30c8e32a8cf036c9938d5d28ba0a64017945ea8cb055470a5463a21e029c0304829893220a4717545f8196015aa2ec413263f357490cc05f1c591f4e15792188eb716f470e823d01a21f4c3b787ad093600fc30c85a7269e387c17793511c4a07bc70a828d0d870d2c71146198826126c3f091e30802186471485550d8638ba393c5f1260a1c9c3ad931ea8b705cc87353bd85c24ef2a2cc3451c454ff603693fca8af077c0f394538b9238ba902c27f101245c40009204a88b037ca22841100c15116172849b0b5a5154a299444a8ab0a5c7188d5d0b7a43c471545bd9c621a6c6ae8e230b7a38b2a29c5ad09361dbc38783ff002603d2a27c1891c451a6e06882e5052e104c34d4d8588fe3612a24c6311c6120a6249848d1c5238ac03a88288fbf0b5c3ef82371c3d418e0829028a03b07ec2568560812f11b404b8e2503d61da470b40978952024c04b81df20f60e9c2f483730982387c831878e8d871da470b81eb03d2389470a82ef06ae1b0a30cc00d05b60344246803f0da21b1c3ad86190a860edc69c8d3b0c0e4072a23c06d1c3d51163e9861aa8870abc70f543b82a650e6711943182ea38b2a16d3031c2d49b69368e22a85345bc0b88e228b7b062488a45b78b7a16da624c68b189150964ba89af8c1e26ba629c60d0c162cfa4b9c60b12e5305e6498c530716305aa0fcc1519220e2c628541b964a2c241c58b1ca337031c8cd4c7b98f628d408d8b9293773afc4dd4c498d1a1a3c624541985b21b2a793c0c508e2122c362807a895f12bc79385d1004e103aa0bc18906e14df6036937ca82312743bd535f817e4d7aa02c4af081d1b1636284c0a63f0b8498f53f99816153c60853f5a30620bc9f5c01107f94f767e88ffb052a37a27e9c38503fe0dfa73ece7d1fa635ca94bd3dd1b6d3afe75f9297141525269f5894893ab15042a289d4a7d7086c10989d0929325a410b89489d9b3b346c482971d814f9e6238c0b071632129e2c60f05854eee3478c2e910302ac054926307524d7243dc6050c1a2204881887a927f1a2c49f53b18d1e1a2c469512d8d0e44b486248a38a72228a466c8cd118e111446949058a8614e44824f078cd23c1a9d7c07500e2121a9d3c071059d4df616f8ecaa6f7197c33185d288fb01e423e48198a8a20629bcc4db0a453a9e2a2868f042e3c1a720ce411d4d37de2a28df69acf197c6b3526380e6498a9b8c0750c054dae03a8073269214ca9adc4f907cd4d2605680a90ac147f63ff91fd1b893a2634586070a961ee23e2cdb9259e) (q (ReplayFast.packedGroup 6 0xbbc7198d5d1c4238741e48e270d3638ac2008e2c879338c4884840e842b0854712801107520d1c71142158202385c0748215079245d430e84b1095635ac717461d842a0414081861d0b6f16dc718461d879245d410a82270202385c0f586c31c3a03a4012861d0efe4574714873521f6387c28d94a2a2bb009410a877f280a389c11381011c2e01ac15a81eb0d86387401e861d0da21e0c1db862d002217a4941844e8eff085411381011c2e1b0c70e8025020a18741e4917501d238bc3bf8d6b9c5237141ba8e1e8eff385c39a853108d51cd601e85e922ba387a30ed2451c5e1264261d4051c4d0f2610a82270202385c0f586c31c3a00f4035810502060ad404e84c3091a122c7138e29079224da261c0250206041410a81011c2e07ac03582b50d86387401e8227013a007400b8011091202ec2618e2f0e6a38ac993920701be3864710921d1ab9130e24784991c4e0f24a4493de844f005c00e8011017a006405d84a51c5508560808e1703d603a400b801d002238cc26180bd003202ec71584a10946127c7138e2f1c52147c71682150efe201470f4215803238ac2518e2f093e38a428f9175034206f410a82271c31130e719937f0202385c03582b503d61b0c70e803d279646c43d69165004a35ac71784c30b5a3b7471344c38d86387415a80110c3a17a470f891f0662130c0a94d6ba796009492b8e271c465044a188d6aa8231b0c70e85ad007a040470b806b056a07ac8d891650662247c70f53cb8936125ca46537f9c661b0c70e803d020200442d393cb0cfe054c261937f09121274a49537f8bd2169c7198e1703d601ac15a937ea48b00442b044c38202385c0f586c31c3a00f415a8e1f046e0dd492282a70556388c15685f102e238a46ae84c327fa0a547518e1aa797169c71981011c2e07ac1c486c31c3a00f40828103056a008c33385890b02387c1c3823706ea491415382ab055a17c471484c327fa098c70d825318a1130e0128017003a00442448491093611947158e270986491a922c06b056a03a4391918f22ea1b240d1849b092e146c71391131c511b0e3619244a6a3008c145531f804a52c2922c02305110ad68cf82d300460a248cf92451c660b9c15a51e38826478c6ae5245a33e0b4c01194968ff3172c3fc45638ac638ba8cfd4751c3946760f881ed03ce385470b8e1902020044a3b814e9e23009c76ec40b084f38c42138e2c965317c470f42e585ca140c2d693ca955b124424d84971c56389c71480750fdd259e0ae81e301d2000c98c947b233912be0f786b3007600644b3400983de00ec00c815d0ba2250c35786b30dba04fc00488311c6612bc713848d12cf51e470f494380320f0c02a84110826389c71885c7081517460f7803b003200040038003005e04fc70d86e70dc24d543ba85a70fc2389c2e88e3310631244173919080fb0a5c03e482f82ae08b2403c321020a2ca2401c2f30f1b00441d446cf87da184431f85d6880305bc8ca42af80da0abc8af4309905e0ff2165d165123d004600882cb1c4d02be1de92448033032c06780ae80230c2471580111c2a07dc70c8205285900461848e2b091a004470e81df1c5a100470c80cf0032140c71782070402389470b931905c60cd40358ecb02ae05746ae8435128500661848e2b0802386424680cf057a0062200c3091c5612340088e1d243207d40fd81f91aba385c7178e250196140c4014309a97e38c42178309080e389a184c3091c4a07fc70b806b040e38bc1018e150d9e38c40088e1d03be12642818e5b08010c2671884010f1a38540fb8e19018e07f470b806b040a38bc71880111c3a0a5c0088e1d05c600f40ef8631061238cca08872e8f1b52ec0088e1d1c621e3414b84008f1b004470e8e3103be407c06484008d9f07e41018e1902ba3852165c0b72921054671784991c4e1254714948721f9052e06680c9015f4c7c70c4011802200663678d5c8023006405a801102ae05447114011815e00640fb8e19018e00e41028e2f0406389400881df016a014c35b86b30e6e052c144823d1c3e386c3c694791c4212742478e330c7238aa0a5c6c3003102be00c80b5015e02a40178e1b047a0a2c144867f06aa052ca3540198d9e006215ad4591c4905062e3828a80333854a5d8141003238b20a0ce1903f238940fd8e2f03ea385c05a814105160a24a6085a7066238cc8b986e50f5a3b720a0ce1903f238940fa8e17002202dc05a80af015234e469d8243047a386c70f838706ea259c78489cf155a15140e686fb0df21a5c3b182b5150a3c4416540199aba0044063815d100e38cca60823d1c36387c01780530d5e1adc36e8737003238943c693508033077c0ff801926320502403cd5d02ba031c00881df1f4e201c4188001000652d2418c15d0022201c06381df1062014c0049356906352ec01c801103be031c403919f22f2385c17381ff1c49013e8b78d5c802352ec051804f00211b3e051804e880318fc710404fa94e388a008c1df016a35747188011269e0a3c70d94bd1c3e0cc414c94711c6601b41708e211c2a388c1a2863f106238ac70c948f019607d498c8eca802338c46ae803903be169c2e085c71c66389c24d80111c2a080c0fe81f71c4a385c70c82e700d6031c36740119c62170471985c71c4e126c6ae8143002238bc10381fb009d) (ReplayFast.packedGroup 6 0x3892113c23b1c420e1c71382271c6616b4153803d1c2a07c428182b501d21024a0a91988a0b08ec71083871c4e089c71985ad054e00449ac42a7870e389c01e8e1501d20bac70f8e25066a0a9c2b64227a88e08ec71082ed044e00f470a81f1070e389c28182b501d24664198833510063892235c157249238b2214c5ad28aa03d211dc14b0347511c01e8e15056a07c471183871c4e140c07491831d6a466207ad2991262100a026c04d047638cc07a8e1d007a38540f4806b070e389c15a80e9002e007400882ed044e068c05d947f01c203946ae8e191c5605742468ed11d9638bc19886ce834708ec719803d1c2a07a403583871c4e00ec15a8489095612c425286d11c5238bc7158775076e140c8f183fc809b00f470a80f51c3a068c19a8e2506623884026878c8347388402680f51c3a0e1c713803d1c2a005c00e8011034638942148489091a20a405d93271aba1f9470c44299c42052c11d8e33007a38540f4806b070e389c15a80e9002246642818e2f05cb12c42b041a3809a052c07a8e1d08d60e1c713803d1c2a005c00e80110912123405d8e2b01be4c9c6ae85111c3101360a5823b1c6603d470e803d1c2a07a41c38e27056a03a400880b905e6389470f833506ea013421481a30932146c2b1423b81ea387401e8e1503d20e1c71382b50b5a126c11d82e51c42052c2de85051aba0cd43718e2485cb08ec05c83871c4e03d470e803d1c2a07a4074801105d6387c712823706ea0cd417288011c5e1c343769283034508ee1c38e2701ea38742d6803d1c2a03a400b801d002208ec28a80bd0032102405d8e2b066a128c24f8e251c5e38a48f091fc8a2b00f470a80f51c3a141419a8e2504761e32282c3871c4e126c01e8e1503d20ad4035803b0da21dd48d8916501ea38742d680e91d9620241409455002638841ff841100a243b46ae423b870e389c24d80f51c3a16b401e81971c2a07a4035803b056a03a469c8d3b06620c8408584d3081246c43688ecb233220248b287750a0a51541408013046608ec1ff871700a20a72204c3871c4e00f470a80e9002e007400880bd003202ec71584a3093e38bc3518e2881eb008c20480f502961a7c71040f5832e102428a80230b6e0bbc1748e1f1c4a388407a84288b6f10249a84515870e389c01e8017003a008c0088489093612647198e2f05e20a4405d8321021613a488844098046102417784c3a8b20a22204ce31081200640a594b88813389471885bb0b8210241c38e271c66126c01e8e1503d201ac15a80e9004a005c00e80231d96055c71684c31c4246e481490cb08661452261ce251c62170471985bb08120e1c713849b08d7387c214c03d1c2a01ac0f480e9056a3b2c0ab803b0d921bb49338375037a37641148e1888130e1c7138e33093600f470a81e900d600ec15a80e9004a008c0088331042a38840a582890d9202e470f86ed06ea068c28d85ff08d638a46e28562870f10246ae85b70b4e130c01e8e15056a009400b801d0852387419a8e25070e024c0f881e3026e38bc70c84ad1b5e387c7108237052e09f48b886af0d850e1e01e8e15098610a470e83351c4a10246ae83870b6e169c19882b500220ea4371c2eb1c42387c0a5829727f910a62db85c71c611026214802528c50e1e2618331007a38541c38e2b0922123c7198e2f08123874367c3351b5238921c3c02509120e1a30ec03d1c2a005c00e801124c2039471291f1066a38722dbc0251db9130e0128e2d0986106c20544c3898612b4717803d1c2a12240f884a11c56006407482b5094e38a40378e2d1d96055c202851689870094213910e88571e4c718440989224c7c71943c98792015a200c29700fa0f26002827a870f521c88742a78dc6247a10ac2e9004652ca07ac3310519013637987570e4a1bbc3878237066a0a9c13d82fb244d00f6012804d1c6603d42618e23286208540268e3305e2387401e8e1f014a0bb4710838722c20cc40088152870f0a5ca148d5c807b08540268e3305e2387401e81011c2e0bcc7128e1f06ea08dc1768e210296100405c806b056a03a4012870d0e1e463c37691910556068c24985e9081103d60268e33020a040c2db404d880208540808e1700d6041408182b507923884174842b009a38c407a91091c4d03d670e803d09361b2400c86cf1c550136215870d042a0f2471082e91c3a00f40808e1705d6389470f8375046e040c1c3840100d60ad49e586c90c3a389c2d680f524da388c6ae80c7009a38640b689948c3b085405c8025081d10ae0808e17042a0f2471082eb1c4a387c1ba82e91c3a08dc20080b9056a03a4012918f0dda0aac0d185e90be2102628d846b1c510f261e48e1d0046040c0828e311c460d2c14685c51c7d0f2610a80a507920a5ca2a8d5d1c4e10ac71843c98296100410a80b9056a00941e48e2f093a18746ae85bd1c4e1cd42d3842908111cd60a593fd1c3d16f62de94451c551b0e02c8411221d0f261e48491093638ac4068e26879300f40a58401042a040470b806b020a040c15a8025236245941e4461d8802040470b806b056a085405c80250022187471385ad10120cc4a1d461d881e443c2d3841123e90f2605c8e1f046e03d41e48e268803085405c80a50202385c0828103004a005c00e801103da07840f58e2f1c32389487c92191b5e))) (q (ReplayFast.packedGroup 6 0x38540b7814c80930b6c1db849300de052ca0c8d5d0072005c00891910ede01243ff816b0805012616d814b2832357401c92950d5e005c00885a7269e386c7038157232a386410a948a803338c415194191aba0124713848d0032169c2e08e3305b60ad416582991c361d6c30d42cb829650646ae82a7000e00bc3f08e1b0ee6168c11e87372406098a15ad4191aba1abc3b586188033012471382a305ea50646ae8011269e386c0178299054e1adc39b9443051600649db40498b8e0122151c2a31c410abe0ba8e18854f104ca2f42a38c7a38c2119c295046600bca2f825d0e121ada137d155051505aea34918a80330bd471984b11c5e00fc00c8489047a386c70f82d5055e02e4008816b047707c40f9949880933c440a040099c4608ec71082e905be01b410a949b018e0cc402280110696002470a8e2b009239749be931900e648443f7927880930394174801109122ab48f880491c6508ee16f806d2936031c0228039002e004417a823b0532388c7188e1b293a08f42448f5f0f2638a42498e2684770854a4d83311c42052c00b801128b238941d5826f0476388c1a5834d06823854a37896726ad09be7128e1f00e6385c9f4837510a508ee10a949b0662052c00b8373063a0e5c3a987570d664624a37835d1c2908560ae9468834735bc0708e1901ca38ac0bace2300130cc41a58345069a0d0470a80091c4905460a78e14828b05d40a740f5885a134204bc2e90985013e0f39344809b00f40a84049802e007c01080751c5238c42498e270b7e108c9f0403d802212242b04017870e389c0268e17002e12642498e2f0ed238a200bc04d1c2e00f470a82b501d2005c00e8011034638bc024804f01ea38cca2384b10176025c71593272422037c70c8e211aba05741514097812e051470c40978476013c07a8e33288e068c717821500920a9c70e83871c4e00f470a803b056a005c00e921911e251746ae8e21246e025c3b9877522ca1ae4200813700b1025e1c38e27054e3874a2e801d002e03d471981a31c5e23c4710823b2432357444785a7007a385415a803b0092013c10a9447246e12c40268e17004a205c1fe8e29002614ac04b8462847703d471982a71c3a068c7178017003a051470c921911e2357414b8e20828b013ca2381a31c5e085402483871c4e00f470a82b501d2078c15e918308d6357207ac1a31c5e013c10a8049009a385c1c38e27007a385415a80e9002e007400880f51c42484471581451c32078c15e8d5d28fe0374254916f1c52055c0379182828b013c0d18e2f002e013470b80f51c4248447158049054e387415a83871c4e16b400e933b28ba12a46d88e290ee61eb4594861681eb0e1c71382a71c3a16b40d18e2f009e0854024803d1c2a0ad400b801d28aa03d40f18e1924324a4c6ae869b1c55013e02482a71c3a0e1c713803d1c2a0ad40278145047638cc2d694a11c4a0bac7108e1f28aa527c8be8e2b0e2a1dd49a5931c828b02e402482a71c3a068c71783871c4e00f470a80e9012600640a58e2b1c42187417681451c66387c37285ad059508ee02482a71c3a00f470a82b501d20bcc7128e1f03de0cd48ff404f80920a9c70e81a31c5e013470b803d1c2a0ad4074852b1c5201bc027823b1c660bcc71281ef23d908ee0268e17034638bc2958e290a3601241538e1d070e389c2d68b2923ed013e05c8049034638bc01e8e1501d2024c00c814b1c56388430e82ed028a38cc70f86df0efa1022024c2a71c3a068c71783871c4e00440248019029608547158e2101721874176855b1c66387c2d6891f20d61022024c3871c4e00f470a82a71c3a068c717804d1c2e03a400b801d0092078c09e8e19243208ec6ae82271c6638a42d683b7009e4a4c715869b0fc238843b8933b22164fc4a548e22809f02e48e04049854e38741c38e270092389402782eb05e6388470f8e3300da08dc2d6945527dd013e027833100921e34712404f809238940d18e2f002e0074008804f1c6651cc11d90f9290250640734049870e389c01e8e151c5a0a9c70e803b056a03a419a944723221b2476586b30e1e055c28883f707f238c402483c90a0901260ab82a71c3a00f470a803b01d209bc34e804924923572288c03d1c2a0ad40748ecb02ae00ec8c8870f0ede0a9c70e83871c4e202414080131c620ffc0288505a22a3572027c04f054e38740d18e2f009a385c1c38e27007a385401d82b501d2005c2d6850523223b2c404876f0e1e055ca2a82811c42004c90883ff1c56104c88b8d5c8a0b068c717804d1c2e005c00e801100de38a4254852b222202ea027c1a31c5e013470b80110172013c0378d8f1c51013e2828e21014a0a9c70e803d1c2a00ec15a80e923223b2c38781571c3e458414b804e8a0b0a9c70e83871c4e00f470a803b056a0bb47198e1f0b5a01b48b1891e854f068c71782a71c3e0bc4719806d056a0ba4710814b007a385401d82ef1c4a07bc3688783081202e4008855a8813013470b83871c4e146c29588051c510a9e0268e170212009400b801d00460a2414590290b7638c211dc4b12381089e25490f4842b005c00e8011017a006405d84a31c55068e1138e1d004608540d1814b1c420ba420485a7051508561138e1d042a38840a58331007a38540f88023051a47a41444227807a385411383350a0a) (q (ReplayFast.packedGroup 6 0x122c7198e29078a490c71840018002001470e8003000f516404c8e15001202f405294191aba0a24147915b1c360a647108e3101ca03842e38e2b1c32389c9f982bc8007001470e80010006055c711834506d1000e001804b0d6e1cdc00080051c3a511c0058e21000e0d441ac80171c36387c00480bd2929005e00480a1013e005ca3640078012000c02586af0e3a00040028e1d288e002c71080a50022387ca4182352389000e0028e1d288e026470a8009017a50646ae803922f2000c0178ecb1c360cc403e4005800e006402486af000a1c5438791650eea511ca0c8d5d0012026470a815d1c324c9c71680bd007246449e481391c5e361c7138413246a0a9a002c0070012026470a94191aba00640ae8e19264e012435780051d8e388a002d4191aba0024050809f002e08c40028029054e0ef47134049a832357400c8007001202f401c9171288e1dec09b80ae8033006471080070002026470a800928323574a23804903e2078c7178e19264e012c357917100b2389c34d8e331b520cc4057d1611c3d01660048007014e028404f8017077a00a4118816b04f9012e00480991c2a078c70c932703e238bc05e94191aba0164a2e8e271b0e38b2024c0191c42001c04c8e15001202f405394191aba00e43bd919122f2396c357870f000a016413e841107ee169c2068e268033001ca23800b8132385400480e11c32078c0728e2b017a029ca0c8d5d00721dec357800b00b1001e04c8e15001202f405394191aba00e414b8e211c6203940708e2b1c3205740f194470ef64644357876f0032001c0018ecb04e61f840578e268033002405e80a72832357402a800b882652da000c0991c2a002405e80a72832357401c8e2503de006471080e501c238ac70c815d0002387419a800b1c61000600c8e210002389401ed4191aba456470d802f0012068c04c8e1501c238640ae80e51c5607bc05e8039237238c41218e1f0b8a51e4359894280330004a0c8d5d007a0a6414b80191c3608f470e403d801202f4a0c8d5d0072026470a8e2503de511c8c8870f0dc21dec37e86af014e00f470e8335203e202420080490b4e012c153922f1c4d00f600094191aba00f40178e1b00fb08f400480a5051100f600080991c2a38940f794191aba00e400480bd288e1dec35780a5002e00448bc948b1c3235ec01e8e1a8033002405294191aba0a5c1448e1c800338940008e1d288e006201ec009014e00f200cc331013238540f78009017a50646ae80390ef6464437e86e10032012604c8e1503de002405e94191aba00e400b80111c564c9c0728e191c4244dc1d58dd91c2e51f48cd4019813238540f794191aba00e400480bd0ef61abc05380a1013e005c25a80191c42039c7118341069a51b470d803da8ce10ac7134019801250646ae80e1055d000619880991c2a38940f78009017a029ca0c8d5d0072000480f82971c6238840728e2b0017511c3bd91911d961abc3878003001e015414084130b4e49dc71340018662026470a8e2503de002405e80a728323574716815d1c324c9c0708e21052e3bdc713841300920004005916700f9002600c8e27007a0024256919d1c5d002601e8011029e38540f18e19105e006471394191aba0a8c0048e1d052e387c16b814b02a21abc35b91710e6e45f418287d30b4e0ab470d87fb081d053e00c8e270546002470e82d72832357414b8017002205540a7833102ae0544357917104fe05ae2d3922e82a3006471394191aba0a8c0048e1d052e052c02c8411247900f600c8e27077a00647138151221e054401e80191c4e50646ae82a30012387414b814b094e38a4037840b0b4e1f7a0a8c019084e389a01ece2d0032389c02380111f4e38cc01e8e2f091e12547158e290842461c31392f28133005c00881508033005c0088019013205ac0a8d439029d04de19880170022055c09b94648273055c00b80110272054200cc0191c56085471680170022515c70c823b1c2a07c4717827b8946470211dc16f029d08560048e1d003238ac10a82a305ae50646ae82970296005c008816b02aa053c1988157240908562d6821482d70064715816b042b512471940578932015a0b5c2a30012387470a80191c560b5c0a58011093610a4281945280af00f4717404980721dec8c886cb246e1abc387800500b204ec13d401980123874a0c8d5d054638c434d862f1c650026151814b2832357400c82d305e238cc70f80491c5612440b58e270826015c70d875b0012169c30d4009a8323574151814b0032387c1778e25009238ac0b58e270826015c70d80111ad2002470c8e23288238b20b5c01901721e4c00c82f105460124866414d80520f4c1324049809210bc7184057805e0a6402b86b70e6e5252024ce31009247e4713404980320bc40248e291b0a0efc23f93ad07c9012600c8e1f05e238cc24d82a3261e1c9c70d4019808a0a8c0a594191aba00e400880191c56461c714806f029a389c0248493076e0a6471894491c36388c719934f22ee35ec1a58341069a0b6c2d385bb1c4a385433381ef23221dbc1ff84111b4238b20a6c0191c56011400884a10176008471885c7084649fa024c0191c5601140088441009238bc25180bb1c3e512471985f1289218044304049803238ac1518017002251247168e33009208ec0f381f11c32) (ReplayFast.packedGroup 6 0x17452b833102ee10d420f80cf01e641ca040c0ab269e169c054807100e645bc0ab805d14ae0cc40bb8435083e43a4208809b1ac2426404082ad2345358604a8771221645cc7b94095a94a42a2040c09520623a3c8498f7105be11c40e0908923ca0202079c1e3091a3b2c0798f729abb08f4020809f02990d7607f80f99c1a099202eca570082357402e80f906aa0d7404f946c9abb295c21a823d00823cbc6ae826524624d3c1a683410b02027c9fd946c9abb029402e8f4894af43a411e915905120bc4321417782ee10d47da4853a41a107c423434b82e20d2c52b45af8b5e16044294d439f723ea42d68f889a770bd47e54d398d1e315a11bc23705ba0aa2448c7731122014a694c0a7014615825f3c41b25e52f262c885fe808b0114014828b051213a47064bc7895650dc9eb84e90ff12f06274810a901320245114b798a9e32c25b0c3ef25712ca60f381f11e092c4e91d8aa104a6095c57d4b0ba10e227c7fd4af3a06e3a54158905a955b4d041c248b789ca22da54ec6610bf9014e01680c702be014a54dc06d05aa464254cc06d00d239ba4ddc5e5109526e666c854525a1268e3528486932b4f945ae86091a51260e12491aa92cf0a641d9494389b6153c8a449318d1a1a3c5bf491f8332203248cc66b1e3910a616a80cd0851215642a8fea845f08bc1d748f1a1e60632447cebf1376297c0898bba90c320bc1974853a7f6450a0e3c1990236071a425cd7f274520be5c28a23023630fa404c809146d045641791bb022a044c5dc482f9372257408d89829053151450e480d87160de2404c38b1435201675981591e09200e18a8257216520062a093368fff0c849d147ef8a0e2f4a3d1c60519cd1e8652891211991071e54c81c68f0f32443028c968cfb44845f345f397b2288408d8c3c865b4dbc196450799fa448453b4479820652b2222d0a7215e3a5c704847126bd105630287aa808f143487e840b24be1054286910f095a02b4916831107da011c22283e109ca3bec2838d331a2e11e42f7c67d1835141e2f78e010d061fa43cf8d1509b6153c28345ef8bde34447b092ce8bdf3bec33a847989b61a342a785070f421e9c38990c30bde17cc81e4445a1fa443c25680ad248e0fb402387ef0ffe1e8c29c92b91962334425d8607088a428c23c87870fda1a1c27293f88fff0fb468a87a38cea136c2a787a28fdf345c6998ce9197e12ec2228b60882b143488790fd095a4ae4205922d07da1fbc6928cb5082a12ec66d44159536105434147efa5720f849458d231a1634749a38d248a23182c28844f381c613ca1b4c1e106d11f9622b8d7c8583182416047e18a7a446a3efc02316151bce33086f28fa7152495a47938a8a4a8a3c6c493287908ee0fb823a84cf09041334783817e369a3bfc02b21591de617593728ee706fc3bc475b80d235823a9c0d923b91d3e02091428e6f0c8458947358cde2f02248c49127a51c9e30591308e2f19a495647158cda3a4a387c67524451c3630590dc8e1315247b741218ce60482379c4e70e9d1b963068d808dc70c7c5bc419f8bd2067a203d0fd080e121a367c0d50119106620c923e866f035419b46cb83d23e12361c28d05160cc41698eca8d6f0ac47c346a3877e120c1f2469f8a5643ea34ec65d1a8510162638625080a41c234dc1250b15187630e8213043628ca30ecf4f1345186634487eb0f7a1fb4334827e8c2f3a848a945d187be05a22e3c38b0ad917161d2919706f117068d98fa48b7f15143ee45bda45e10fa2ddc4e1102116de14282468adb0c64899456389ae4ddc2918515821a4ed2288c54725c914161c58379037e39e2279c4a500210a46148837e8987046c7e241c7823615240e344af98fa046c51b44a780f2152c86982c488d706bc7f0442b87ba05a2214c06d2341109e7c08f0b02ba370a148c2ef0521108e0cc83788843095c20044098d1e0c6438944018cde503a1e4c60d04b61ef439e9400878f006433092d8878b00ec01c8160872f0b341344387a43e180a1bac5431c8d0af624682bc86d3057c425430586420c7c9d142ed8b822462165cf1f07cd0ad61e3910e855f008c013914b07cd0a9e2f28d62854717942d242818716318213fc7dd0c9a165a13ed3111d923e4210ad07b06fd068e30586071a5505d607d81b882d724ac1148f9c82ab180c16784ab27b1054634787aa829f095c0a5c3152299050e33790c68273406c7f282951c2504de5e38a9d15e635c45e440af8c464972050c64d21b5026612b8ad8812f41a481383751ecd01f6a1b85fe80b3152408d940309e5015e30780790a9640ba026d017066a3d22025d2cd168215749d5404986920ea201ec029005f164400cc45b0c05005e24781f30ef50046179933c8017055c097886c8013010421a942e800f031c7b1400588aa4a2a001c483011d000600083310285000600080030016387400080991c2a00240028e251c3e52bc70d823d012d001600480e51c56002c70e800701323854a0c8d5d000a38640ae8001013602f42e884af00a5002ea3a8000800f00048cf80051c32000404d8009013e50646ae8011000e389416c94ab1c4238ac0ba803c800f000404d8006800b000400480e10007388416a8e1e80030024000901d000250640018009009a039a001c00100ae389c00480a7014a00440728aad1c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249e29c89269c5f0b648af44a78c1e129a716c6610ba938ae14281d4978306b45e04e2989c21b8c1ed83d1005237042c487de9c4f04940144e258a8615046624e238d1634aa5f8ccbf06f30de41408bf1148239ec630437985022fc47118c2f18c21a1c79b87eb0416086c3a689ab06f2049c9da4e2397e20a0433b8717185e32e46568c610d0e3cdc2a087eb04161eac3a68ef50c160de45998ca5032e388604481d8983b15340cb881c97c7046c9c6462b8c5218ac05d42819c422f8c710828118393886617838b17e1387e77483669c3b145c7ce4129a20204a270dc5450a8628e270cc0a521dd385e33790de9c2b153c2b5475da1164e0c124810d1c1115b61c5821b0eba15b2708c5392249382697d8e1106b9381e2a18b9683af4cc45ec41779d62075a00dc01b02ed011600d80448083006c0204e018036450a4ddc01b137522de00d88b69097006c425469b80361a6a279c01b09e50e1e00d8386860b006c18242af80360aba2c5c01b0b1502be00d80ae9bb3006c8c34dc9803651aa008c01b0021371600d93349b83006c8144db180364c826d7c01b2579207e00d881e9b53006c78441bb803606ea6d3c01b285d139600d84e49b43006c9a04d8f8036452a6c0c01b1ebd35f600d93a29af7006c6d74d6b803647ca6b4c01b1ed1358600d92929abb006c87c40bb803602ea014c01b00512f1e00d90ca955b085c47c4a578d5a17fa493c54f0b8123ee30586051941214e28892c28f03144476b471780361a3434593bb11f632d465e885324aa11849a0837f27761a3465a8781035e290463083890e2e32fa3c0c01b27761a2c65e868d196a23ec3c084e10a6a1184556489d8b0600623c0ccad10a61a4c6588169197e22743c08a4091ab0f5401e4853997232fc34986910c3120c600d92d9036a116c1c347ff974e180a01bc03716811fe63328b408f03046c5cf47178d261a4489e87650e2d1c5600d804111aa00a201ec01b07ca4b640da803c8dcf1ab433346c38a9a2d82356c01b243d1aae34690e08bb3022416745cb850a249a2d7c60b0915158e94b81c51cf913ae1c587812189130e30387aa89171a34741435d81120b42049c09300a90d56355834d8a9244721a5c60b0ae64062196c53b0ac5032606380c9136504d609a8f2a86130a646e44307870a0e0c331831d040e46342ff42f18cc6197c33285d925ae4dea130c7150656194432b8ece83bf161c11e85a483830e2c81186ad22a1060e23887da800f4214839849920e63e8483e8f2f000e37a20bec17d03860704757417d800206fc72a417780e639820a6cfb11d2a4a3c77340f99d0a07147d040f39e9a3edc74d928f1ddd026e261811b0659000e11e800321da09849df82cc801b4fd40068308812b03ac04d40818cd619b467d405d8cea3d82022c667008313a42738028800710dc874800300823d14874834b20f9010611e826507be0f4c11e814d286e169c04a80f90822107c02e800301e61234020807300e201147528f3f1e463c6c77c8e3d294a034401882b1038637043b64045803a0bc46bd823d286e169c8d490cf06960d543fc84eb0a36409c0408f9520ae412c06782df0089020606882d520f20116038806700e6123401f94a50eda1dbc3be91910f1a11c474381eb1c8901061e9814d05e235ec11e94370b96025407c841f000603cc02087ff2746418c1e994370b96169c178848d007e104479f8f231e360114040806f294a034416a8ef90ede46440ef91a72251053604a90e90c8503e611e80f9029a0a2405c826502630efc098414d877e08f4429828b01720994098c3dd01ff4eb423240f9877e010411e8f5f00ea0bc46bd84e5178e0f749064095847a01049aa915905d2099442983d307ba025400180f922b2017411e826523460ab49aa88530b960b1c208804101fe46a47528e3d1e7e02040188ef903863c9a07fc4111d66395c7d6808100623d5479340f9a2b2445c9aa8853086a000c31285651e9242e40a4856081e73cec1a59072800710d40018fb50306420204dc1ef26f9025603a84ab08c61ffc022408187a601cc9d181092051000e208841f086a026c0018331041604c402e823d01e64d3c2d388530102445c0ab8265031e0f4c1ee91770c4a464c2328eed019e078c0758094810302048d140958fee443404a40818822107c21a809b000603cc9a785a70662033c0f1820b0262017402080f922de055c0c791771dda03ac3fb86e70eea020404ac09520624224849848b26f90256246809481f3034c16640f38822107c21a809b00060cc406781e3041604c402e8041014a0bbc8b78eed02ae020407590a9213a40e4847849326f9000e06781e3007608f48ac828922b635a405282d305e2169c82f909d2072423c85d848d00da0eac41883070ede0ab4158809500063a6204dc43521d242c2040c23d1ebe0c84132818f0b420f741a68bc70cce4eb42748efe80bb10d48748a570102007401280ff01360174079817d20f903ce07f8321047a45bc05280f9269d026e11e804102ae45bc84080a504ca4d3c1a685ae80bb02040bb805d14ae10d420f909d01d2078c06780fb064208f4246835d1eba1b0a040c041047a3d7c02e8a57066210d420f90e9082235748b78157029a01cc055934f0b4e020484c90a509263582040c08100ce01cc8b781572462) (ReplayFast.packedGroup 6 0x2dbc9638bf28c2703dc1dc85d1108617d62158e2c877303dc1dc8b7b067230521dcc6890fd61ef46dc8aa6867315d430282571695058633b908b09020a4c40540f78bea058443180f684ab43ec1f741538af609cc1fb85b481ef08a41b780f70492054c7bf825482a703dc03182490cee1a0c3f5873d06de259c845822913f225f45c3821327fd03de114836f01ee14644958f9c81ef3d0c114836f02a6184c07b8255929a387207bc22906de387433b86830fd61cf4845824b04aa0c4c3f487470fe21f243458ed112a215ec13987cf0b6a0cf407b83b90a02209419c495186263b448d78ec48c2708a41b789491c39054e1b786770d061fac39e85170c260f840a989511332363c4be496792d22a5c9c289d090c705842f2836f21021cce1ef85128c9f179428b45f582c217441b781690bca3e9a2e3cf43055a17942e38d7f0519171e2c984110bca42047e88ffb249210b4119cde9046641f20b1c1630bea032c363443d9b0250aa0b0c36f0c9e264c0b08bd30cee1a0c3f5873d211610f4382938512ea3db44b5443d855a19dc34187eb0e7a4e0c84580350fea1d9411489571f423e741d98e790a2e0e44208843d0e6636aa0b0c99317a6193c4c98c8b0cee1a0c3f5873d21161fd43b287f30dd21fa43a3874d022240bc431813b0b8e086c0b08967155d322e33b86830fd61cf43fa8765156b1d74345911f12a6181c670473385321cca4d0c54512a5193e33b86830fd61cf455a90170c9e2682582cb8d1712383c5c54ab58cee1a0c3f4874706de405c55a89a117220c4c640867702760cf40bb8273191604ec5738f0f1e5d278e3348b050f722b1c4f191450b7d3bf68228b3a9ddb424480d485390a629ca4adca3d12b6518452649938cee4b3a431c97510c6264a758cb6d0f71193e5c89385145d151e30785470c9d2bfe5b88c01228a2bfa199c4d50cee0cca57ec6090c0e2bf24fbc54326550fd63028ffe866715ec77e83f70b6a0ccc1fa49559dda382c0af8fb482a7054c4aa8ae682a72b9c0a991b503ee3ac22dfc5bf13ed40be5a688631881253610b894c933b18244704613933a2e349c28a2a87f715ec30983fb0b6109e62bd861504f140a630389e896372be458d50198a72291a7ccd019141933366668e8914c526fe53989bf1ec34e145ec443b88763d8274fc01d1d3d363e3378e888d6f19bc7cc41c18ce607022f7c6750bdd191605f86b68143191405042af803e0aba15ec0c705791f7e1eb8d8e8b9716342e54479804a1f7a040c66901010d4e1a98478857719bc15d415582aa17fa13fc66b04fd408e01c91789f9b15147e650218a9640821e0c5410f55080e10183c09b8b01c46e240a18d2202826d8d35d1b611f3e33787cea03f1a3c9cf47278a8e1c9a5e8c54517a1207e9ae881ea03b150c5fa501b89d6313a0bbd1b502ed39461c58b1a8c3b1874302895792ae085c7284957945e086c4ab50198436253a80bc6890fd63fae3de8db890a729344298a5a9fcb312482e89529fbf41a47e5d41f0c1a506a7e2c54514b53ee629c93289f6f150460049e38a8a278a7d6c54317f13e9e2899080977b09c488e8bbc9f3f502c10585690a9a3672530c54514c13e562a28a729ed715047b54f91858e4bf27c4c19703913e1e1ed8a489f0b15042a28a589ee33dc452d854714993dc62a4854b198d3dbe0ff918c9ed321741324f63a356422c5ef4f61884a000c2eb4f5f836639f27aac60b198d2d163458b45109237f483b8a7e9e9f06cc7a785330cca15727a7c1b30a693d361f784869e7f3f4c6b54e9f804a207a679c2491d3e3c9a662d169198a14f467944f18cee13c2791c1b5070928660da939a941f283c3038a189c5b150c2a08bf29827175c4cd852f0cba38b2508c5410a8a28424e9c5430a8a274a582cc13160618145824c138c121834609492d8c1234aa2bbc92d0aed2d163458c1895bb4f3c5a2860919f12b1e2a28a149553085c8e14a8f951e2b1c56e8aa90c1e3c8a650c54902364942593cca1164e181c5974ca18c12183c65049b3a6ca202a25cc6870fea1d943f987b70cee44f410b854507220e4c4d9856f097e12e48af4eb3858e3aca327c64f1fbd3c9e5dd8f7f18092bbe5ec860915dd193e32784ee9d3f150402e86830fd61e5c88e8c0b1d3e3dfc26a8bc49e471a2c9954f1f854244b275fc5a11d7d3c76347868b16353c6e6d481dc9e2316049fb83bd253d05c60b890d70b7927fe2a0854513fd133e1ec84ce9e13051c0918bc09df33be414544cf8b02133a67ac50f0321330e67a860719853be617482c89dcf035c32c462797b2181c5d042878cfe189c14385d49dbb2ebc3038bd881171a9404586589da3085c4ac4ecf842e4112763c6952732150c5254ebf89ea199a75aca6b07dd3ace3a986429d633794769815f1f393abe1748f9e9d4b133426280ba9d37029c05b822a9c6304347184e958d1e4612718ce3125fd3a4e69489a29d070f446d3436d8c160db273ec0410a6d398630687dc84c7009c1314e5da4762a8272dc5450e09395e27086669cab0e148e344cf978e37021b0c4c7099e02ea0b8c36102e20d9a723c1a319c132de1ce839f0175327e2ac8561040214d247dcc9f11f632da722c11304223aaa71fc0410a5d1e563ca8bd8993f23ec3038c9e9c7b151c9634e3389420ad2718d21b2815)) (q (ReplayFast.packedGroup 6 0x54c4e540c9819219dc08786830fe61edc3f5866904ba04f47448ba311de085c2a6854f1e6e2e945b08b7c827b2db4345833913f9032612e8677021e05847bf824907c21a2c07b815707be3d0c1758e1b1d8e03242a285431489032633b86830fe21f2413c857b1efe1fac39e9383006a0c4c3f487470eee1bd409e83f707f616d420b82730192408c952882a85d7043c7bf824902c23d0c1ef825d0cee1a0c3f5873d07c21fa43a3831312421fd43b287f30f6e1fc43e4868b01ee055c3348e390c12181c1758a45199a240464d92df04f223bc7a0913d042e12e41c9856f06020a4c247918306790bae3458677021e38e43038f7f049205847a183df04ba0f84189866905d60cec30386090cee1a0c3f48747062624847bf87f30f6e1fc43e487eb0dea23bc7a092a50a9e327466a84b90af60fdc14985b486771a2c51c8a4b148e15ec4a142eb8d1619dc0878e390c0e18247bf824902c23d0c1ef825d0d060f843f987b707b2218c0cb833b16c20bac2a688ef13d10cee33b86830fd61d3440687e90e8e0c4c09e868b1c72181c3048f7f0e7a4e0c01a89210fe21f243bb86f5143a30ac61b88c5042e072425c857b04f2132c40990be85d7218c5b0881f036634a41d482eb190509762e8816187ea19dc34187eb0f2e058419d89ff04ba28145df834d17690cee0b083f51326141a0b0c99307ea05845df9423176905864c983f50cee043c34187f50eca1fcc3db87eb0f4e1cf43f48f7f04920cec0b086070d2a4e0c08683130d1619dc334875d22fe3e4c61a8ccb09aa3e7c3508cd30bda430a19dc10f13260fd433b86830fea1d943f5873d0d1638e4712875d02c304440b0413d872604f419d43f587ea19dc08786830fe61edc3f5868b0cd2136427f81610a223dfc3ca88e114091446382823911de2d342a6854f16c22d4a27fc68b0cee181495d8e5b26551366088899302c3058457a8f1f1701058633b86830fd21d1c3f5873d1efe136478f838b02c22a3226ccae91eda2aba1fac10f01ee0fd44c98bd309b23e1c27f8a6089b319dc34187f30f6e1fac39e868b270638e408684d91a2213fe65c86770d061fac39e93831efe00d43f487470626248415687f50eca1fcc3db86f50d1619a453b92df1e820f0489e88ef254a0be4180829304960e4c2a9833d22da13fc2bf86a089b3181c28683db25ce3f646658aad19a50fd633b86830fea1d943f5873d13262ad45e943c1a54a12e212ec68b0c0a4caa11cc68b1339043e1fa83c109b2097440086770d061fac3cb810f171a44745c5410f8b2619dc34187e90f3e1fc43e487eb0e7a1a2c334938321161ee412480350c123d0c2889077021e316c63888df18ee15ec1fb82390f9d14465128a2b14520ccc518425d89b219dc34187eb0cd209744fc8e8907c22e2212ec5930cee1a0c3f887c90fd61cf43f4868b211609241f08f4304ba4bc43d5425da70600d434586090c0e316446d8c6518d2289c2bd83f70f9e043c11cc5b509ba09cc9a682390e06097226cd0171921105625f916c87eb0f041fa83df07ba19dc34187eb0cd210544fc8e8917111056978873d082a136483b8a2a882b28a46c78c6287eb0f043458677082a0f6c34187eb0a2227e45c883f51715144640086d90d1619a47cb4415878219dc07b85c7082a1a0c3f58797160a4bc433b85110db331d48908a2e8a231a0c3f5868b0c0a3dec28844158a1a4b9c978868b0cee1a0c3f587a7082a209a0bac3851fa605d22e3c10d07824bc434586770cd21a0c3f5873d1f2e171a1e0c3c102d2224a369d24d0da50f0644983dd0cee210c34586d90782181ca118c648db31a2c63886d918c5224e42188930cee1a0c3f5873d0d16264c63a8b910782422c47288bf84921762449c8430d1619dc4498c7518ce181c1e048938d061fac34586050a220f042cf8c628a2331942888c7090871744421486389c2224c40e484393263242413cc6719024e446434825904e2f6233ec68b00ba1eaa2e3d38317210ce6303932a81ef03dc60c80f7138a171c19c80f70cee1a0c3f987b70fd61cf45ec938521164e0c4ed8257136e26fc1f083df12b5171e19c86770d061fac39e80f71ec228ca19cc5c7067219dc34187f50eca1fa43a387eb0e9a1cf407b8bd90cfa1c66845871902c23db47284719952213ac558467d8222171e07b85c717b118767aa8cf88b8f0ce433b86830fea1d943f987b70fd61cf407b875d21163c4c124861d06de171c2e88ca928c2331a30ec0f70c39193e67c8163159d187633b86830fd61cf457181631a550ce607b86770d061fac39e8339191a17445ec8f1318f10ce607b8ab70cee1a0c3f5873d17b2058e12b908a81ef03dc0b1898906de193c4a78339131e08a410b861c86730ce44b2464f81ee058c4b2868b0672263c2e885f512a6181c215898a86730ce44bd46138d121fd43b287f10e320bec8e18251053a057c4da43b995462dac19c8bec82c7058c07b861307720dbc114861d04223e6230ecf9d0c9e3e820b1c0f70c260ee434487f50eca1fcc3db86e90b7e1a5430286070c3a2a9c45f88c1142a2ddc2b4883d0766044c2b781f305b2123c0b145bf8d121fb434586690b7e254c563833913422732309c3b901ee2dac506867d15460ce45f68a0d0d16268430383e117c90ee61dc80f70ba217d430986070856) (q (ReplayFast.packedGroup 6 0x1fac37a89b5006607320d1c0c90346407433a92cf1f59068e06481a30cf909e602e8682834718143038bf8819309e406481a317b219dc34187eb0e7a1fd43b287e90e8e1d3438c8b211eda2ada13cc0c903462f6413c811104fe1a543498e7f07c23dac7e2427f8192068c13c8bd90cee1a0c3f587850e7a422c088827f0fe61edc14782d71eda0ae47a089da85af27c48908217168e0f841ef8efd164d0a3e06481a304f22f6433b86830fd61e1439e811104fe1fcc3db932b051e3db416b82eb0192068c13c8bd90cee1a0c3f5873d0f0a09fc99587f30f6e0a3c7b689da85d741dc56742d781922f6433b81a304f21a0c3f5873d07c21fcc3db81110f0a09fc995828f1eda0f7c38b80c903462f6433b86830fd61cf484582490fe21ddc13c8f43151e2b548608ac8851f27c48908b4707c22cec1ef82d684ff2c8451991210a8a31e41f08c6b0f9601e41ef8fd518b909e606481a304f22f6414786771efe1a0c3f5873d04fe04441758a7316b63e5410b90771e8233e415c932b1a1a4d8c36185c085d719dc34187e90e8e0c4c49087eb0e7a45140b1887f13e244845a383db09722cba147c6770d061fac39e874d0fd21d1c3fa87650e3109fe06481a317b209e407b8b39051e044413f428f96723dfc33b86830fea1d943f5874d0e7a3bb459d8f1d13ed09e60648c8d0192068c590914517b1068e33b80c905d61a0c3fa87650fd61bd45ec8f7f04920c4c9c681a304f20f84147811b227a3d041c4838b05ea30f416880771dc61e4a147c0c9051e068c13c83e114b6150433b86830fd61e5c19c42eb8192068c5ec828f04f20f84189867705d628ca13cc0c917b20c4c14781a30cee09e4341938d0fd61cf419d83330236193a199ca730cee1a0c3f5873d06662f6219dcbd907b60cec5ec83130cee1a0c3f4874712421fac3a6873d0dea4e34156834d17e21414627816307810d361ea8e7b0712207a19dc6770d061fac39e8a730667058c4ed427997b209e464642eb97c631e213cc6770d061fac39e8163156d068e13c80c917b23dfc12486770d061fac39e81a306660bac83b8f411b2a3d0c17a836b159e0a3480681d30bca4efc16842eb85d6032414786770d061fac19986950f2e296c19cd11d14c90cce0d1827901920a3c1ef86770d061fac39e8bd927061fcc3db874d0672293466782170a0a0ccc4774339867219dc34187f30f6e085c79b88ef208a15346578c2d11f22d84659433997b23dfc12486770d061fcc3db87e90e8e299451e83751e8615342a789db14f229b48328b6114410bae14780c905d63dc499586770d061fac39e8b4485d709e406486770d061fcc3db828f05d629346678545042e23bc0a8833391f2153461c8b6119ad0bae13c80c90cee1a0c0d183df051e1fcc3db8a7f0a964cac16bc217208a1c5a0d1c28f01922f6413c82ad01ee09fc34a81a30cee1a0c3f48747062624843fa87650fe61edc3f5873d0dea293466e8ccf042e44f47a081630ad215bc1c883c10aa61ce20d1c0f701920a3c13c81a304ff19dc34187eb0e7a2f643de87ed05ae3dc4429907704fe33e216bc6770d061fac3de87ed05ae293466e854504fd0b5e73f86770d061fb43f5873d17b24e0c08687f30f6e1ef4995864d05ae0bac973850d0b2e3b3c65c42eb8cee1a0c3f587ed0cd2122c3de827f1a310b5e13f8a72851f032433b82790d061fac3fa873d0eca0a3c3ae8bd8851f032413c828f0a8219dc34187eb0e7a20943fa87650fe61edc3cb8bd91efe09248bf904d223a310c7cf8d08851f032414785d11a090a3e064828f198e33b430e854317b219dc34187f30f6e1fac39e93831ef6043434788991f3e30f2147c0c919ce03245ec80f7024e19dc2a181a30d061fcc3db8e391d7a3e7c60142798192325a139d3a71ad6453c05d4161937605a20a9c607161d04f69ba8904821f181c45a40c9819205840878153027a11b416b83dd0a1e0bac7bf82491e860dac147915720de09cc34586771c72182413c42eb8cee1a0c3f587970d1627fc995860915de447457842d7827a054c06481610cee043c34187eb0f2e0b5c4ff83dd0a1e0dac84085df22ae41bc175911d17890bae5d88b9907ee2eda16bc2ad08da3dfc1248f4307ba143c1b5915720de0a3c13c82739f0a09cc4ea428f8cee26cc7fb83891ade0a3c70c942084f319dc34187eb0f2e09e4890911d14c609cc4eb42798cee1a0c3f48747062624847bf87f30f6e1fac37a825d11de3d0410b849905260b5c2b783c10e7109765298a5907ee28ea119d2a5107d04f60a980c902c219dc34187f10f921a2c52182eb04f208cc287836b2102177c12e8607116a04f44fd423382c2179406482ad1afe0dac8408cf30bca10442c98f431fa20a34216843504663fea175c1530192290c33b868b1c72181c3d0415382c210ac0a9425d8cee1a0c3f4879f0fe21f245d08ba3172e0ccc5d4415382c2054c0648bcd04ba19dc34187eb0f2e1a2c9958607177a2e8212ec47904ba05a213ccaf726550976345932b0c0e2bdc44b89ba82a70584064810f1efe09246ca86770d1605a415185710a42054c82e8eff1c721824303825d0d522cda12ec5e50546198c33b86830fea1d949d3917f137615641b5908520f24d0c28e8c4a82a711e4151866111d635f2064c16107c2032209eca01140e) (ReplayFast.packedGroup 6 0x4dac41847c788b61f1c2cb4931a28a2c22413c66b0f723bcc498825b104d20c622d86030cc220c24a6c5390a8a27b2196c0c9129a3384064894d12ba2924648897b0cea1eac346832d14ee34744a680c914922574977821716be17046ef8c1d17a12486191892092f725340648d1092e71104301432d865a33f24b4c31d12b525364ae894d2276274c30c49678a8a18624aec0c925de1ce24a6c94d175d256e1bf90970591254608d8d4e929f0e2417a84808227044c6bb494d8a8625223bbc94f129a2ff43bb8bae929f25242a5860b129a44ec505494d9596274c4a4c60b0c31250e05a87ce92572eec3c08bae92431644123490f8a86406218fc58d063d2386346927c91334cfc78d4859813e38fa429c0a91ebd1c569ba8e2887a34e5438a400987a2002206bc0d71b8904a609492e68eef095c7bf461d8aba15822dad1451775130e54a8adb228a2a82196ca7720222f4a09bc7a70f2e1ef442c832d026e34741e48b588923117c1f743b1a84a18744b942a7a6ea13846e040c99e860322099cd811c7d032609983df019204cc15393a7137636542f282a311320ec432d86630cc23be419f81470e3e0d9c8e482c887630a8c3318661274e26ec2f281ab0e3e0cfe1b88fa6854f04cc1ef8133019221fc15381111b2a198c32d833f08f24dac429433f8d120cfc7f2413382d2032647083df0762394c34187f30f6e248497587f50eca1fc43e487770fd619a42618ce719c631bc487891114a2329411c857b217e0fdc06488ef227a3d042da813303e60a5c24844c3898634bc8608cbc924333446428cb11d9e29a2485c2fb1e8123ae660860719d923867298a4311d6242c59588e0921723ac72986830fe21ddc1538cf11a0233248608cac91d7394c34187eb0f2e290c88e88ea921330f43038c308d6f135435b490589b61ada475ca6922422f12472c4af172923863d5868b1bfa21248088a7e8e9302e43a448df93fa2e841aa8ba28b6f4fec096431f863e16da46dc2051039130e34584c2917740a44f842999f9e379414c904291731c5c69b8d590826356a383d3e705020fdc60b42dd85ba1c1a23dc54b08f522d610080ba9133005c1d8c3b11ac5225e2c193010c06118c05380b70f9d224e219850e910b387c1c0487f854605a243cc4ef166921c623f863125a91ad66f28fcf052a0a647fb90430c661ad20a9cb1b15f2054a42ccd0119fa216456948298a8620a242ccd711691214e6d780449087337c44243198cee0c64485483f84a6171a415c5390a862b12413c68d0d1e2c5220bc1870312105a412c9491f39204e42c8cbe84470bcc111480599de33fc1fb8caa87730ee4301458f8b1e0f92400cb6312322d723f2c5ff0c02163c231415d9f6a382c7a48e9902ba4d7a1b2c3c306c91f3e05785fe8e73314c39c42239e4a088c298475d8eba4dc23e5c02908c20e1a382d3750e091f1e2b886028f4315cc2d9475d8cc223aa1e3c80d032e0f1a381c21b0e051ce6670860f16bd1c667818d888e0b1ab472b4703934a084c51a45fd86fe3f4c1d445f1a5e648ac2fe44b98be225720acc4b902b23622354d2f30d5216fa36cc5c91d251b4e9ca80410a611b0e0d784e708c214d222cc58f08b11aa62c786028d271a34608467d9be6423420990888cf71a3c6a08a23187601e458e464f921221e4438461d8c1a26ba2fad02b20960ac474345f1842e26922f6d371015e0cea2e3c66b241516fe9ef92f30c0115fe2a78d1c8a3b156428e445988b2180a2b1c4a90c0114867d585308a3b13fc83f45118d1e3142282cd1f0a9e344a27fcd250a9e345a26cd22b10450a9685082a51c250ba617493d089973ec42098fa88973501c40243359be636646c48d731b6e0cd494744178ac63b321fdd2f327be4b521fac499091e37d21e0cddb20b2104c827415982b23662026d08f009a418219acd99066a37321dcc8d908c50bb617693ac86ef0ddc6e143338ab20cca1c8d06f287e37921bbcff108263fd21a6c5651b250cce199907e867717fc30080750d590c2618493871b7e0a5c7e443099fda0c247df43399b7e3f742098fd686672de465a42eb805a00ac00042d7a17a40ec2f890aa854b104c85b42a1a142424c2f89030851f37a483e841320e509fe3e3868284b3138443183bf0a69046618e87e509c903de985858b1b81032633a8f7880670a941bb4017802e032460c40178066032400b80f707c217d450840f784fe00cc064868b01ee1a243f587ed13c6044429c81190a822bfa08cc1bd02ae0464276874d0e7a3fac5bb8b0317be3dd433d8259054203b4925811f071e1b4a13fc033002e032407b86950b7e0a3c1dc86890fea1d943f5873d0d2a049c13f8e09259e09245bb8c0d25c23d8a147c6890fd61ef46dc8fb684ff19d40938e091c06302412487ba82331ef46dc8bec80670464019801701921a243f5879704fe2dc488e8b7284ff10ac0d1c1a317fe448450941a38d121fac3cb911d1809046600b83e10067032434589530c0a305200bc0c91d6e032400b868b12a6181c5f9878917e9005e064868b002e2bf44a94017855a03240d185d10d16254c3448607141e1fac3f987f517ca22ec45c8b6f0dea1edc3b2821711de44f41d9856f0a9a123c55281f305b20c0404e80170eaa1aec01981190e161e4c0cb881d17ee06641cd40338d12)))) (q (q (ReplayFast.packedGroup 6 0x532187c18b051e26a2181c5a5077e358c232858701fe14b43b48d63014e1b6c04682cf20290b9688e8d0681ff18dc1df807501fe4eb405c80a70952096429892ed09d2212c18742b7811e023412f83d0842308446c241298a2e04a214bd0531bf60a5c80442778cce43fc0838d80846b1c5c5ce89fb172e2bac3349020842318d49d641d7807e01bc2499190824b033415b921504220c0a07bc1570426256204fc217163d002688180170cfe440c00b859304ee002404f812525ce11e427086e3271604cc07b8d8105ca361c9bd863d1459049688182770d121fac3de882b1b72075c30c409f8b262ce4092809e83af182c6734125824a150c30c4125824a22a45764125a28a44ec543409f8f76075a004c127024a440c00b859309ee0dc404f86e304ca360411a84f72206005c093859304ee0dc4371800909f204342f1863b07ca0ef41c888fb0c32381c89d87c5157908d62d38fd1210e41e424b902711fe08d45ec91452779027e093837109f218bc8404009824e45bc031809f00110a16931843684ef440c13b84e126ea005c1e6827726ea440c00b89630cc6162c34d87d50e2a145a13bc2850ae209dc2ec8249258a1a2213bd10304ee18346ee427784ee36e42cd900b17b10a162c985a7050a0f544278dc100210f361ea8dc0850b440c2c9866510f64ebc0088bc7050a228c1e691fa91474ebc5e3942b04d20c7a43dc6650b26169c2648e3313aa2f1c427d3690bb221ec30c88a3228a44ec42749d580221774142863103a920ae9b0932f1055274e20d90808aff15fc68849d1870a198c30149cda75a116440f8da105e617f24e5c25b062a42ca061c0c3153527161be931689331b743b5850309324fac6a2417d9abe05f42098e409353317c51f89a91c8a2e724d3c1dd03b607d44d343638cba0d8a4dfd1c7059926de51f8b3105f6129a172c133283a0b920bec17d1ea605f47218ea8936b42d41bf49b39afe00a20a6c14d1e8926be3468e1491cf19fc2ef8f4311ce3c424d2cea5090d2676071818a93330f84064499389c242524c7c68d1a1501f611e807c93130f5c272497d8bce01849ee436d8cd60db247cca7d0236340a3d8c7b111f125ee22086aa92df14e4566496389c21b8c4434961842e29ea35ac6b512c2095c4b749318a2e42e2487c5411a0d0d8e330866506c5236e4f088db104d238626d88e0910f0f546d3488386423c2241fccb71d3d204e4098d30904f138429047d5828e2f023e3c54319d11ad612d89628c5b1514487462b8a822d222afc5411775130e3bb8110886f0c7407b43cb8c5617fa0b3c16706bd0e5e2dd88110cc20f2a1bcc02107cd09e605a80b70c59048e0d681231fc1004600881a3002e164c129c2530c6e2f2413285d884a702241cb835c8023068c00b801104a618d43bb90e50c01094e13c83a30b260dac13490691fa2506c12984c284f300442648593002e18c42f3858924be372c872413787aa207a008c59306d6068c00b837911021ddc88181370bce1c4c83e8f3d160e157c3ea90850c8615940088fa0826f005c1bc910307b6068c00b8777107e24c42c982790fd6221c7a5820b026d0de62c9843706f2005c1b586b508b2116c243925f277e179c3e346b5802e0dac13c9103110510de1ed836b086e09e43f580170b12187c2f18dcb104d10de1b5801704f21fac3de83a30b2610dc8348c171f96414221bc59304d210cc21b8fcf0d6a3972441c3a30ab2221c4419066910f4e048a28dd691072d542c98fcb2836221c4a991451105209e2c983a31fbe209a28ac73d0e9a145248fc6610d5a06b496c442f885a10bc840488792a6479c3dd8f508eef4b6c330877691071fd43b287eb0e9a14e45ba8b7f09d62e3a413c827107f2d0c8a2936c87a341d41e847c78b7e0a3a3bbc45b1b9644e47a782e48e97172424343cb8c0617fc25583ca8e63009c1324515a35a145481244238c1a20fa1c9ce670b5a3a3a127c4550c01035e16482cf08b201c46d0881f1e7a035a0d1c24f002e1ddc2c981a308460e4c88188a70d061fd43b2871307121cc489e848105ea0b241248f7f14351cc612781a30b261ddc21180172206229c34187eb0e7a2fbc0b18aba8e27116440f43938b261ddc12781a3084619ac5aa8fb90c321d2c39882170f8e19dc7bf83131cf21a0c2ca838b0fd61c4c625874d09b60e4a3e3c21718222f84493819927ce08ba398c0170bd2202450d8a231cf219dc7bf821d0902095c398912c8e9732245f78a371852066495093e70e95108e00b8e030d061fd4211938b08b22e545058da11f99108e70186830fd61d345ca8bcf170a282c48f8b7a878f36844ad41a38eee005c9b5845b0346138495c92d9040234a405786008347005c3bb845b24be229c34187eb0f2e1d344ae81a3002e2e145ca83c716f5068e00b8415034637ac1e3882e834728440d1441598fa239482a4393a7ce311c2118a68849f005c3bb866b12621a0c3f587f30fea1cf43db876512fa1f1c4fa8b2515f62c2444188871e8244f410b854525be37ac7bf831305b20e4c30c80350b2a093c34883db0e262ccc5a888ef0ade13742a984148f8f1a0c3f587bd0c1a1f1c4bd48d589c20f6c46a497d92fa16d630685b50a8218624becb4913ea448457d49318cee24c4701497b8d0645143f58a03228a3bd43468bce92bb) (q (ReplayFast.packedGroup 6 0x3fcc1df805307c613e475d407f9aea3aec0bf911480a70aec1f885a31f7500ae01586351ff900ae7fb8de71fe2126c0728fe905b6037c6e1803901b2397c015806901c63e0405e80a3085a0b046e886c90d661af4092807f2046014c0ab842722f63aea03fc02b2866168c15d8263055a01fc6d6846d1d7613e40f7412580d2370c01c877b0e5e1b2435e802b1fd2074c7dd812520450b060718f8103ce34a47fc42bb87ca4d6c2368d751d7504aea26900f085604ac48787d1228a157a14ec5e502d10a5e3b08d7082bf0bec12886950fd61fd4394873d02be0b12110c2211b962f24331865b1b9104ae095944c835306bc14b412b921e18ac0d4900f011210ac9c5829d04920d740958695057504ae2c28453025635aa14ec68921b20a7215dd36d227625ba14ec6950b3908860d684e925b106a6807842b0fa104ae8078089035238840ed91c1044241d4095415fa5560cbc18b82fb0eca1c6c8e1829d02be15046a542959d72362414a8ec0856f23e45ec42ab9d021cec3d28e8b25350a7e0c38228839b0aec0e686f70df223cc8938763065e0ae41d94297860e3672140c42b16ad09de2ec93a51ada18dc52b42618d1e407c1248bd7028509363368260848706d43e542358cde4d9a108c3dd1b4507be2d183ea81831b042398475092a01bc0608dad013a087c126829f05ee43520ecc2ef068a46e412185fd0745042e3308663021506de0369268833f146c2ac417d85ce12743ac93cc82f71ccc28b4171925a2d7a0b3c73108c505662c18ec902aa006497741298f2e1cf4083c54912a1039e17d80e681ff19fc267831d2501039e12882c10e563f1a04ac5031e91023e6b28e6f082639ca032c0070bca01940648cbe80cb168c003404d973e46ac6174007877e001c5ab8468800f0efc10880070c8612ac2fd84650b4a187c03e8211000e190c03283df02d20efc25584650c3e025440e804d103e023c6948c82811f20742a683df0122023c33d92eb01ce03fc5408bdb16ce33a4337860f103103fe33d88a71d0e17d484687ab08ee2cfa073ca3713e63a1a047c281182e506c40485451a4240045798217097631ba032c007077e207c02683e306d641a48408435286a2aaa026c0950422001c32185fb0b4a0efc25584650c3e039c026807509ca207c1248465011e0dc487b404d8422001c32184ab0bf60efc232861f012a039c40e83df11b634a48e0851700ca0132073c5a500ea0efc49b84e5103e0924232844101ce207441383df1cae34a48e088ab040a0184338808d1906013427c80ff02fa282c4ef810714f503fe38b82350cde067c62f8ca3136e2afa073c5a5103e09241f1808f0cba05c2047c5310cce34a48e0867101ce07646ff808e81cf290c641817a812b0efc10880070c8607bc16684ab08ca187c2fd85a50a5a09dc04a89370ce21da440f824901ce0f7c0b481290fb20d7c75181b710ca028c030804d09f203fc0ac84171481039e40f83e3059a169412486430c46039c0b382971132269a14bca4302f70b8c14b82ab065d059e285910102ce04aa073c5a50492190c30f85bd0a260b940bd91011c6e039c17f85ec83df08440038643077e12ac23285fb0b4a14b413b86710ed2207c12482b70146034c9e081ef07be0b96a2681591d9a0aac6ff82e305ca315c6238c3f12fe4472172d01f23561d143fa868319d2183c5b342e3978a2eec57d8baf170a13543078e94855720bc14b8bcb23562f145ed835514150a5e3a187450f361fd434182e51a2d05660ac8aa083df084432185fb0b4a0cdc1df84ab08ca187c49b881f049205a407f8cbf173e067e0a58c2e81ff03fc0ac9297020e2584649415995ca052c5594107852e0fdc409814b188d03fe5e28aa117aa0fdc14b40958422001c32183bf095611942fd85a50a5a09dc321861f0d01001e1df807501fe1da42968303000e16046e09159232611942558c12800f0c0c07f8769077e01d40039075001a40549358464801b097c014400782b20c0c9aa824901fe0efc10880751486001c12f881f061a00a471b87d90c6e37bc08393ad13363af400683670ce202540a2c7ab0d061fac39e8797028a2f6430388de828b0ca48d5865709de242204aca431502474c607400d86d6005c00690ed061d00361248e4d022a303a003c30301fe001c3888ea3036d001e0ac830326aa3e4407f852d0ed2084403a83731dca06cc09683ef033e3c042488583239a02eca3f866725da360489580bd082208c40a2800706e2055c0c68be70d020cc400682eb0d5e1c7436e809503de3bbc24c8ede83df03ac1e687f7027e07bc7d140959e0a3d142b28f191e620b7c155400d9b1200346cb834d1b1900360068df11bf238146ea848d012900361fa83cd0dc200346e385651b4900360068a991b9e37b2006c1f10a0600341718df2879b03ac6c14007a45e001a0a2c5bd028a41f484285651f410bae1758054866b085c54042a5899636da0acc303077e18dc9d6846502b2097c80a4159877e0c0c07f8637275a119424480b7014e266c9aa8f910a5a1da4108807500521b6c11580e9220204041ef90ed079a005c0ac8331202a0ab419a814d01e60bac0658b29054a015435786dd027e159478242a581960a9433e841305ce2a647658f3a879b43b49aa9015055a0c3c1b58331197e2c346988d430aca) (ReplayFast.packedGroup 6 0x10440e1802c8073038475d80eb01ea3fcc1db84930186004c3b687710efa442c2258d450d96475c7fc8f571fde01cc6ae939c805b3c2c7f880f51fe6038475d80c31b8600b401d804f0072205a027c0df06ed00ee6e1802b1e163fc400a8f810a063fe40fd803b0b920dda01dc0e11d7600b407a8ff31fe2124c061803b1fea032c3c880548077005413d8f8080731dc43ba910b0d72024c6d9402b9e1600ac06f8ff4805711b407a8ff3002a3e042388e5f0d9e0cdc0de8f570056032c6e1805f1fed00ae0f480e11d7603ac7f880151f0203d47f9802b0dbe1b8437681d703420b4c28f8ff903f635a4258804e805712d40708ebb01d603d47f98ff1092600fc00a8f8100de030c6a28ff91fee07ec02f8dc306ee00b402a81650d5d0056029807f00a6082c0708ebb0186039400a841100563c2c07580390fce1b7c36a8ff721d2370c0c5802d023e13b428c40398a06034a015c015082203d47f98053092a079c03780e11d76030c8748dc3005a031c01d8f5703fa3fec6f380391fe20edc03d902303ae153c3b784030b4e00aa03dc07300260b4c05d84a5009f3ff41708fe6807300548748dc31ff600ec7ab80c7007203d47f98053092a079c0378de71fe201ec1fb804f23621eb4318861b1ff901ee8748ffb00763d5c02780f51fe643a46e180c70072014c24a81e700de1b443d78556809f07f4039801305a602ec2528ffd05b6074a01dcdc3018e038475d802d0072039407a8ff300a612540f3806f0186147c448877322ea1bac360809d0dfa0b4c10f82f91fd218fc8208125055a01ec72f40159fee03b47ab8073002a07f401d945b1b8500ee07a8ff300a612540708ebb0186004c01c802d018e0154357876b0ece013c16980bb094a12847fe8ff1076e205c6da854f0c2a113a00ac05301c23aec0618f0b002a370c01680c700aa1abc24c80d2802b3fdc216820b01ea3fcc00a8e5f090a00ec65840ed9fee014c07a8ff301c23aec06180ed0a3e0da43b98dc30dde439c37081731e16351406940e581c207c475d40539fee3fe46c380bd00a6037c0c78377277e397a029cff9017a038475d80c3002604746e1802d018e015435886bd00a6128c268846d090a07ba029c0c301c23aec7fc811d1b8600b406380550d5e1bac36e86b301ea3fcc6c38ff1092600fc037818f1cbe014c78580eb03c604fc3bd80e50402081c7ab8fef072a4882029cff9031e397c03880bd1962361c7f880f51fe6124c1db80c301c23aec08e8dc3005a031c02a86af0ed60ffc33c86b3007e01bc0098d531aaa081407281e100a607947ab8fef02024c0c6ae835b1ffa0f0c2d4802904621a6407780f123d6137a072c07101ea3fcc249803f00de004c072877a8387004c030418f81c23aec0e2803082df061467240f59fee038475d80c303da397c0c78ff101ea3fd401880c5038a070c7c08f5700be370c1bb82eb0d5e07dc785849902dd07de080823a81eb03d47fb41ed9fee02f40098483011a0efc1f185d10d4502fe00980bf1fed06de6d0838482df089c7fc40319fee00c408ec013017f10d403040319fea038475d80310186370c0b78783017e1abc23684710dd63fcc03a818f1fe206dc7fc87691db23d5c28d8773023a3e020dbc0c30aca12647c080c11e15063e20d90fc82df10441bb80479ff6455c2e185b9077a143c28b84f5008e199a07ac47f01e904760708ebb038603b435786b10dd61af40d080e11d76070c0f681eb1ff23fbc2548d7b036d0306060816f1fed03060fb8013045900560708ebb038a00c40618f0b01d6005436b811f09da3fdc21c850e80773c2c07090e71bce063c7f885671f35005600a80e11d76004c35f8d7508da10c420c81a51f8500560f180e11d7603ac01d81c5006201bc06180131aa635543f386df0dc2442c35e86d50dfe35d408f811d08da13b421883e3034a0ed47fc80c1002907c60de81c50ea6397a07ac49f002603d20f7cd751cbd0336066920083a718fc7f441b79fce19147f4416583d2030c36e86eb0ef645cc99182d3072a0cc41b983a11fdd02fe3c180bf24e503867fb80bd01c104968de93dc81cb0b4c05d84b11ffa06dc7f3402b8bce18fc01540e19f7a13e47fb40df8c763fea069cde71fe1030e0ab80c30a2e3fda061cff7017b10cc7fd407f8aca3fd2029c1e503c63fbc1a98f0a8057168c0e940139a52004c7f880a71dee3fda009c0a3014a029c0158ff51ff215947c08d691cbe030c7f9801301460294053802b1fea15947c08d691cbe03847f4807f01460294053802b1fea15947c08d691cbe036c6e1848f00a602f436287da818700ac7fa85651f0203847f480a3014a029c6b48e5f01b6370c2478053076e11c403f81830d7e1aec3b78767102e153c224407f85623f9a009c0e11fd2036c6e18069007e00ac7fa848f00a602f405380a308da3f9c1df93d705aa11942f480130e42463c39286b30d924f243c181ed1e16055ca278f5680270ac416a83bf007e0aa4982823100263eec6c084e900fe030c0f681f11eae0404785407f8ede1acc1fe807f0a060fa40b28f0a80ff50cc3bf40539fee014c0538ef680a7104401583771fe23fec06e8fe9007e00ac7fa848d01b63e040698e5f00a61af406e8fe901b63e040698e5f00d202f47f382d50d92078c88a81731e15014e03f846d08e2))) (q (ReplayFast.packedGroup 6 0x7c68ab882283df29ec08d8d0083bb15ac10581dd00ee4ea20f6c1ed1296085c4b841ed8436084c4f341bfa04a06fc8d640bd835e02f20f5c3d70e61079e0d584590d5a207c7b785fe83cb027c74141e38bb2092491941e1813e145a0efc2970505076630585430841075e22d8c9f25a5074e3de82572551073e1248272838b138481f92cd035e07141df830714d5071697084c2838719dc95740d3a602034a058c0b11d6903360f280cc818b031499241a18cea3dda0ccc3210e3d06462548490831f4dc43e741358a9604d2096c0fd025906162c68e2a809f19cc027416f83d23d920b5c1ff138900163148004827b04f409541658cd60d2a0b1c5830b1d04e61e886da82674e5409941358c1e11f2092c31d012609f208ec6690d4d03d665f8a41224232b2078cd6d037103be2c193010c0636044e6931081db32dc79a40e582564742070c68b1f2d037e4b9902081a7024c0ac40cf87ae26ca063c73d02c503061c98e9c813f143404f89c6817715d42e3409f87be143404f89c08163002c12a409f8a1a0f6c04f832d049202844af89b10c16268204fc3db0a1a00244e18e53136215cc3058985241e25b2045c4e125b9021e65b80168103046c126405f863a2212027c6791a2d005630787dc80270664155400ba6d6004c1ea800b09c20f841ed803d1b42130c5b0805f0aba1b62009c95d00260054040802707ce1324027858d00be002c261808a809f004c040802707ce132400a804f07da002c26180871c56017c045c4871dce268a043c05f09920c8c00584c3134602942fe408194324dac6c081331e9e002c26186d88027005402783ed26d60f5c6d080131e461f7a009d36b07ae368444e83850b4206d401481df103e020426284cd0c6a32dc2eb801706d6004a040c05f0016130c4d1800b09862c1c0ea808b1a523d3200ac0150c76027c00584c3134602c442e8858802b002c31d84c3013e268c0538f4f0ac2002c31d84c3013e268c583831d0712121c06a91a50c5e013c1f6895d10b214bc2ee84d3112600549f6900306ae064c0b54015825609242d18081002a021c72986830fd61e5c3dc812b09de2b7204fc45b00bf027c1f7404f817625741f7936b01763b94099832312ba017c31d800b098614bc4d1865d0cc2029c44980c110ba0e2458380c7048e09242d1804e818f400c83740c1883a0ad205dc05f0163002c04f8f4f0c76130c32489a2813f4dac058405f8016017c261936b1a521a9404f80b188b6114c22b869f290a36841c0409f9e9e1d2a02fc00b09864dac772895d00be366c0d98133004e0c8c11e824503be0f9c40f84c905de0ea418f835923b6121c4d191d50cb1013e040812b002a021c04f804f12a5027e34487eb0f7a02c44f78b1f013e20f2058c80f16c9021e0508e22809f15dc56e86090c1a0d546864015932a200479480152596013a02fc05f00164dac13480870cc219941238040810f4b4c8e7405f913a0f741f7852f0de6455c287909c80a72c4c56d8b5f04a22f4a015c6b500a5005664a8c8f16462462005c015017e002c0158089039e14a464f402ba6d6005405f80b1058e073c0da863d0fbe0bd400584ad0962131424480b9011214a47a780870456257428d846d00be0464142837f0712031c05d90ed082200ac0608d3080573ab40158d43019e13043c7877d089a1e3415040bb86fe0e2405d83db1c6e04ac77d80d302720a540608f291a6231ec75690c70bd60ada069c12b15b6034c48c8ae081a7394c9678ae2818f0d6413740bb86fe0e2405d82a50182030e19a8c9881831a243f582750f7a1e1c6499051192102ee65f827518c1017e9b581b50fbe08ac1d493030bfa0dac40f865f05e20f3c1ea90f305d243b4287897d12aa017a058c00b0962005426280b91e9e190c16485a301620ea47b440b1a6d6005405f81cf0112002c29480b9098a12c432182c9010e43ac0da8f4f04560464142837f269e0cc42d182650e62179c87f8241116e10cc1ad9048802b114c005852b00ea02c48df8d6a8027004c00a8d30816302c4005852b059244646c040b18016115c2298023290a36c2005d39510620fbc77293951b3e3d3c299852f25721974330866509ce02fc043881f005237bc05d8637061635ac320863d058e2ecc25985fd03b20abc101841b083e0cc4208800b1c6e3cac7ce8ed30162379205dcd9f0a6614bc2739395017e207c1c480871bde3b9401492b90256199432e84d31e9e20c41648e3704be08f4060925b0176030c3218625018e1a243f587f50f2e1d942778d490829031e09582491e5234c406993b3086a031c7248ecd153d031e0958c7b018e0ada069ccfb1a0615cc30285c6818f13bc8c2879d0c0a3f3453a40c38c5e107425940bb817632dc179836b002e4f0c3218e4d1126045476940c1817e367c3a940bf8b0a0b3205ec7f9070902761ee80c88127160c301825f26221184014407f832e0e249f4407b8ce609fc2d9405f826a06444b240558d5a250a029c975130209444b5404f95c21a2c088881913b9011e0f594788077005c01cc36b00633484834402d802a02fa015d013216e16b484c4015913e421a009cff7017a3fdc02380151f0203047f880151f02004c785802d0056140c7fc8ff7030a08940de9225002a3e0472f816f006100ae07a8ff31fe23c2c0158039102e) (q (ReplayFast.packedGroup 6 0x2249d2863d1ced09fe12488ad0282019c418874d0e7a1ef41949289050909ee037806b0f4e4a6c3a686f5028201a448188951b161f4c46281a91075098e037806b0f4e4a6c3a68141128a098c1968903035223146c5889484c701bc03587a72536098c4928273928a23a413989690021098e0a0806700de01a422d8831115a098c044835d1d2250aa122c06f00d61e9c94d82550e9a09ec2c98141112a240c6c5824484f701bc03587a725361bd4034842b04f622843e9884084f710ac0a080671062098c4564255852a095412482ab04fe01bc03587a7253609243a6872911d201a403682bf05f6214442b885f1b16002c13d42ab8e5223a4034806d10e60afc17d885a852b1ca4474806912660a5443993a110b50a56499872911d201a4036827f0dca4e84428427f90de219c037806b0f4e4a6c43a874d0dea05040348d8b0fa621ac3bb882c84ab1bd44a2806b00d2032412a872911d201a4036827f11362cb442d427f8e9a22b46c5806f00d61e9c94d8945019205042c186f511d221fc13f800b254a210213fc2631119024e3fa8765128a11b414a82ab012609fc064893284ff01bc03587a725361d3439e87290dea23a40348249054221d4433908b1b161f4c197886910d638c4416409380de01ac3d382ab253611b43a6827f0492024a13fc141128a0324196892503520a12049c46d0e9a1cf437a8141055e024c8458d8b04fe230476488b281271e9c3a6814111d2019c03688a511160934862809311190abe4568945055601bc03587a7253611b43a6873d0dea05040348d8b1c7a1f4c1948311055e249414281a910890abe0a0806704be04944cb8273106a3c246be8168855711b43a6873d0e5205044a28067122e032412482a110e6226c8458d8b117a049446442a180d201b49e242958f0a0a5448d42878a7a149a0a0c141128a24f4143929c828324f44a28141050f401c3e64141854224e40a08933128a005c2c085df050e0aac037806d206a3d7479280068557177c4a280170cfe01bc036831d07863ad481a4141928a0a8449c806b00de01b40a086470ca6195434187eb0e7a1d343d3893307c23d0c09582490a4e0dec19488a1001622320a0c2a1127201bc03685f90c2224cc4a280170cfe019c2c085df050e17542e58847131201140a042a1928a23a4037806d0ce615ec34185f712661fac30386f5122210ac952884c828301bc0369113028240d214bcd8b11350a5603780690c164b8a131c74d0dea01ac0348d8b04c50a164528d8b119d09ce3d3874d00d601bc12682851b1609ca142c7a70e9a23246c5824c84ff01ac03488330fa622f213dc86b0f4e1cf4394806b00de01a4036824905860ca434a86090c1e195c46888c50a4e495422d88ca84e74a6c465424d80d601bc12642638fa620d212ac86710e61f4c215882c849b226c94d88a0848b23140698906846f11e40b041c380d201b473b416f9b0205463ff89d11ede180209dc1a3027609340088593002e23d491c8d351b020e1a09dc16f027604ac0a893330fd600440e1878918c5070e3d380170346182c12a81c3184206a40bb8c72838708d45c5413b82de0044637816f2666098c0d1801704f61fac3d387e902a205bc008839702ee2fac09d899e82ef4a8412290c28277068c47a801700220e5c1b7817704f60dcc3cf874702a205bc5f485e9047609fc09d92b11e2a2e3c18981c3067a0e2416f82370ffe1c8c3b487551e5a15541cc42638c1605440b7859f0d1e30a20a8c16f17d2004400b81a318ca182c2a1826318fe06a40a88c2284c71a340b7801118ca150c3058be90f5505be0088017034608ec126816f04f6098c953827317ea301c580860b0d1a0e5c4c6821b16e63c1c69d873484e7098c00881a3002e09340b7827b254e068c00b8011072e09cc5fb898b0436249a139c60b0d263dea131c1a3049a05bc47a8011002e098c13982851f4a1fa43a3827e850b0e5c4d6838304360e2473c427384c60044668816f0346065c1318017049a09ec00892a119b5098e0d18017049a05bc13d88f50022182c2a182731f4a1fa43a3839706de05dc13f81972542098c4de427f87060e141c48311064644cc0f2427b91ea08fa139c5430c16068c0b780170352263c33b8e39178905be1398c4704e6302c347816f0c1627da139c16f0c1609cc347859e84e705bc305824d0022005c0d1823b0a863e943f987f50f6e1d9413988b311620e5c4c3821b257e2da42e084b7097a44ec8a083b30aaa38ba139c16f0a86182c0d1824d0022005c1cb836f132e05dc131c13b1aa23dea0b7c1a3049a004400b826304e605bc5ee839706de05dc4c88ae7027610cc797416fa2a21fa43a387eb0ae619cc00b85e9034606f4008823b17fa1d34334838b218a203479c8409063208dc26d86f102dd098e1268011002e068c131827397ea30cc1cb838b277226b2131c24d0022005c0d18009186e2fec1cb856d1361095633a92c91c1d0936095894900221a243f587970256332488e8cd0848b065c22089d08477451411d85b5001224ec5ea423b8476451450542418b2609a211fc4e10d863684025423b8c1a259a113ca4f042e31b2112d0a91d3211c4858421f804e16441dc4115822a3aaa109c7030971025e03a8073012e233483c42038ae6108a0fec5ef1a2d07de11f8f7d2231) (ReplayFast.packedGroup 6 0x341c62b8a8117b6030c0e341b7885608da0c1d31124aa212c976417f8d1a49ba0a0c1410fd61a246834141863a08cc4248d050256332430387b90cde2eea065c0d1091e032a09fc605046903ae5418a851392016454440dd8016050204ec1850b0219fc18e8667013a060c931813f178d027604e88e7030a160433f831d0cce02740bf9263027e011428792dd02d203d406e80ea827f097c18f40eb94d2448467840dd8ab204ac21585b7063a199c26983730d121fa43cf87eb0f4e0cc433a80dd0a9e1424775852301d607a4447819702ae4fa409f84af07121b7c41e86ed244106160c281b6837330c48908a1c836f41b4087817f03631a243f5873d034346ac430410f813a239c0bf86890fd61cf44cc8249235606140d0930107c24ec446988c7021e20da0d0c99904be133a0c2c09d02d1060e473809d87be04ac2c0818302fe027412f83df0d121fac39e824906520c4432b865123560f7433f87970cd21ee488184ef11d624249318045198638440d0846f1991060e88183df02fe1a243f5873d013a0924194864b0cae19441ee8797025621e471c417f82fe0f7c2c0817f133219fc2ef83d91e220a9c9c08559217242141a08ebe82ff1a2409587eb0f2e2f1488e8bba82e71a243f586690f72056e34680c6804f0c74931881f004e01120aac39b0eae032a0a0c26906590006000916c823b00048c1411580021b1a07cc0010d91032e00091b0818b00048af404790da062c4e3403f8b020a8c21785810bc204540ea8003008e41cc0c280f9007e10fa023c115023900fe2f080031bd210b483e803f20f212ac108403f819612342f0803f0822169c6da83b70eda1dc43b7877d0d7a442c062830506a201cc8139069008e3d9a062c3df0bc2160433f8e0d028235f41b280710a363a14224818300f203120a0c33101d2041408493fb1e5e3d9c76a81e902b604fa08ec5e10b0206141ee867f26020f4c1828045077104562f089d281f317844e9884681b707b411d8956819b3cf4a4240c79a4a02665e780cd16b202648a28d1c813302640668b59018e32d41ef83dd19ee441c06d4099813234742e88cf702561e2468540cd813234740668cf701f210ac08a40f9819a33dc07c8115a24229c207cc0991a3a032412480f9261a312a07cc0991a3a032412480cd20ba336c7648c031a46181c08e40cd8132347406383df1969026604c80c7196a033467b928707b6336a063cad91a4a1a243f587f50e7a1d9406e8d1d018e30445e782570bb646ac1e4810d18962d6418e83851e6a32247e9838912b64a1c99c8d6d19b6082c97d81b8818f037468e8ad91a4a1a2406387ea81bb34943448bcf0fe61edc2088c8902d229c48908ecf19ee0f8466d40c7818e2f3a06dc4ed14e2295404040cd95b22f3c12b8d251dc2195c42a409380c6024c0bf908081270184031815701b63e8406e9047277e3a1476a939701f236b43608701019a41a40498f2f251e0cc4583409382e64202047c5131da501ee25188b480df090c1c2406d885609da035c37100cd01a60d781110d8606da033c12f0452084c08a403d89fe50346984001928a00043f5803c800300044a2803d8d0619d44914001915a00043a688d6800300040aa894501261e14394806f00d201b401e80c900ce1b94437860b0d09019e3c2806f00d221dc6de8906807b1cf439481410492099c197810d258200f41ec8067012211ac1dc40678b46070a01ec8770542241a000c155012600041f082688003024c1ea8093007a0c4c32a894500ce000403584830eb603ec014899900f6023a035c14100ce01ac037806d1eb6180c07d86ac811f06c44a240018002120c04741b180222302047c06f00da3f041938ec2800301a40368e59064e000203dc945028224842c8831f0bfe09ac49c861100f500f64a280930fe21f240a0806707c200f43308bc70bfe2484308826b011e0c7c49c86730f4224ca047c945002224ca01ec09307b6019c12681550fd20504034806d04aa39ac3ad803d0356079c40f83490dcd00f60a0806900de01b473884550e7a23a4195810d09f6019c1268ef707c20f6c01e90e50eb639ac04786e70d5a0cec01481b9048e07fc0fa85cf1d5e39b472583ab1cd1023e03680690eb63ba471a8a991ce639ac39e832b0362098c725822b01b6061c0478d6502b626aa131c06d00d239ac13185030ab639d2131c06900da0af4a0b8d6484ab05044a2866900ce01ac037806d0906477c6ab8f5b0c0640cc9e385710b121ab47c689390b7e06ac0808673205a469478b86a11ba6140415e424d87aa36820aac8e901261fd43b2873d0282019c0aa8459078e0504033883111d20914124832f06520434188838506fe3f4c1c483af04164bec078415582821cf40498945048a05540d4832d04920ca432a864b12660bf4488415591d21fd43b28141049a09244ad866302a909360a0873d0126251412287a70652195c1268255120205dc4814255a50e2512126c06b00de241c1438924848b0564124832906220f84119c0d304f9024e3a686f5028223a40338093048a23f414b88c91062093448b842b04650936122809311fa09543fa8765122a226c3d3873d128a01ac037827304920ca43dd86570d2a149a122c09304aa1fd43b287a70dea01ac037806900da4a6c122826304f609fc12687d31082))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc12c40818a920202013c5cd1afe03bc01340f38d121fac09580d98cd21ee4348868b0e6a2f62060c323070902b60c48092814f3ce427582dd2259028e85490b90a3e3dca045c68d1185021e33b8673111213c48908a1680d73a842b4406781260a3a02fca210c122792022cd3d053e34fa01fc00724a900f633c86b68073000c334868901921fac3f68249007200ec41487dd0e6a2e0a01dc73d0d1e46ac7584039806e03241248003004e19a4018810f1ca600e40a59451187500e634482130fd500de11a931300062f6c62b901f04924bba018c12b1d7a1a2406487eb04921cf43dc8edd23560cbc2f986070371009e001836b002e17341d180308037156400185cd1afe009c05a8207040a08040fd80b7014602a400d82ad036e00dc00b8185051609e41b385ab0cb616949178eb3059a190429a8007026238ec23680610a1e208c0ae40378ab2009c05481b7000617346bf80b5040e081405b801b006e00ec14580390b56361464f403b8b9a35fc2c080450ea6379c33f82cd0512205201bc559004e02a400185cd1afe081c00d80370b02011433f8038806f009c05b80a9006e103492b8025137500de2e6802704f202dc6988d7f016a0a2c2ac8207040a08040518b0b06d616ac29a81311c76018402f40278036000c2e68d7f228e15649a485610b9202e425684b120e206dc14580270cc2196c29087d906ce00ea013c5cd0b92158425886431afe000c05c84ad20e20a2c2ac9349036e12a401f8d2900360ab42d28045049246f402086710d02121c290881b06621f6401383df025600dc6988ead029a350c0608471044d00de75e8144804f0cc41248ebd00c2009c34487eb0fe61edc109814b105204bc4a98c1f0c0e309a013ccbf054a089c25d814c80374d2400d83710b9a019a00dc03f0ab234a42e686630b4a0924001801b004e018401b8205249e172414781f4806f064c746818a804f26ec07e81031c99006e00d830506d5006e03081b706d60d0c27283d90421000e01385cd00364d242ac803f000600f404380370c3a12c40db837116163e847d3908101ee078201bc01b0ab2009c2e68d7f2692198c18e83250b4a005c0668d81001a00dc1ec806a8007006c9a48002804f006c01f80268007022c33183251376000a045c5cd1afe157430e85c9095a12c483889b4807f07ec6948559269206dc115402780361564013934913760c9427481b50aba1482013c01b0ab2002c01f80ad004d021e6b385d709621872013c01b0ab2002c69481a50b9a022c01f819109622d04321853521da06d46d7802680bf143c6874027836a17342d2800d07b243cc108850f032a4c0c1a78347004d00fe2ac808b1b46327a01ec5cd095a158430e80a90cbe0c944dd8f1122ad006e2e6803d007e000c00d8f110cbe19fc02f83bd221e02e42fe405f86d6005c99685d70c4a3cfc04980f2803700f401f85cd0036017c04383d91975021e9ae85cd0b4a0e0c6d0800d021246da02fc01b002e173401f9157007a16941f78d7f1e7a2c1c83d806100be021c1d48a8b1c9e476432140879e7a021a02fcb071e7a008401283d903d652b4268864302d201ac6bd8210803700fc2e6803d063a3cd400d83d907860d2476d401b863a498c2e685a5001a0e140d58109020203ec45b805f00c2006c0c5806782f6420202fc30d27b63acc16640038b9a35fc001828d063a26d2001c5cd1afe000c98d837f103e0ef417840038b9a16940018d7f24c60c7433f809d1c1a133c07f8dc927f60424082842b070245dc67a8066807f173401e85a51afe0f4c02f881f216a456c8bb803e80bf17346bf805f1dca04ca02fc0d90b9a00f4053840507be0f7420883ef055a05040ea8de7083e05d433f809d007e16dc02f84ff00d60d1c0c681570d9e11120eac1d502eb005c1b5851c82833bdc21a85d703aa18dc00b836b01e750d457240d987a60362053c3d3014e036644089bb1b424d0a053c5cd07a60f741f78d7f01b2029c79e8b07081e023472783a9010f02a44298da1010d029e2e683ef1afe498c4dd80a7036a39f2053d263007a03641ce839f06c226ec18e85cd0b4a03cc39b866702123954053864281e717341ee9263073a0e7c1b0831d08220fbc156835b01e60c3479f92e90c6e006c259841b083e08940ae40f38cb2320a06cc3d3103d029e9ed8174807b2e9c01e86370b420b2201ec66107de14bc01e8f3d066202dc05380b90712198c99685810b9a0ab406c915709420f744dd864305ea08dc1248e55237a04040d580fb04560f7c0a08e63042a03cc9c082750e1228da10ac62d1806085211bcc0301920f7c5378e63042b326411a90c681b3029c2598641098e13140b485a1011a0b4201ec663265a160432d866107de17346bf8215261214bc0438d6b0c8600f465b80d90b420b4201ec0170079021e10a932d01460e7c043803d852200f211acce90c0e34ca109c6691d7a2db45ec928d0f71084628788f083eb32c465f8fa50fd61cf402641ed9dd63ecc74b928f1e8d07a63f987b70fd61cf48d58c29025f30bc61d8ecf1445023e1b8812f011d071e98089cc8163002c05883ef08a215742ad401b9c323a6c00d838483870c348f74175838e070c317837119064e2418e80cf028e20fc1ee8e9b00c2143c0ba818c8387070c0e3c3e11905070e124826d018e) (ReplayFast.packedGroup 6 0x85c8d58148805f116c017875d017104ce164802282631a243f5879701c2095c6dd4129959e04a44ed41198d121fac07092c103a604641ed8ad30fd6164c094814a8233038434487eb0f7a008c2ec82492551023e447808e81fb095c55840e181fa038400888af0262116c005802f0173497c020c11900824b64969801903ae1f648a3865b017209bc1b3413181c203f4091c0c70d121fac3d380db978a05dc06d40098046164c00440fd8046038434487eb0b26048c063820d1776002600480fc8247116c0448487115e18d411040e18d121fac3de8db917b10376057824e81b7282c5c290831789034e29780c6819719d4482405da6ea0f5427281310b2d008e11d8023163a3b5c11d873d15f64e3c54a40238b2608ec02e80230256150c29c8545018e4dd411f937511aa27a2011c023027608ec30c80cb018e182c0058b3e81971a243fa87650fe61edc374833106e62c944bc92bf2772432410d80d105b201ac1e281f30aa2055202ec13b0d121fd43b287f30f6e1fac19885930476008c334805d01c2044406d837313e225dc590887d075e0ecc30b92bf05b207cc90b80ca80bb044411d805d1299008e0118241065a002c11d86890fe61edc6eb89f511de2c9202ec59301b9008e01180d304762d22011c127267e04ec08881c50ab2082402e83d5026e0e740dd80230b220e1c2f68455010a226202ec6890fda01743f540d381a613b411d878102460574099412393d2448457640d3910204440698189018e06bc09186c3018200a20c4c4ed0256146c629817281a71a243f5879701a50616305859c82eb0f6c10f81e480d301a4140416f818e1a243f68669091605cc6628b190a764cbc561415d8d121fac3cb823b13ea2bec5a4811b24a505369208a0882974a14505414984e2287a0a2c0451a8d05063d890828267002c06341318ae2395a081c8bf235503ae5ed831518ad029e29c87d7175615a2045cfa5225e05da043d2631e6a03b46ae856280b7005c02d8583010e1734013910306d60e8c2f890690e0e41ca043c05b0116040c2ef8169010e1a0c3f587970e7a029c06382711b762d240988bbb21163012053c05b0206177c2c185f1014e21c42d182ed011605a4095804d0016116c6e58487112618cc9df8309067222e41e080eb0572254a098c2511775040e881805b014e022c4538d630492227434180c70fd61e5c1388f26814f016c04592ed24a9022e02d808b0b462662045c08b2206005a045c05b002e0f845ab836b007d0176063868d0cd2314c4a9848b26c20f2459f405b8276324402d805d182a2f4c5af89350cee022c00b85e90cd24bd47bf8deb0fd61fa43fa87ed006a09443a687470eca029c628823f018e05fc39c82b902060eb203ec08b1829017660a805d00fa2f4c7bf8d3b090101f600b8389283e0dfc191832502dd016e02d808b142a2ddc8908c0080b732445e9801700b601f497a87eb0f2e33f45af854719c2034e3bb8271018d01f6a0f80170bd24bd43f587e90fea1cf43a687470eca3d8c7ba8035182a0eb433b880b0526029c628405b80b6507c97a87eb0fea1cf43b28f631a760eb202dd2f50fd633f400b81a9041a031a025c0c7220600fe2c185ff1ac6160c03e803f05e604c41ef889d2602188431b9485028204cc0ff8f25015e034c1be804b01220514a1a805b1f4d05169cb8a94828314c46c883a324260d8c0a4869c807f227401f41338a5a4952098d3ad0b0617c4026863500cd04be980883101a50456a4281ff0a61043e02c82cc821301641674105816202242c293a482070e2409b40fd81120f6c0808f0d01fe145c04481011e1a03fc1ed938b009a221c5e482cd0bce018c31c84d881f73b2400140f78c1a24a2045c3310346022c64840998b22008c19180c100323df2045c3310346022c19682491efe2f4a045c67725860cc40d18bd3011629dc00b86770e7a1d34845824901ae507c62881bf1525022e19881a314ee19a45af80f701321a1c3f587f50e7a022c3b28bd321160ae480240f78662068c07b800b18a2070456d40f78662005c88183310346349a07ac0d1043215ba041c4e1009501660418f35063a32dc1c288d903561ab2026c0f5197205a407a8cb9009a04ac1f08e1a809b32fc02680590cd21c5c34487eb0f7232f43048b3280b332fc07a8cb9009a19a438b80030d121fac39e87b900b2181c07b80c91856260c5cb40f788560f8407b405980062f6461691ab049203241f085d91952016451e40f5809a32fc33487170d121fb407a87dd0c0a32f207accbf009a1a243f58feb17b24cbc560404d81ea29042a2804d197e1c5c07a8a4119721a2463087f50eca1fcc3db87ed0cd21f743058cb10cea23dc10b913d11de3d042b781f30aa60b64068811481eb32fc02680f5197203ec07e837916660414081845b044218d4a154105997e1a243f5879704e232b2081c6890fd61cf43de81e3173503f659980891e1a040407f80fc82030c2c9d240fd81123e2c28b942b08b603f207fc127113103f61b8833281f732fc0268cb90d121fac38b836d194903d611d8cb8809b32fc33487170d121fd43f68765009a05a45cf8ac101ea386c00a8a411552316207ac16907c203d2026cb9f166632fc34487eb0e7a160c2e685a50492013465f86890fd61cf40b4824501e903de07a8b9e81df)) (q (ReplayFast.packedGroup 6 0x7240cb86d2802f00cc01d801f004200c41f0801f0042005c5119121187d005e019809d0076007c0108031007217346bf80170d121fd43b287eb0e7a46ac8d682491e861694331865b007a3a0463e8d490712223c48e80cf028e3be41b3403d8066027401d801f004200c401c85cd0d121fac39e91ab049216942b88f43235a1fa40f78a5f007a29a201cc6890fd61cf41f080391f8e27d43f5873d1d022d2201cc05f22422c443048c3c80631a243f5873d0cd200e40a98af701c200c2010c01f007600cc001802100e22bdc8b5811b117618243078a4c80e3000c34487eb0f2e002c063925300e227d43048a7e80e3046c035d29117b100860198003003e00ec34487f50eca027401083e118fa01ac10b91c3169101ae4f5860914b50086019800311c600ea00fc033003e000c088401f806600ec34487eb0e7a007c21585d10192242412491ab0c4d007e019816900761a243f5873d003e0f74064815313062bda00fc0330076007c276829d02d21a5400b86890fd61e9c3cb842b036e26ec063831b067e13b40cc819723963c8468a401f853a05a434a86890fd61e5c039801f004201c403a80a901560f74938864f0636006c09c9353018e025c92980a3030e3d6201dc033013a00ec03586890fd61cf433481730f7224fc0db810480d71744095403b8d121fac0198669020e028406482490ff603cc01d80d9105201ac31640d98d1203643f540a18d121fac33480a102e61ee40058ebc8143028409541078d121fac334800300723af43dc83e102550416328868b16ca4aac6fe40a187c200ca035c5a310c606cc2708eb516c2327c2e484b111d900ce00480a114ee151401986890fda0024711866902e21f72019c0a1013a002453b81050066085c6484033801234447118bd31342391c1ed804d1a561a243f987b70fd61d3439e86f50c0e151449782ad00d615bc2a6857f0aa6155425f8b61103a31440cb8c9110720c543c980330e15041600487ee82072d7c7e38bd281fb002458b8c250c262e02073c009163e3f1c5c840a1802e028407e810500120c74081868901ce1faa082c017063a0412081c12b01060aca07ec0fd0142002462886890fd61cf4004810317a503f606f86890fd60024073ce230cd2391c3dc40df8012447a065c0090436470c5af40a182221a243f58009013a032c23680a10f2a037c6278609162d037e34487eb0e7a00247e38b5e81431fac0048e23013a19a43dc80a101be3242050c009162e02845c040df801234ac5af80e717a5032e0048e230cd22ce488f87b881431fac39e800902be3f1c612409d820e028404e81110cd22b8c54a89df04723b5a04ec0df1542013407e85e901420dcc0b4805b13be032c198868913321fc43f987f51576092404e8ad70f921edc3b28ee1227a2b7c72988ef0caa0fdc0be85b081bf2aec0838a9501fa160c98080a10cd201a41ee809113be2b2c10b80df00f20512083c107014203f409780c701162b5a083c0a1000603f60048ada8143002456d8aa101421a243f5873d156603868d582491331028655080a10197277c8908ad2814310ac064824915421a243f5873d23562aca02ec069022100be1ee805a8047138427186610771002634487eb0f7a0024223864d06d900260048c6f00ba002461d8009005e008c668813b063a19d434187eb0f4e1fb43fa80a1018e020c7e68a508143002433481770f4605fa02ec00900ba334433a814f159501760048bae805f04ec34487eb0f7a00bc1248009030a31bc004802f04921a243f587bd00ba061440787970e7a008c4898baf19ce041c8d5832914a230ec32580591e6a253c16640618d121fac39e91ab0371017634487eb005e0924050800906da3322017c12b001200bc495913b12922b2a017c02f00120cb434487eb0e7a18143058baf19ce2b2c9c781a9187500be0118009274e1a243f5873d0fda164c33480c702de16bc0178baf15964e3c61d402f8c0a008c196810919cd004661b91ab1751002601186890fd603849608249059200bc00886890fd603840e987bd1b720c7400487f50eca0bd41bf8389075a2ada017c6890fd61ef46dc80e100c21a543dd86890fd64cbc004873d0046032c09480110d121fac39e80e100461ef400480610d2a1eec065802f07e6017433f854514f1032e08180fc80c301840048ebc80c3002434487eb00c22eb43028c5480c31a243f580e1027e1a243f5873d01c246ac12b800915c500be00480e10d121fac39e87e9018e312401791ab00c2046406585951a35046601780e10d121fac39e91ab04ae2b5a030c539018d00be070806104ae008c34487eb001200bc6248119156218144a94119818e14fc4e740618d121fac00487bd101e3152017c089005e0b3a004c0e100121a243f5802f84924b02004c023005e00242ec808e801300bc1b8811900120f5403180610172048431f8517210104860268517072102e620590fd24bd018628b822905322092017c02301720b2432080092206008c0088119061a021c02680e10d121fac2c985e722ae019c030802f03a64b040f880c70ab2060458687190a0a0c9c09084db15ad02e608c8011004604cc18685d90172021e931910301da021c22c85bf0263115431084c5096502e617a80e100221a243fa87650fd61e5c39e802f018e09c463e83b30262) (q (ReplayFast.packedGroup 6 0xe9c3a482ef274a0b248c090f10876109401680ca800303a477d802f0d1603843028083017e03ac00080fd009903ae2a68b610149000601780e91df603843028083017e1a2c97587e30f821a5c37d8107000203aa083d2b3013d000601792e7021a0964407819719b20002075c0a50082031c075802e81fb4bac3fe87b727260dd406740bf81d200bc070808300163ee448c40838106022407e800b0ab20fbc05f40fd810603a401780fd01c104160d680c6820700bc07ec051007603be18a85d9049242ca041c02f01d20384302808301de017c04e803b00a202a413040ef80b603a477d80ef008200bc06380a52411020e01d802f01d2038430280830d16037c054926501e7095c031408381d23bec0178041063a020c06380a501d7136c871805a81d30f842e8803681cf085c0e6400180020532070c0011a59037e00080ea806f000401b40478002011a06dc001138d036600081fc819f000411340c38002030a065c0011a6103260008812815b000440240a980021f1a053c0011085029600084fe814700044ca40a1800234e204ec0011a41025e000845c812b0004794409380022432045c001128d01f6000894080e30004622406b80022f0a034c00118d9019e0008b9280cb00045dc406380022b92030c00116cd017e0008c9880b7000467440518002315a020c0011a2d00fe0008c1a807b0004683403b80022f6a01cc001146900ce0008a80806300045a7402f800234ca015c001153d007e0008ab880330004533401780022b4200ac00114b9004683a80c6800f13840634001802e001c0008dff0021002631187e480030044003801704a600040048015003e349c6288bd319c219cc8a883150fd61fcc9c687a70f6e04342bf80c70a7a0dd40268009192224d40638011002e006467e81751a22086c2e040198022135c0534001801200542888011000e007c00b809d1a4e24bc6288bd319c2447c648867322a20c543d587eb0fe21fa49c6873d0f3e20e48d582490496344400c854d0b82448c105820f096e14541c6800080330b2431b8bc907a100062a184df224611bc25e800109ba15f41fc83ba800f005400880170d121fac39e8797003200ac2c1829d10fe0a0421586030bfe001c124812b0446134c2778bca80571a243f5873d013a00240818009002a314200cc0170022174400f802f07b61aa4015803126ea247c00c40318012007c72985e7009a031c2bf85590a7200c2017c0110ba21a243f68669005e031c39c817e806342e484f9123015a509a017c0170022174401781631a6a48e46c086028057007c2f3804d04d202741b880631fa237a4028802a805f00442e88009002a144434487f50eca1fac39e809d0cd216ec06f87b9076203f406580e6802b005c00a80111d924c0403440158022005c00481a9018e022c6884011802e00440189301002a0cb40178125004d00be0178015065a092401981e90d1100ce0088031002e4c041ef80150b9a060c1968249036200ba00ac03107ba00c400885cd013a005c01883e1003e3e3c3fa87650fe61edc3f5879702564c0400880cf01d2160c2f880151ca6143c6f18c7d213a42040ab825d06d6201c10b8f41227a23bc7a4856f06020be40f9848f012a0472018c02f0012141c34487eb0e7a00c4017801f0012349c53b8c51192234448d581130492270419683db07aa01342f3840b07ee41cc84e8187042e3ea2018c0310d121fd40048011063a29dc7e68c90805f00245e98017002200bc0978122805f00bc00f8bd50ce62e54505821715260e242a28017002217346bf93010d121fac3d3879701b62f14063911d0b8201045dd854d000e4ae2017c00917a6007c04e802f170a2dec5ea81c1172900be0138010802b09c400c80c68023004457d8011003e3e3c3fa8765013a282c5548b948023005400880090a0d0056008801500122d7a00ac01104d20cb41ed86890fd61cf400f85e70012005c04e82511f8e0054005857f0ab23f8a00ac3d507b601342df8c4d1fb60fdc62040118072027412880110d121fac39e802f07c20682008c02f013a00e41288017003e19a401983df009a1a249d687eb0fda184439e91ab065220a432a8651002a00443878c32806700bc04e803904a219a409586890fd61fb439e83290ca20054030402f813a00e412886690d121fac3fa87ed0e7a1d941948651007600bc0958015065a1fec00b809d18de0a0c1c4803300ca4952019c41107c500be01d832d0ff600e404e8251005e1a243f5873d065e043400b9301003e0f7c02683fb007a264c27092e707d205ec914800708be0d241ad8033196d00f601d832d0ff6225c00b403b8072002c06383e1013a094434487eb0e7a0ca4325832f0076046c4858c7c80771a243f5879704e2297a017c36b002e007c017805b0bca00fc5ab403980720f845a4912113e900e6196803b007204aa01dc32d0492007c7c787eb0e7a1e5c1948657007213bc5a440398492007c00b8f8f0fd61cf4197810d1d461fec2c1930107be013402d83fb16ae264c27092e707d20e1c0bd8007275a117c08a834924b202bc019c06701262672018c00900f900862c49371014a02d41e5401fa206005e019803b0d2a007c0108031002e01ac1f085cd1afe006c34487f50eca1fac37a8a0b172a085c1d982f505920b34124807704da) (ReplayFast.packedGroup 6 0x1aa00bc085002d009e01380031e69025e59e803e811f01bc038408780de497a042c087007901b6017809501750196029910480bb134c003854f0a721aaa015c66f0a8644d408681dd09f6041c0164029804a220402e800b804a00a4346802b00ca023c070860d00161a3432a80678c1a24a401d402b805201ec033803d09ae04ac0128111011e0384306866b005625ec92f402b8196019c01e812b00521a34070808f040601b4015406787b600a40128111033e019c8ab8131005201ec0cf83db004a220408880970b2203042ff81a703ce4c540c7862f010a03fc498409787aa22040dd4067804a440c0884065825600940888539027a019c03280c11c4e3f82047c02500c101b6014853b0d1a01b4039d41301c101b6012888100b900a60338881004a0444014806d00e601c42588a9c80530094088806501823684014861d00210196032806b00e1023603d804101b22382012c02500ce000c1c1402581f603843468539011e00bc046805b0c16000c1bf8f3307060c443108623034e073c012408f811e023402d408f8bd203ec07080830cd600f426b807b21c501ce0338072811b000c389885d110202340448e4f011e02c41f783250ed210f46b08e20811f22040448e4f0856269424380b7034e13240ed8e211b520b2a046c0030e2602fa043c03b023600ca03fc00709f501ee2a78040809b12fc026407587ee0132039c533018d01c629a80c680df116c063406d88be031a035c461018d019e0d780c680cb139c063405989d2031a024c07300f5011e29c89ae80731a3c2e24017937201fc40c40158a8a00ca006c06b00e20c54035809b0031002e02985c68007000c005800100bd002e001800d0016440c065801524c60e7c18e83850466065c0708573002e0b34167830d1ad6092405786010882117c0638e65014a14946bc87a8802f000c006800b002a0c741c2839d073e498c02c92ef10420b1c00b81b500de1c1419d823d009218bc074401780060034005801524c60164977831d04660e741cf8cea802b000c006800b1e7a2c1c0668015011a06a49eb8150802b000c79e800d0016393c16785fd0cc60df4301881d004e059a005d1030196002c1ed801502b6005c043824902a201d401380e10ae601b47dc85c6801b000c00683db002e0054043815100ea009c036809904c900561869306801b003418e823300110036013800980aa0382001c009001a000c0ac80e100aa0034001815901c20e2400a804701e600ea00ac0032206032c006815905920bd4731800902560e2401c80e102560592001c02f0d16000c00480a7001a0b24167807706160c3417a93a700ca00542fe80cd0cca0df41f78536802b32dc00a8191017901960528009005e0034164855908ce18dc31e82d6805b12ec026400d80120e24006802d0b9a4c040c1402d8492011c070802d00ab182c02d40478ca2056c01d805f0e7e06a4061402da206032c0708573049204ac2e34025a4ca00ea006c389001209240178003012a029c012800d035e49ea006c02d02d6003201cd0c700d100b601c8384804b0384731812b004a1c9c016403980060c8c132400d818e000c00480a7012a04ac1c28197014a025c2918e17007500260058009001a03ec71093a5271605ac32080fc801b003401c80032716002c6b6873103ee00a201cc00d005e000c07086051cc6002c063868d02560e2416482f500cd0056731812b07120c741c28697218e065c37d803911ca072a006c00d07ba4e2c00a81c301ae0e7c06e80ec802b00341ee938b08b2002400a86650cbe198c18e8325025a17fc46c8b070e9e0bcc93a836b008d00561ee800b1fa603c41c2400d80160024156801501c2173400183d724aa358c98081c7275a023c00683311f5e051c4ec84830a1e02940f640158016031c1c48055005e440c0658573002a005c124859b0f861e6c13840178386021c06b401598fa00540328217075e1d7c0e9801680ab0e242f4805480cf431c02f40558016031c7dc802f0d16000c05f80e11df618143ee87991df609c4016cc7d10320052012c0cf23a201a2004c1f900122a2c01681f900120c34012820b07124f5407d805501c23bec033802f012a020c30280e4805b07e4004830d004a0bd41c493d5005a015618e9263015e2f241c2860103563602016c0fb01c200bc04a80830c0a04ac0a1805e804b1de4004c1f901d60154075800903f2038490980a1274a0b241248a2d1792029c041803b02561002004c1f9001203ec06a40098b9a00240fc810901c608b4115817902da10ac9c484f302d20e9c1d18749137e26ec17793ad0692074401284790216006c2ea840f014a5034065400983f200b407581090b9a07e4075800900ab38641d34009815600240fc80eb27120a6c1d38ca7010601541cb8d34815703ac0fc83a7274a3862004c12b01c207e407583a305360e9c65387490156386416482491f0600bc02a888300110426909864281d707e407580d581aa08aa075c0eb03f2042411680d581aa0b32084d3891b523cf408780fb005e020c095891901c103f603680b1285503ae07d80fc805b07e4071822b005a03ec07580fd9c9e0b240e8927a81d707e4071822b005a03ec9c484f306c23a946ec83eb0c02020a016c02d03f20e9c177863b01d350d4031402d83f2038c115938909e6)))) (q (q (ReplayFast.packedGroup 5 0x64005801f013a00c401d80e10cd6016c3058ef100be002401f401f8032009c00183ed0106008c00f867f24be162430f86e30ba609942f1863d0d460b4200fc0030032009c041804100560064005803b0142038403481d9003d00ae07080550006032c02780e10ae60064011803b00620c5400580a10cd6016c05484fd005500c600c800b00a1009e00c800b00a200ec03080e104b6009c00183db0c1a02a480f402780760c54070806104b6009c859802e804f440c064401da5f2032a00cc03b003a005400c80e100b6182c079901e8033006401340298cd61f8c3e08de100ae129c2e3880f01a215e436640278052007439c801501c2000c02f805b00660184029807900da440c06585730e1a171c2cc872d08821a343e183ab000e009a014c01d0e720054030805300be038403691030196077c03140278df23e24038401d803a009c03080e10c1a014c2ce4027803a1efc013801501c219ac7308060804f000c1ed868d012a021c064401d80060f6c070803b0032017c064803300c64e3c4018743005e1edc00d807b11dd006e0028013800e01bc64f801180de001c069400d816a44fa004c10d0d1e00e45d591d0800700ec004803d0256000c731868f0ffa1e6c88e80408013002401480508013000c01e80810065000e00180090c1e0182004c00d00b5000e0068013000600bc05386070126006c01b801102c1000e00c800d00120924001869500760c5419487430f36010401e811b25ed000e001801d271218dc19d4009a8960022001c0330026003402d800d0c1603842e681690006012c425837106d604140cc401380020144006805b007a182c30380e1005e00ec0098dff006500360138031001a0384302802f0d2a00ec18a803d19424944019810d022e022408080db1e1a2262018c00d01c2183400c8060804f0034070860d00c100660008050801b10ac006803b008200f4019811b01660142006c00d005e18240008060801b0f74287842b001a0f5c05c8027004a440c01d80cb015a01d400c402780de4952012c07b033e426a00cc6950d2200c400c8c850236039a006c583085617341ee9103004e455c2d2850f0196092484e80ad00ea003200bc197088201c2007c6d5231e150c778901f006a027c06d831509da1a3c0de92b707be047c26980e1001e067486880f705523532001c05910964b72000c00300be000400b8025004e0384001802f0c0a025400a806b0075005e02f80250066009c0708003005e181404a866b002d01ae04280968007009c0709103019615cc0018f3506fe0c9401287ff26ba19ac03580d725dd01ae32f83110cca110400a8e01011a) (q (ReplayFast.packedGroup 4 0x28402f80e10cd60144002805b0c16150c1d287a50d2e1d440018041011601f4004800d01b6027c093881100fe01745e3803b01be01ec3f09379088608c40a191d12496019c0cd8428801b017c070866b27c5002600280e1001200040058739002a016c0328015000a1ce4070864d0186014c6bc802d0f6a15ba004c0a1000a038401d806303b2016a002c00d00c2002401d80050d1a0054039400d801201040198001000a002402880c3028100160098003000a00040038009014601bc00880711a52003402489a2802700240018005000200ec00a80e100c2014c0619413281202543da80430021001601d80a10006001c00480e10cd6017c01980510186001440c822f0c0a065c047802e800b000c02083db0012030c028803300fa017c00c82ad01420054070866b071e0e34002802f0c0a407c46e8ea71bee095c2a9804d0189001600480c300060f6c002806f24be004c8ab8e9b0bce3ea200cc0a10012038400a941300c1002601d800b01c20144004802f01de272c030400980060f6c00580df00a202840028009011204042038f0d002603fc28b80248013000c070806100a6183407b91ab0a721d0400d87c1003a0382002c0190016009c004808900060f6c070810301920014010801b01fe067c03d851706e241fa004c05b0a86) (ReplayFast.packedGroup 3 0x2c3468091008a34f469f807f02f208a2005c2ad00a600240618033002a0384002805b0c1601f402f866b0ffa474437c878b17a204d425b80288013017c005805101420384002805b0c1601f4335854306da1a5c3af87b30e8a00341c7838d00220ecc00492bf01ea12dc01d938f28260312004c01100160034028805f071a0e3c05080e10cd6001402d860b0a860e943d28003008201f400480db013e049c408807f00ba00ec0078047088612f407c401180160034028805f071a0e3c05080e10cd6001402d860b0a860e943d28003008201f4004821b043a036c04f8127102201fc02e803b001e110c07c400d8016))) (q (ReplayFast.packedGroup 2 0xcc337802d00f205146fb400d80060f7c002400b80061744002400980c2183c02d4007800a0f8400140058006002c030800100a200240198041002a0384335800500b6182c05083a50f4a420c003805f1d4e0bd43fe878b0df2003403b82cc801b1e4c00b847a801700240618033000a016c00182ad00f2) (q (ReplayFast.packedGroup 1 0x41f0805a800300540038005005a000401980c300a215bc3d9803b0e7a363c8d5802f0492512a003c05f000e002c048800d0076016c00480610186) (ReplayFast.packedGroup 0 0x1400185d1000a000c1ef80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36616 : (runProg 6 (evenMask 217) (s36616,get4 s36616 0) p36616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s36616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z7603 u52 52),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R Z4943 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z5467,Z1790,Z1790⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z6871,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z271,Z4240,(R (R (R Z7764 u28 28) u44 44) u52 52),Z271⟩,⟨Z943,(R (R (R Z5056 u63 63) u124 124) u127 127),Z943,Z943⟩,⟨Z1954,(R (R Z5619 u96 96) u107 107),Z1954,Z1954⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z6996 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4519 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1199,(R Z5213 u107 107),Z1199,Z1199⟩,⟨Z2204,(R (R Z5782 u63 63) u127 127),Z2204,Z2204⟩,⟨Z3472,(R Z7198 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z588,(R Z4793 u90 90),Z588,Z588⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5334 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R Z7413 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4010,(R (R Z7647 u28 28) u85 85),(R u65 Z30 65)⟩,⟨Z785,Z4975,Z785,Z785⟩,⟨Z1849,(R Z5511 u96 96),Z1849,Z1849⟩,⟨(R u120 Z2854 120),Z6890,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4283 u90 90),(R Z7832 u52 52),(R u71 Z319 71)⟩,⟨Z1032,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z5659,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3323,Z7048,Z3323,Z3323⟩⟩,⟨⟨Z464,(R (R (R Z4618 u63 63) u107 107) u127 127),Z464,Z464⟩,⟨(R u121 Z1277 121),(R Z5243 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R Z5833 u124 124),Z2316,Z2316⟩,⟨Z3521,(R Z7244 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z4832 u96 96),Z621,Z621⟩,⟨(R Z1600 u96 96),(R Z5363 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u98 Z2596 98),Z6776,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3718,(R (R Z7451 u28 28) u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R Z7692 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z5001 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5553 u107 107),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2924 120) 128),Z6925,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4347,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5708 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3376,(R Z7105 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z515,(R (R (R Z4729 u63 63) u124 124) u127 127),Z515,Z515⟩,⟨Z1369,(R Z5268 u107 107),Z1369,Z1369⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6067,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3568,(R Z7283 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z654,(R (R Z4893 u63 63) u127 127),Z654,Z654⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5386 u90 90) u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2646,Z6807,Z2646,Z2646⟩,⟨Z3780,(R Z7506 u85 85),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4176 u84 84),(R Z7730 u52 52),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5023 u107 107),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1914,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1914,Z1914⟩,⟨(R u121 Z2961 121),Z6964,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4434 u96 96) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R (R Z5188 u84 84) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4751 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1389,(R (R Z5306 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6716,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1755 98),(R (R Z5430 u63 63) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2695,(R Z6842 u28 28),Z2695,Z2695⟩,⟨Z3837,(R Z7561 u44 44),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7616 u52 52),(R u1 Z12 1)⟩,⟨Z754,(R (R Z4950 u90 90) u124 124),Z754,Z754⟩,⟨Z1814,(R Z5475 u107 107),Z1814,Z1814⟩,⟨(R u62 Z2781 62),(R Z6878 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,(R Z4254 u90 90),(R Z7780 u52 52),Z293⟩,⟨(R Z964 u84 84),(R Z5063 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7017,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u56 56),(R (R Z5221 u63 63) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2212 u44 44),(R Z5792 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3495,(R Z7211 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z592,(R Z4800 u96 96),Z592,Z592⟩,⟨Z1553,(R (R Z5341 u90 90) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R Z6746 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3675,(R Z7421 u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4046 u63 63) u127 127),(R (R Z7656 u44 44) u85 85),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4981 u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1853,(R (R (R Z5520 u63 63) u96 96) u127 127),Z1853,Z1853⟩,⟨Z2863,Z6895,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4306 u90 90) u124 124),(R (R Z7838 u44 44) u52 52),(R u71 Z324 71)⟩,⟨Z1046,(R Z5097 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5668,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z7063,Z3333,Z3333⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4644 u124 124),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5248,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,(R Z5858 u124 124),Z2334,Z2334⟩,⟨Z3528,(R Z7252 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z629,(R Z4847 u124 124),Z629,Z629⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5368 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2625,Z6782,Z2625,Z2625⟩,⟨Z3737,(R Z7472 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z155,(R Z4114 u124 124),(R Z7701 u44 44),Z155⟩,⟨Z864,Z5006,Z864,Z864⟩,⟨Z1893,Z5562,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6933,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5144 u84 84),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2068 120),(R (R Z5716 u63 63) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3384,Z7121,Z3384,Z3384⟩⟩,⟨⟨Z525,(R Z4733 u84 84),Z525,Z525⟩,⟨Z1374,(R (R Z5276 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u62 Z2367 62),Z6111,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3579,(R (R Z7288 u44 44) u52 52),Z3579,Z3579⟩⟩,⟨⟨(R Z676 u30 30),(R Z4904 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1701 65),(R Z5392 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6814 u44 44),Z2651,Z2651⟩,⟨Z3789,(R Z7518 u44 44),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4195,(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1922,(R Z5603 u96 96),Z1922,Z1922⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6971 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R (R (R Z4467 u63 63) u96 96) u127 127),Z387,Z387⟩,⟨(R u71 Z1161 71),(R Z5194 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3437,Z7166,Z3437,Z3437⟩⟩,⟨⟨Z575,(R (R Z4755 u84 84) u96 96),Z575,Z575⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5313 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z6721 u28 28),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3627,Z7367,Z3627,Z3627⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5434 u96 96) u107 107),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2719,(R (R Z6846 u28 28) u52 52),Z2719,Z2719⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3919,Z7624,(R u1 Z16 1)⟩,⟨Z770,Z4956,Z770,Z770⟩,⟨Z1818,(R (R Z5487 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2825,Z6882,Z2825,Z2825⟩⟩,⟨⟨(R Z298 u66 66),(R Z4266 u90 90),(R Z7819 u44 44),(R Z298 u66 66)⟩,⟨Z969,(R Z5069 u84 84),Z969,Z969⟩,⟨(R u7 Z1987 7),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),(R Z7025 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z450,(R (R Z4551 u63 63) u127 127),Z450,Z450⟩,⟨Z1235,Z5225,Z1235,Z1235⟩,⟨(R (R Z2290 u107 107) u112 112),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3503,(R Z7223 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z596,Z4815,Z596,Z596⟩,⟨Z1558,(R (R Z5346 u90 90) u96 96),Z1558,Z1558⟩,⟨(R u121 Z2551 121),(R Z6754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,Z7437,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R (R Z7671 u52 52) u85 85),(R u1 Z40 1)⟩,⟨Z811,(R Z4986 u96 96),Z811,Z811⟩,⟨(R u98 Z1857 98),Z5532,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2910 120),(R Z6899 u52 52),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4313,(R (R Z7844 u44 44) u52 52),(R u71 Z328 71)⟩,⟨Z1079,(R Z5111 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,(R Z7078 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z493,(R (R Z4690 u63 63) u127 127),Z493,Z493⟩,⟨Z1341,(R Z5256 u124 124),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5868 u63 63) u124 124) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩,⟨⟨Z637,(R (R Z4858 u63 63) u127 127),Z637,Z637⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5373 u90 90) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6788,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,(R Z7481 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4127 u84 84) u90 90),Z7715,Z161⟩,⟨Z875,(R (R Z5011 u63 63) u127 127),Z875,Z875⟩,⟨Z1898,(R (R Z5576 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2944 57),Z6939,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4407,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5155 u84 84) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2078 u112 112),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z543 u107 107),(R Z4738 u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1378,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1378,Z1378⟩,⟨(R u48 Z2403 48),(R Z6195 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3596,Z7300,Z3596,Z3596⟩⟩,⟨⟨Z680,(R (R Z4908 u84 84) u96 96),Z680,Z680⟩,⟨(R u98 Z1740 98),(R (R Z5406 u90 90) u124 124),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2658,(R (R Z6819 u28 28) u85 85),Z2658,Z2658⟩,⟨Z3820,(R (R Z7529 u28 28) u52 52),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4212,(R Z7751 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z922,(R (R Z5035 u63 63) u127 127),Z922,Z922⟩,⟨Z1928,(R (R Z5608 u96 96) u107 107),Z1928,Z1928⟩,⟨Z3018,(R Z6976 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4482,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u44 44),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3446,(R Z7172 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z580,(R Z4771 u96 96),Z580,Z580⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5317 u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2507,Z6728,Z2507,Z2507⟩,⟨Z3647,(R Z7381 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),Z4933,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,(R (R Z5453 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2735,Z6853,Z2735,Z2735⟩,⟨Z3862,(R Z7590 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R Z7630 u52 52),(R u65 Z26 65)⟩,⟨(R u48 Z776 48),Z4962,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u98 Z1845 98),(R (R Z5505 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6886,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4274 u90 90),(R Z7825 u52 52),(R u7 Z315 7)⟩,⟨Z982,(R (R Z5076 u84 84) u90 90),Z982,Z982⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R (R Z7032 u44 44) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z457,(R (R Z4586 u63 63) u127 127),Z457,Z457⟩,⟨(R u57 Z1248 57),Z5230,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5824,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3512,(R Z7235 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z609,(R Z4827 u96 96),Z609,Z609⟩,⟨(R Z1577 u63 63),(R Z5353 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2582 u52 52),(R Z6762 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3710,(R Z7447 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R (R (R Z7683 u44 44) u52 52) u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),Z4991,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1862,Z5538,Z1862,Z1862⟩,⟨(R u120 Z2914 120),Z6912,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4325,(R (R Z7849 u44 44) u52 52),(R u71 Z332 71)⟩,⟨Z1089,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1089,Z1089⟩,⟨(R u48 Z2035 48),(R (R Z5697 u63 63) u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3359,(R Z7093 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z500,(R (R Z4707 u63 63) u127 127),Z500,Z500⟩,⟨(R Z1363 u28 28),Z5262,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6029,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3551,Z7275,Z3551,Z3551⟩⟩,⟨⟨Z647,(R Z4866 u124 124),Z647,Z647⟩,⟨(R u1 Z1674 1),(R (R Z5380 u90 90) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,Z6792,Z2642,Z2642⟩,⟨Z3763,(R Z7488 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z166,(R Z4150 u84 84),(R Z7723 u44 44),Z166⟩,⟨Z881,Z5016,Z881,Z881⟩,⟨Z1903,(R Z5587 u96 96),Z1903,Z1903⟩,⟨(R u57 Z2948 57),(R Z6947 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4422 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R Z5730 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,Z7153,Z3417,Z3417⟩⟩,⟨⟨Z547,Z4746,Z547,Z547⟩,⟨Z1385,(R (R Z5291 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6639 u44 44),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3612,Z7325,Z3612,Z3612⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4915 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2663,Z6834,Z2663,Z2663⟩,⟨Z3825,Z7549,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z267,Z4232,(R (R Z7757 u28 28) u52 52),Z267⟩,⟨Z935,Z5047,Z935,Z935⟩,⟨(R Z1945 u34 34),(R Z5613 u96 96),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z3032 57),Z6985,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4510 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1187,(R (R Z5206 u90 90) u124 124),Z1187,Z1187⟩,⟨(R u98 Z2177 98),Z5775,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3456,(R Z7186 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z584,(R (R Z4783 u63 63) u127 127),Z584,Z584⟩,⟨(R Z1470 u30 30),(R Z5322 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2516 57),Z6733,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3658,Z7400,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4939 u90 90) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1779,Z5458,Z1779,Z1779⟩,⟨Z2745,Z6866,Z2745,Z2745⟩,⟨Z3868,(R Z7594 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7613,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4944 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z5468,Z1791,Z1791⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z6874 u44 44),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4249 u63 63) u127 127),(R (R Z7765 u28 28) u44 44),Z287⟩,⟨Z954,(R (R Z5057 u84 84) u90 90),Z954,Z954⟩,⟨(R u98 Z1957 98),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6997 u28 28) u44 44),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4523,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1203,Z5216,Z1203,Z1203⟩,⟨Z2207,(R Z5784 u124 124),Z2207,Z2207⟩,⟨Z3488,Z7199,Z3488,Z3488⟩⟩,⟨⟨Z589,(R (R Z4797 u90 90) u124 124),Z589,Z589⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z5336 u90 90),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6743,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7416,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u107 107),(R (R (R Z7648 u28 28) u44 44) u85 85),(R u65 Z31 65)⟩,⟨Z795,(R (R Z4978 u63 63) u127 127),Z795,Z795⟩,⟨Z1850,(R (R Z5512 u96 96) u107 107),Z1850,Z1850⟩,⟨(R u120 Z2855 120),(R Z6891 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4284 u90 90),Z7834,(R u71 Z320 71)⟩,⟨Z1036,(R (R Z5089 u84 84) u96 96),Z1036,Z1036⟩,⟨(R u71 Z2012 71),(R Z5661 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R Z7049 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z467,(R (R (R Z4619 u63 63) u107 107) u127 127),Z467,Z467⟩,⟨(R u121 Z1279 121),(R (R Z5245 u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,(R (R Z5834 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3522,(R Z7246 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z625,(R Z4834 u96 96),Z625,Z625⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5364 u90 90) u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u98 Z2602 98),Z6779,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3722,Z7458,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4098,(R (R Z7693 u28 28) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),Z5002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z5555 u107 107),Z1873,Z1873⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6927,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4366 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1101 u30 30),(R Z5138 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2057,Z5709,Z2057,Z2057⟩,⟨Z3378,(R Z7112 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z518,(R (R (R Z4730 u63 63) u124 124) u127 127),Z518,Z518⟩,⟨Z1370,Z5269,Z1370,Z1370⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6073,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3569,Z7284,Z3569,Z3569⟩⟩,⟨⟨Z657,(R (R Z4897 u63 63) u127 127),Z657,Z657⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2647,(R Z6808 u28 28),Z2647,Z2647⟩,⟨Z3782,(R Z7512 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4182 u84 84) u124 124),(R Z7735 u28 28),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5024 u107 107),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1919,(R Z5598 u96 96),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6965,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4446 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7161 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4752 u84 84) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1391,(R Z5308 u124 124),Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),Z6718,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3618,(R (R Z7358 u28 28) u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),Z4922,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z5431 u96 96),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R u120 Z2698 120),(R Z6843 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3839,(R Z7564 u52 52),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3895,Z7618,(R u1 Z13 1)⟩,⟨Z758,(R (R (R Z4951 u63 63) u90 90) u127 127),Z758,Z758⟩,⟨(R Z1815 u107 107),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2789 62),(R (R Z6879 u44 44) u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4255 u90 90),(R Z7787 u44 44),(R Z294 u66 66)⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5638 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7018 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z436,Z4540,Z436,Z436⟩,⟨(R u120 Z1212 120),(R Z5222 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2213 u44 44),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z593,Z4802,Z593,Z593⟩,⟨Z1554,(R (R Z5342 u90 90) u96 96),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6747,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7427 u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4051 u84 84),(R (R Z7658 u52 52) u85 85),(R u1 Z36 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4982 u96 96) u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨Z2864,Z6896,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7840 u52 52),(R u71 Z325 71)⟩,⟨Z1049,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z5670 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R Z7072 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4646 u63 63) u127 127),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5249 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,(R (R Z5859 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3531,(R (R Z7253 u28 28) u44 44),Z3531,Z3531⟩⟩,⟨⟨Z631,(R (R Z4848 u63 63) u127 127),Z631,Z631⟩,⟨Z1614,(R Z5369 u90 90),Z1614,Z1614⟩,⟨Z2629,(R Z6783 u28 28),Z2629,Z2629⟩,⟨Z3739,Z7474,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4118 u63 63) u127 127),(R Z7703 u52 52),Z156⟩,⟨Z866,Z5007,Z866,Z866⟩,⟨Z1894,(R (R Z5565 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z6934 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4391,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1125 u85 85) u118 118),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2069,(R Z5719 u107 107),Z2069,Z2069⟩,⟨Z3385,Z7123,Z3385,Z3385⟩⟩,⟨⟨Z531,Z4734,Z531,Z531⟩,⟨Z1375,(R Z5277 u107 107),Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z6149,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3589,(R Z7289 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4905 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5393 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6815,Z2652,Z2652⟩,⟨Z3803,(R Z7524 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R Z7748 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1923,(R Z5604 u96 96),Z1923,Z1923⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6972 u28 28) u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4470,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5196 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R Z5755 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3441,(R Z7167 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z577,(R Z4762 u84 84),Z577,Z577⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5314 u90 90) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6725,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),Z4927,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R Z5435 u96 96),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2722,(R Z6847 u28 28),Z2722,Z2722⟩,⟨Z3859,Z7583,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,(R Z7625 u52 52),(R u1 Z17 1)⟩,⟨(R u48 Z771 48),(R Z4957 u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1825,Z5495,Z1825,Z1825⟩,⟨Z2837,(R Z6883 u52 52),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),(R Z4270 u90 90),(R Z7821 u52 52),(R u7 Z304 7)⟩,⟨Z971,(R (R Z5071 u84 84) u124 124),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3182 62),Z7028,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z452,(R (R Z4552 u63 63) u127 127),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5226 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3505,(R Z7225 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z597,Z4820,Z597,Z597⟩,⟨Z1559,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1559,Z1559⟩,⟨Z2560,Z6759,Z2560,Z2560⟩,⟨Z3696,Z7439,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4063,(R Z7673 u85 85),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R Z4987 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1858 98),(R Z5533 u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u120 Z2911 120),Z6900,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4315,(R Z7845 u44 44),(R u71 Z329 71)⟩,⟨Z1082,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨Z2024,Z5683,Z2024,Z2024⟩,⟨Z3353,(R Z7080 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z496,(R (R Z4691 u63 63) u127 127),Z496,Z496⟩,⟨Z1355,(R (R Z5257 u63 63) u127 127),Z1355,Z1355⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5871 u63 63) u124 124) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3547,Z7272,Z3547,Z3547⟩⟩,⟨⟨Z641,(R Z4859 u107 107),Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5374 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6789 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R Z7483 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4136 u84 84),(R Z7716 u52 52),Z162⟩,⟨Z877,(R Z5012 u107 107),Z877,Z877⟩,⟨Z1899,(R (R Z5580 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z6940,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4408,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1129,Z1129⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨Z3412,(R (R Z7133 u28 28) u44 44),Z3412,Z3412⟩⟩,⟨⟨(R Z544 u107 107),Z4741,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1379,Z5286,Z1379,Z1379⟩,⟨(R u48 Z2406 48),(R Z6409 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3609,Z7302,Z3609,Z3609⟩⟩,⟨⟨Z683,(R Z4910 u84 84),Z683,Z683⟩,⟨(R u98 Z1741 98),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2660,(R Z6823 u85 85),Z2660,Z2660⟩,⟨Z3821,(R Z7535 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4215,(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z926,Z5043,Z926,Z926⟩,⟨Z1933,(R Z5609 u96 96),Z1933,Z1933⟩,⟨(R u57 Z3020 57),(R Z6977 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4498,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5200 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u34 34) u44 44),Z5762,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3447,Z7179,Z3447,Z3447⟩⟩,⟨⟨Z581,Z4773,Z581,Z581⟩,⟨Z1447,(R (R Z5318 u90 90) u107 107),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6729 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R (R Z7393 u44 44) u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),(R Z4935 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,Z5454,Z1770,Z1770⟩,⟨Z2738,(R Z6854 u52 52),Z2738,Z2738⟩,⟨Z3863,(R Z7591 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u84 84),(R Z7632 u52 52),(R u65 Z27 65)⟩,⟨(R u48 Z777 48),(R (R Z4965 u63 63) u127 127),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1846 98),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6887,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4275 u90 90),(R Z7827 u44 44),(R u7 Z316 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5077 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R Z5654 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R Z7034 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z4587 u63 63) u127 127),Z459,Z459⟩,⟨(R u57 Z1250 57),Z5231,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z5826 u124 124),Z2295,Z2295⟩,⟨Z3515,(R (R Z7236 u52 52) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z615,(R Z4828 u96 96),Z615,Z615⟩,⟨(R Z1579 u63 63),(R Z5355 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2584 u34 34) u52 52),Z6764,(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3713,(R Z7448 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R (R Z7685 u52 52) u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),Z4992,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1863,(R (R Z5541 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z6913 u44 44),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4327,(R (R Z7851 u44 44) u52 52),(R u71 Z333 71)⟩,⟨Z1092,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z1092,Z1092⟩,⟨(R u48 Z2041 48),(R (R Z5701 u63 63) u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z503,(R (R Z4717 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1364 u28 28),Z5264,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),Z6031,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3563,(R Z7276 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z651,(R (R Z4867 u63 63) u127 127),Z651,Z651⟩,⟨(R Z1680 u34 34),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2643,Z6795,Z2643,Z2643⟩,⟨Z3764,(R Z7491 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z185,(R Z4151 u84 84),(R Z7725 u52 52),Z185⟩,⟨Z882,Z5017,Z882,Z882⟩,⟨Z1905,(R Z5588 u96 96),Z1905,Z1905⟩,⟨(R u121 Z2955 121),Z6948,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4427 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R (R Z5731 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3418,(R Z7154 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z548,Z4747,Z548,Z548⟩,⟨Z1386,Z5299,Z1386,Z1386⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6675 u44 44),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3613,(R Z7337 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4917 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1749 98),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2664,(R Z6835 u44 44),Z2664,Z2664⟩,⟨Z3830,(R Z7550 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z268,Z4236,(R (R Z7759 u28 28) u44 44),Z268⟩,⟨Z938,(R (R Z5050 u63 63) u127 127),Z938,Z938⟩,⟨(R Z1949 u34 34),(R (R Z5615 u96 96) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z3033 57),Z6989,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4512 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1193,Z1193⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5777 u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3458,(R Z7192 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z585,(R Z4784 u90 90),Z585,Z585⟩,⟨(R Z1472 u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),Z6735,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7404,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z740 71),(R Z4940 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨Z2757,(R Z6867 u52 52),Z2757,Z2757⟩,⟨Z3873,(R (R Z7595 u28 28) u52 52),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R Z7614 u44 44),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4946 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1797,(R (R Z5472 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u62 Z2777 62),Z6875,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z288,(R (R Z4250 u63 63) u127 127),(R (R Z7766 u28 28) u52 52),Z288⟩,⟨Z958,(R Z5059 u84 84),Z958,Z958⟩,⟨(R u98 Z1963 98),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u56 56),Z5218,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2209,(R (R Z5785 u63 63) u127 127),Z2209,Z2209⟩,⟨Z3489,(R Z7200 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z590,(R (R (R Z4798 u63 63) u90 90) u127 127),Z590,Z590⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z6744 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,Z7418,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4015 u107 107),(R (R Z7649 u28 28) u85 85),(R u65 Z32 65)⟩,⟨(R Z805 u96 96),(R Z4979 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1851,(R Z5515 u96 96),Z1851,Z1851⟩,⟨(R u120 Z2857 120),Z6892,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4291 u90 90),(R Z7835 u52 52),(R u71 Z321 71)⟩,⟨Z1038,(R Z5091 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R (R Z5662 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,(R Z7051 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z473,Z4627,Z473,Z473⟩,⟨(R u121 Z1280 121),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,(R (R (R Z5837 u63 63) u124 124) u127 127),Z2319,Z2319⟩,⟨Z3524,(R Z7250 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z626,(R (R Z4836 u96 96) u124 124),Z626,Z626⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5365 u90 90),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6780,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3733,(R Z7470 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R Z7694 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),(R Z5003 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R (R Z5557 u107 107) u124 124),Z1879,Z1879⟩,⟨(R u57 Z2938 57),(R Z6930 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4379,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1102 u30 30),(R Z5140 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2059 120),Z5711,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3380,(R (R Z7116 u52 52) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z519,(R (R (R Z4731 u63 63) u124 124) u127 127),Z519,Z519⟩,⟨Z1372,Z5271,Z1372,Z1372⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6075,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3570,(R Z7285 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z663,(R (R Z4900 u63 63) u127 127),Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6812,Z2648,Z2648⟩,⟨Z3783,Z7515,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7737 u28 28) u44 44),(R Z192 u84 84)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5025 u107 107),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1920,(R (R Z5599 u96 96) u107 107),Z1920,Z1920⟩,⟨(R u121 Z2963 121),Z6966,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4462 u96 96) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5748 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7163 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z573,(R Z4753 u84 84),Z573,Z573⟩,⟨Z1392,(R (R Z5309 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u48 Z2463 48),(R Z6719 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3619,(R Z7359 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),Z4923,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z5432 u96 96),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R u120 Z2704 120),(R (R Z6844 u28 28) u44 44),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3840,(R Z7566 u52 52),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3899,(R Z7621 u52 52),(R u1 Z14 1)⟩,⟨Z761,(R Z4953 u96 96),Z761,Z761⟩,⟨(R Z1816 u107 107),Z5482,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6880 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4259 u90 90),(R Z7789 u52 52),(R Z295 u66 66)⟩,⟨(R Z967 u84 84),(R Z5067 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5639 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7019,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R Z4548 u124 124),Z440,Z440⟩,⟨(R u120 Z1224 120),Z5223,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2283,(R Z5803 u107 107),Z2283,Z2283⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩,⟨⟨Z594,(R Z4804 u107 107),Z594,Z594⟩,⟨Z1555,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7428 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R Z7667 u85 85),(R u1 Z37 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4983 u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u98 Z1855 98),Z5528,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2877 u127 127),(R Z6897 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7842 u52 52),(R u71 Z326 71)⟩,⟨Z1076,(R (R Z5102 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R (R Z5671 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,Z7075,Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4686 u124 124),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R Z1312 u28 28),Z5250,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,(R (R (R Z5862 u63 63) u124 124) u127 127),Z2339,Z2339⟩,⟨Z3534,(R Z7254 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z632,(R Z4850 u107 107),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5371 u90 90) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6786,Z2632,Z2632⟩,⟨Z3756,(R Z7477 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4119 u63 63) u127 127),Z7713,Z158⟩,⟨Z869,Z5008,Z869,Z869⟩,⟨Z1895,Z5572,Z1895,Z1895⟩,⟨(R u57 Z2942 57),Z6935,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4392,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R Z5149 u84 84),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2072 120),(R Z5720 u107 107),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3386,(R Z7126 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z540,(R Z4735 u90 90),Z540,Z540⟩,⟨Z1376,(R Z5279 u107 107),Z1376,Z1376⟩,⟨Z2401,Z6151,Z2401,Z2401⟩,⟨Z3591,(R Z7290 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z678 u30 30),(R Z4906 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5395 u90 90) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6816 u52 52),Z2656,Z2656⟩,⟨Z3805,(R Z7526 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,(R Z7749 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z919,Z5032,Z919,Z919⟩,⟨Z1924,(R (R Z5606 u96 96) u124 124),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6973 u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5197 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z5757 u107 107),Z2136,Z2136⟩,⟨Z3443,(R (R Z7168 u44 44) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z578,(R (R (R Z4767 u63 63) u84 84) u127 127),Z578,Z578⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5315 u90 90),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6726,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3644,Z7378,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),Z4929,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5437 u96 96),Z1765,Z1765⟩,⟨Z2725,Z6849,Z2725,Z2725⟩,⟨Z3860,(R Z7584 u44 44),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3939 u107 107),(R Z7627 u44 44),(R u1 Z18 1)⟩,⟨(R u48 Z773 48),Z4960,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R Z5498 u63 63) u127 127),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2838,Z6884,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z305 7),(R Z4271 u90 90),Z7822,(R u7 Z305 7)⟩,⟨Z973,(R (R (R Z5072 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨(R u7 Z1992 7),(R (R Z5648 u96 96) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),(R Z7029 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,Z4559,Z453,Z453⟩,⟨(R u57 Z1242 57),Z5227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R (R Z5813 u63 63) u107 107) u127 127),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3506,(R (R Z7228 u28 28) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z598,Z4821,Z598,Z598⟩,⟨Z1564,(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),Z1564,Z1564⟩,⟨Z2567,(R Z6760 u44 44),Z2567,Z2567⟩,⟨Z3707,(R Z7442 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4067,(R (R Z7676 u52 52) u85 85),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R (R Z4989 u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1859 98),Z5536,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6905 u85 85),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4318 u96 96),(R Z7846 u52 52),(R u71 Z330 71)⟩,⟨Z1083,(R (R Z5121 u84 84) u96 96),Z1083,Z1083⟩,⟨Z2030,(R (R Z5686 u63 63) u127 127),Z2030,Z2030⟩,⟨Z3355,(R Z7085 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z497,(R (R Z4692 u63 63) u127 127),Z497,Z497⟩,⟨Z1358,Z5258,Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),Z5971,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3548,Z7273,Z3548,Z3548⟩⟩,⟨⟨Z644,Z4860,Z644,Z644⟩,⟨Z1659,(R Z5376 u90 90),Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z6790,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,(R (R Z7484 u44 44) u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R Z4146 u84 84),Z7718,Z163⟩,⟨Z878,Z5013,Z878,Z878⟩,⟨Z1900,(R (R Z5583 u63 63) u127 127),Z1900,Z1900⟩,⟨(R u57 Z2946 57),Z6941,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4418 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5161 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5727,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R (R Z7135 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z545 u107 107),Z4743,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨(R u48 Z2408 48),(R Z6411 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3610,(R Z7305 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R Z700 u110 110),(R Z4911 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1743 98),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2661,(R Z6826 u85 85),Z2661,Z2661⟩,⟨Z3823,Z7547,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4223,(R Z7754 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z928,(R Z5045 u124 124),Z928,Z928⟩,⟨Z1934,(R Z5611 u96 96),Z1934,Z1934⟩,⟨(R u57 Z3021 57),(R Z6979 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4506 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,(R Z5202 u90 90),Z1182,Z1182⟩,⟨(R u98 Z2164 98),Z5764,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3452,Z7181,Z3452,Z3452⟩⟩,⟨⟨Z582,Z4778,Z582,Z582⟩,⟨Z1461,(R Z5319 u90 90),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6731,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4936 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,(R Z5455 u107 107),Z1771,Z1771⟩,⟨Z2740,Z6864,Z2740,Z2740⟩,⟨Z3864,(R Z7592 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3986 u90 90),(R Z7636 u85 85),(R u65 Z28 65)⟩,⟨(R u48 Z778 48),Z4968,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u98 Z1847 98),(R Z5509 u96 96),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2851 u63 63),Z6888,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4278 u90 90) u107 107),(R (R Z7828 u44 44) u52 52),(R u7 Z317 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5080 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z5655,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7036 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z461,(R (R Z4588 u63 63) u127 127),Z461,Z461⟩,⟨(R u121 Z1274 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2306,(R (R Z5827 u63 63) u127 127),Z2306,Z2306⟩,⟨Z3517,Z7241,Z3517,Z3517⟩⟩,⟨⟨Z618,(R (R Z4829 u96 96) u107 107),Z618,Z618⟩,⟨Z1590,(R (R Z5361 u90 90) u124 124),Z1590,Z1590⟩,⟨(R (R Z2586 u34 34) u52 52),Z6774,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3715,(R (R Z7449 u28 28) u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R Z7686 u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),Z4998,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1864,Z5547,Z1864,Z1864⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z6915 u52 52),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨Z334,Z4331,(R Z7852 u52 52),Z334⟩,⟨Z1095,(R Z5134 u84 84),Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R (R Z5704 u63 63) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩,⟨⟨Z512,(R (R Z4719 u63 63) u127 127),Z512,Z512⟩,⟨(R Z1365 u28 28),(R Z5266 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2356 62),Z6043,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3564,Z7278,Z3564,Z3564⟩⟩,⟨⟨Z652,(R (R Z4882 u63 63) u127 127),Z652,Z652⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5382 u90 90) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2644,(R Z6796 u28 28),Z2644,Z2644⟩,⟨Z3776,Z7496,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4154 u84 84) u107 107),(R Z7727 u44 44),(R (R Z188 u66 66) u84 84)⟩,⟨Z887,(R Z5019 u124 124),Z887,Z887⟩,⟨Z1908,(R Z5594 u96 96),Z1908,Z1908⟩,⟨(R u121 Z2956 121),Z6954,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4430 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5183 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z5739,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3422,Z7155,Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4749 u124 124),Z551,Z551⟩,⟨Z1387,(R Z5301 u124 124),Z1387,Z1387⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6713,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3614,(R (R Z7341 u52 52) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4919 u84 84) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1750 98),Z5420,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2665,Z6836,Z2665,Z2665⟩,⟨Z3833,(R Z7557 u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z269,Z4237,(R (R Z7761 u28 28) u52 52),Z269⟩,⟨Z940,(R Z5052 u124 124),Z940,Z940⟩,⟨(R Z1950 u34 34),(R (R (R Z5616 u63 63) u96 96) u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z3034 57),(R Z6990 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4515,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z2200,(R (R Z5778 u63 63) u127 127),Z2200,Z2200⟩,⟨Z3469,Z7195,Z3469,Z3469⟩⟩,⟨⟨Z586,(R (R Z4786 u90 90) u96 96),Z586,Z586⟩,⟨Z1485,(R Z5329 u90 90),Z1485,Z1485⟩,⟨(R u57 Z2521 57),Z6737,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,Z7406,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R Z4941 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5463 u63 63) u127 127),Z1787,Z1787⟩,⟨(R (R Z2766 u118 118) u125 125),Z6869,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3874,(R Z7596 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,Z7615,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4947 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u107 107),(R Z5473 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2780 62),(R Z6876 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z289,(R (R Z4251 u63 63) u127 127),(R (R Z7768 u28 28) u52 52),Z289⟩,⟨Z961,(R Z5062 u84 84),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5626 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7007 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),(R Z5220 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2210 u44 44),(R (R (R Z5788 u63 63) u124 124) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3491,Z7210,Z3491,Z3491⟩⟩,⟨⟨Z591,Z4799,Z591,Z591⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5340 u90 90) u96 96),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,Z7420,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u124 124),(R (R (R Z7650 u28 28) u52 52) u85 85),(R u65 Z33 65)⟩,⟨(R Z806 u112 112),(R Z4980 u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1852,(R Z5517 u96 96),Z1852,Z1852⟩,⟨(R u120 Z2858 120),Z6894,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4298 u90 90),(R Z7837 u44 44),(R u71 Z322 71)⟩,⟨Z1044,(R Z5096 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z5664,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3331,Z7061,Z3331,Z3331⟩⟩,⟨⟨Z479,(R Z4642 u124 124),Z479,Z479⟩,⟨Z1296,Z5247,Z1296,Z1296⟩,⟨Z2320,(R (R Z5856 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3525,(R Z7251 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z628,(R (R (R Z4837 u63 63) u96 96) u127 127),Z628,Z628⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5367 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2613,(R Z6781 u85 85),Z2613,Z2613⟩,⟨Z3735,Z7471,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z859 u85 85),Z5004,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1883,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1883,Z1883⟩,⟨(R u57 Z2939 57),Z6932,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4380,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z5143 u84 84),Z1114,Z1114⟩,⟨(R u120 Z2062 120),Z5713,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3382,(R Z7118 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z522,(R (R (R Z4732 u63 63) u124 124) u127 127),Z522,Z522⟩,⟨Z1373,Z5273,Z1373,Z1373⟩,⟨(R u62 Z2365 62),(R Z6087 u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3572,(R Z7287 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4903 u63 63) u124 124) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1700 65),(R Z5391 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6813,Z2649,Z2649⟩,⟨Z3784,Z7517,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z194,(R Z4191 u90 90),(R Z7738 u28 28),Z194⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5027 u107 107) u124 124),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1921,(R Z5602 u96 96),Z1921,Z1921⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6969 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R (R (R Z4466 u63 63) u96 96) u127 127),Z386,Z386⟩,⟨(R u7 Z1149 7),(R Z5193 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R Z5749 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7165 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z574,(R Z4754 u84 84),Z574,Z574⟩,⟨Z1393,(R (R (R Z5312 u63 63) u124 124) u127 127),Z1393,Z1393⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6720,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3620,(R (R Z7360 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z4924 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5433 u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6845 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3854,(R (R Z7568 u28 28) u85 85),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3903 u84 84),(R Z7623 u44 44),(R u1 Z15 1)⟩,⟨(R u48 Z768 48),Z4955,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R Z1817 u107 107),Z5484,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),(R Z6881 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4262 u90 90) u96 96),(R (R Z7792 u44 44) u52 52),(R Z296 u66 66)⟩,⟨(R Z968 u84 84),(R Z5068 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5641 u96 96) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7020 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z446,(R (R Z4549 u63 63) u127 127),Z446,Z446⟩,⟨(R (R Z1229 u84 84) u96 96),Z5224,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z5805 u107 107) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩,⟨⟨Z595,Z4807,Z595,Z595⟩,⟨Z1556,(R (R Z5344 u90 90) u96 96),Z1556,Z1556⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,(R (R Z7432 u52 52) u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4058 u90 90),(R Z7668 u85 85),(R u1 Z38 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4985 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u98 Z1856 98),(R (R Z5531 u63 63) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6898,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7843 u44 44),(R u71 Z327 71)⟩,⟨Z1077,(R Z5109 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5676 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4689 u63 63) u127 127),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5254,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5865 u63 63) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3545,(R (R Z7255 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨Z635,Z4853,Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6787,Z2633,Z2633⟩,⟨Z3757,(R Z7479 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z160,(R Z4124 u84 84),(R Z7714 u44 44),Z160⟩,⟨Z873,(R Z5010 u124 124),Z873,Z873⟩,⟨Z1897,Z5573,Z1897,Z1897⟩,⟨(R u57 Z2943 57),(R Z6936 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4399,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5153 u84 84),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2075 120),(R Z5721 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z541 u107 107),Z4736,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1377,(R (R Z5283 u107 107) u124 124),Z1377,Z1377⟩,⟨(R u48 Z2402 48),Z6159,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3593,(R Z7292 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z679,(R Z4907 u84 84),Z679,Z679⟩,⟨(R u98 Z1739 98),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2657,Z6817,Z2657,Z2657⟩,⟨Z3806,(R (R Z7527 u28 28) u44 44),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R (R Z7750 u28 28) u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z921,(R Z5034 u124 124),Z921,Z921⟩,⟨Z1927,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6975 u85 85),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4478 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),(R Z5198 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5759 u107 107) u124 124),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3445,(R Z7170 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z579,(R Z4768 u90 90),Z579,Z579⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5316 u90 90),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z6727 u44 44),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3645,Z7380,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),Z4931,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1767,Z1767⟩,⟨Z2731,(R Z6852 u44 44),Z2731,Z2731⟩,⟨Z3861,(R Z7588 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3971 u63 63) u127 127),(R (R Z7628 u44 44) u52 52),(R u65 Z25 65)⟩,⟨(R u48 Z774 48),Z4961,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R Z5502 u63 63) u127 127),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4272 u90 90),(R Z7823 u44 44),(R u7 Z314 7)⟩,⟨Z976,(R (R (R Z5075 u84 84) u90 90) u96 96),Z976,Z976⟩,⟨(R u7 Z1993 7),(R (R (R Z5649 u63 63) u96 96) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7031 u44 44),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z456,Z4567,Z456,Z456⟩,⟨(R u57 Z1245 57),Z5229,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3508,(R Z7232 u85 85),Z3508,Z3508⟩⟩,⟨⟨Z599,(R (R Z4825 u63 63) u127 127),Z599,Z599⟩,⟨Z1574,(R Z5352 u90 90),Z1574,Z1574⟩,⟨(R (R Z2581 u34 34) u52 52),Z6761,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3708,(R Z7446 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4068,(R (R Z7680 u52 52) u85 85),Z88⟩,⟨(R u1 Z823 1),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1860 98),Z5537,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z6910,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R Z7848 u52 52),(R u71 Z331 71)⟩,⟨Z1088,(R (R Z5123 u84 84) u96 96),Z1088,Z1088⟩,⟨(R u48 Z2032 48),Z5694,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3357,Z7090,Z3357,Z3357⟩⟩,⟨⟨Z499,(R (R Z4706 u63 63) u127 127),Z499,Z499⟩,⟨Z1361,Z5260,Z1361,Z1361⟩,⟨(R Z2347 u125 125),(R Z6015 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,(R Z7274 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z646,Z4864,Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5377 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6791 u52 52),Z2640,Z2640⟩,⟨Z3762,(R Z7486 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,(R Z4147 u84 84),(R Z7721 u52 52),Z164⟩,⟨Z879,Z5015,Z879,Z879⟩,⟨Z1902,(R (R (R Z5586 u63 63) u124 124) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z6944 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4419 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5728,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7140,Z3415,Z3415⟩⟩,⟨⟨Z546,Z4745,Z546,Z546⟩,⟨Z1384,(R Z5290 u124 124),Z1384,Z1384⟩,⟨(R Z2427 u63 63),(R Z6471 u85 85),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4912 u84 84) u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),(R (R Z5413 u90 90) u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2662,(R Z6829 u28 28),Z2662,Z2662⟩,⟨Z3824,(R Z7548 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z247,Z4231,(R (R Z7755 u28 28) u44 44),Z247⟩,⟨Z932,(R (R Z5046 u63 63) u127 127),Z932,Z932⟩,⟨Z1940,(R Z5612 u96 96),Z1940,Z1940⟩,⟨(R u57 Z3022 57),(R (R Z6980 u52 52) u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4509 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1184,(R Z5204 u90 90),Z1184,Z1184⟩,⟨(R u98 Z2171 98),(R (R Z5767 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3454,Z7185,Z3454,Z3454⟩⟩,⟨⟨Z583,Z4780,Z583,Z583⟩,⟨(R Z1469 u30 30),(R Z5321 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2515 57),Z6732,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,(R Z7399 u85 85),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z736 71),(R Z4937 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨Z2744,(R Z6865 u44 44),Z2744,Z2744⟩,⟨Z3866,(R (R Z7593 u28 28) u44 44),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R (R Z7645 u28 28) u85 85),(R u65 Z29 65)⟩,⟨Z779,Z4969,Z779,Z779⟩,⟨(R u98 Z1848 98),(R Z5510 u96 96),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2852 120),(R Z6889 u85 85),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4282 u90 90),(R Z7830 u52 52),(R u71 Z318 71)⟩,⟨Z1024,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1024,Z1024⟩,⟨(R u71 Z2007 71),Z5657,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,(R Z7043 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z462,(R (R Z4614 u107 107) u124 124),Z462,Z462⟩,⟨(R u121 Z1276 121),(R Z5241 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R (R Z5831 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3519,Z7243,Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z4830 u96 96),Z620,Z620⟩,⟨Z1591,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨(R u98 Z2589 98),(R Z6775 u44 44),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3716,(R Z7450 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R Z7690 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),(R Z5000 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1869,(R (R Z5550 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u120 Z2923 120),(R Z6920 u85 85),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4345,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1097 u30 30),(R (R Z5136 u84 84) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 Z2048 48),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3375,Z7102,Z3375,Z3375⟩⟩,⟨⟨Z514,(R (R Z4720 u63 63) u127 127),Z514,Z514⟩,⟨Z1368,(R (R Z5267 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u62 Z2358 62),(R Z6063 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3566,(R Z7281 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z653,Z4890,Z653,Z653⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5384 u90 90) u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2645,(R Z6802 u44 44),Z2645,Z2645⟩,⟨Z3778,(R Z7497 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4159 u84 84),(R (R Z7728 u44 44) u52 52),(R Z189 u66 66)⟩,⟨Z897,(R (R Z5020 u63 63) u127 127),Z897,Z897⟩,⟨Z1911,(R (R Z5596 u96 96) u124 124),Z1911,Z1911⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4431 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R Z5741 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3424,(R Z7156 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z557,(R (R Z4750 u63 63) u127 127),Z557,Z557⟩,⟨Z1388,(R (R Z5302 u63 63) u127 127),Z1388,Z1388⟩,⟨(R (R Z2451 u112 112) u127 127),Z6715,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3615,Z7346,Z3615,Z3615⟩⟩,⟨⟨Z705,(R (R (R Z4920 u63 63) u84 84) u127 127),Z705,Z705⟩,⟨(R u98 Z1752 98),Z5425,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u120 Z2693 120),(R Z6841 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3835,(R Z7559 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z270,Z4239,(R (R Z7763 u28 28) u44 44),Z270⟩,⟨Z942,(R (R Z5053 u63 63) u127 127),Z942,Z942⟩,⟨(R u98 Z1951 98),(R (R Z5617 u96 96) u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z3059 121),(R Z6994 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4518 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,Z5212,Z1196,Z1196⟩,⟨Z2202,(R Z5781 u124 124),Z2202,Z2202⟩,⟨Z3471,Z7197,Z3471,Z3471⟩⟩,⟨⟨Z587,(R Z4787 u90 90),Z587,Z587⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z5332 u90 90),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z6738 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3666,Z7412,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R Z4942 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5464 u107 107),Z1788,Z1788⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z6870 u44 44),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,⟨Z3875,Z7602,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36616 ok36616)
