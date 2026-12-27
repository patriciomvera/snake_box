import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 131955086458956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621465800) (lf 8559982881516640485388) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900799099506311300) (lf 14228185172) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 123153758814248) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 8265123239698251857992) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 10200875032) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 100064014286900) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 8486511197877514797142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 8191147092427720228900) (lf 3326223) (lf 3326223))) (node (node (lf 101715094446217) (lf 9150548914451132366872) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734143692867) (lf 109963377180726) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 7305586267904576503816) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 1071978769453793374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 131948911951912) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731147) (lf 128657222615126) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 1071933684510441484) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 1032203) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1008900880973856812) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1053952272424058952) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 1044936278686892054) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 774702707247513624) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 15704342580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 8412724223781565628506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 1026906483658653724) (lf 120407060603027) (lf 120407060603027)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 8560027915313891016712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178841) (lf 8781650089261079969866) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 116557292929064) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 14630469672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174932173) (lf 15033417824) (lf 16174932173) (lf 16174932173)) (node (lf 1080995317913796814) (lf 8781325800401094754324) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187975) (lf 1008923970718318603) (lf 1187975) (lf 1187975)) (node (lf 62125695639569) (lf 123156845821996) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120885333) (lf 8412679184486756958292) (lf 8120885333) (lf 8120885333)) (node (lf 1720444884563509310) (lf 8781695096670051434518) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 109961363914776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752216218) (lf 981901273039798324) (lf 12752216218) (lf 12752216218)) (node (lf 15101321377) (lf 1117015861346893920) (lf 15101321377) (lf 15101321377)) (node (lf 3162411) (lf 122058139484202) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 1080949679992504348) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 136351925076026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 1044936277747367944) (lf 57731273498697) (lf 57731273498697)) (lf 3375461))) (node (node (node (lf 1368199) (lf 119855827861556) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 981901273039798312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069697327248) (lf 7896161336625625464904) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1974511) (lf 8781559987581718446100) (lf 1974511) (lf 1974511))) (node (node (lf 11879456909) (lf 1117015861950873696) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 8265105209906579554348) (lf 12550856883) (lf 12550856883)) (node (lf 8120967193) (lf 9150611997831264501844) (lf 8120967193) (lf 8120967193)) (node (lf 3178761) (lf 999900283084193824) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 8633977029991542095896) (lf 1677910037) (lf 1677910037)) (node (lf 105015911309487) (lf 1080987063388209204) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442787) (lf 5460866824533992112136) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 104465953226814) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 128653330300956) (lf 6375858207) (lf 6375858207)) (node (lf 127556839325832) (lf 117661166649416) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807456308923179341512744) (lf 6493920523659648335884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173398212802) (lf 119860995244116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630363545429098570) (lf 7305631306099873546252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 14630469643) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 125352782102568) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 8486511190180933402696) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 135255098540210) (lf 891795194289405974) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161240211) (lf 1026904284635398168) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1026922976333217844) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 1008923972731666518) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277077) (lf 999900283352629284) (lf 3277077) (lf 3277077))) (node (node (lf 828750302635278484) (lf 981868290106933272) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55530505183301) (lf 119858981978166) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 7305604282303086018568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 8560289153779092930622) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 963853892201398296) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 954863182198259752) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695947) (lf 123159932829786) (lf 1695947) (lf 1695947)) (node (lf 69826438324303) (lf 891813890684928012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552966797) (lf 1117002667811340360) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1080958476085526572) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 8412670172889455689804) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 8191210135125922136086) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235077) (lf 954846689523826712) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297241) (lf 918844280247222324) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025195727) (lf 8486529217773582450784) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321))) (node (node (lf 119857237680274) (lf 94568469331996) (lf 119857237680274) (lf 119857237680274)) (node (lf 98531217821735768159698950) (lf 1035927978309894198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 747672309497905160) (lf 135805726941351) (lf 135805726941351)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 15704342568) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174915785) (lf 136354743648356) (lf 16174915785) (lf 16174915785)) (node (lf 1080995317645164718) (lf 101165002211348) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 117656200593419) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795094032) (lf 131952938975276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510272537) (lf 9150548947436481200212) (lf 6510272537) (lf 6510272537)) (node (lf 1974497) (lf 855785094605422618) (lf 1974497) (lf 1974497))) (node (node (lf 100615582834835) (lf 119856968712216) (lf 100615582834835) (lf 100615582834835)) (node (lf 483373) (lf 1117009263874179124) (lf 483373) (lf 483373)) (node (lf 6913040483) (lf 1035953267077333092) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 855785096081817648) (lf 3309867) (lf 3309867))) (node (node (lf 87971467575436) (lf 102265050841116) (lf 87971467575436) (lf 87971467575436)) (node (lf 40136939708425) (lf 7896161328929044070458) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243881) (lf 891787497708224520) (lf 62129454243881) (lf 62129454243881)) (lf 3506533))) (node (node (node (lf 40134925950981) (lf 136348502523956) (lf 40134925950981) (lf 40134925950981)) (node (lf 10920940892388331929636) (lf 1053958868151468072) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839167571) (lf 8634031099575349706824) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 7010456384819777716246) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187977) (lf 6346382606463792283672) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 8855419034664868462636) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449786056728) (lf 9150621005030519259220) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293449) (lf 891800691847757856) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 7896161310237346398232) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819284142) (lf 1080989262411497524) (lf 12819284142) (lf 12819284142)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 108863999754308) (lf 3162431) (lf 3162431))) (node (node (lf 87046200935750735069642768) (lf 7822320292945868685340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 126457259802696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608659657) (lf 7305577262904345001996) (lf 128108608659657) (lf 128108608659657)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 182524098199564) (lf 128657088397396) (lf 182524098199564) (lf 182524098199564)) (node (lf 130857656139978) (lf 828753600296828940) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812577420) (lf 126452293746728) (lf 11812577420) (lf 11812577420)) (node (lf 14295908500) (lf 1008916276150272072) (lf 14295908500) (lf 14295908500)) (node (lf 8121147479) (lf 828759098526138390) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 13422362676) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 1026938371241181270) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 8560289139485441769508) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1008889887871205400) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 128655075131446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 828750301493461000) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244363) (lf 1071965570347876420) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 85770967089180) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 963872580610506792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 131956025983066) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 8560145011103226118156) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 918828892453732493) (lf 112158642372619) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040468655) (lf 7822257251347178405932) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951430) (lf 8855446073854818779212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716307161192) (lf 1044917583901917206) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954848893111279762) (lf 1026904284635496472) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136351858475160) (lf 1035937872303685684) (lf 136351858475160) (lf 136351858475160)) (node (lf 123160269373654) (lf 8634112177562782056544) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211559) (lf 8560181054193896308774) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007486189767) (lf 116560715481146) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 828759097586614280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139))) (node (node (node (lf 738671712145571973) (lf 11543085067) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1035927981531652230) (lf 963880277192015912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174915729) (lf 136354877866086) (lf 16174915729) (lf 16174915729)) (node (lf 202317723713640) (lf 855785094202769428) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1140957193) (lf 1080983764853276683) (lf 1140957193) (lf 1140957193)) (node (lf 131953275027628) (lf 7896107278036934131756) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510256201) (lf 8486511196778003169364) (lf 6510256201) (lf 6510256201)) (node (lf 3195139) (lf 8560027928508030550048) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 128653061865496) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 368669) (lf 1026938369496236084) (lf 368669) (lf 368669)) (node (lf 15504023779) (lf 1080989263351119972) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 1044936280431722544) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (node (lf 7047028805) (lf 8855419042361449857082) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 8560181037701221892104) (lf 62129454227497) (lf 62129454227497)) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 900819990092513334) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1008923970718318632) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 8043744296414825070664) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 7010483406417541988374) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 7895909108658213191704) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 8634112148975479734316) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 1053958869493825620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8781541979780278698016) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929301) (lf 8855392002071987912728) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033730115) (lf 1117019159478976564) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 828743704423596040) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 130854232637508) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 8634031075386093895708) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 13422805064) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 8781316788803793485836) (lf 136905372803301) (lf 136905372803301)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 55528088969251) (lf 117653515960360) (lf 55528088969251) (lf 55528088969251)) (node (lf 13758972044) (lf 119861129461846) (lf 13758972044) (lf 13758972044)) (node (lf 130857656139978) (lf 855760899175432204) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000834017453136196747268) (lf 16107044875) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719403) (lf 131949851967528) (lf 3288719403) (lf 3288719403)) (node (lf 6376054855) (lf 8855473093253559795784) (lf 6376054855) (lf 6376054855)) (node (lf 8523800631) (lf 8781442895090918227990) (lf 8523800631) (lf 8523800631))) (node (node (lf 83417800140907063963435012) (lf 8043555118842196099096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322647) (lf 14630469684) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701855) (lf 1053959969005453398) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 7010555472807673069606) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 9150666008041444212760) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115943860034904068) (lf 918834387998048310) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 6125057697579801018376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 8560289158177139441734) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 963856091224653852) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 13422362664) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058063) (lf 6493929535256949604372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 116557293273172) (lf 647185) (lf 647185)) (node (lf 1071961176731410598) (lf 112161729380396) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553853078) (lf 9150666036628746534988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708339384) (lf 8781541974282720559126) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 8855491120846208843872) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 101166881308714) (lf 3326247) (lf 3326247))) (node (node (lf 2214830093) (lf 981870486713958428) (lf 2214830093) (lf 2214830093)) (node (lf 7896134315035445444742) (lf 125356808634426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 855785093397463048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 319495) (lf 425995) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 1080973869248479272) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079569) (lf 15704506474) (lf 16175079569) (lf 16175079569)) (node (lf 202317723664432) (lf 891794094777991188) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 3288473609) (lf 1026943869403299936) (lf 3288473609) (lf 3288473609)) (node (lf 131953275011216) (lf 7896161321232462676012) (lf 131953275011216) (lf 131953275011216)) (node (lf 5704851481) (lf 1008922873220038740) (lf 5704851481) (lf 5704851481)) (node (lf 3293443) (lf 828759099197227040) (lf 3293443) (lf 3293443))) (node (node (lf 963870385950048390) (lf 7822320290746845429784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216672799) (lf 1117012562409111604) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772475619) (lf 1117019159881777254) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 1071953475719954480) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 15638012103) (lf 8855491099955487916090) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 5903624713299868942348) (lf 66528037642313) (lf 66528037642313)) (lf 3391851))) (node (node (node (lf 110511187370117) (lf 963872583899070522) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 1035947767908483112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 8634040106774604464200) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8560009908611962896406) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 8855139800492854706200) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 12214255668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 8412697199984778100822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349911) (lf 8265105198911463276568) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235342531) (lf 131949851967540) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603428) (lf 8781316786604770230280) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227973) (lf 1071965575314260038) (lf 3227973) (lf 3227973))) (node (node (lf 123156108116120) (lf 8855464061865049227292) (lf 123156108116120) (lf 123156108116120)) (node (lf 129207314784459) (lf 123158993305676) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063176) (lf 8559964867118130970636) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 900814488306286632) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228418) (lf 136353133035596) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1117024664621449416) (lf 720652909012058124) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 900803497552822404) (lf 14227767307) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020251173) (lf 1035953265466703912) (lf 3020251173) (lf 3020251173)) (node (lf 5704933445) (lf 8486484168583169130568) (lf 5704933445) (lf 5704933445)) (node (lf 1859795) (lf 8191102048734865047574) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 900803493189976088) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 12482723892) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 8634085150467459645526) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 8560081973902582349860) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349897) (lf 963853891597418520) (lf 101715631349897) (lf 101715631349897)) (node (lf 55530236715075) (lf 112162400469046) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616103) (lf 8191029983444245594120) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 1071984267011932264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 10200743947) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 136347495333928) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 131955757547606) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 828759097855049740) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 954873077803057159) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 1026915279751774252) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631495) (lf 9150666034429723279432) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 1071957876451164182) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 819738698689445912) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 16107044916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424395685918) (lf 9150593986731289870426) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 909828290939273254) (lf 3293467) (lf 3293467))) (node (node (lf 120409073885339) (lf 1080949679992406044) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217785703672605851654) (lf 963870384271835190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 6494001586253917896712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227993) (lf 8781695136252470034526) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630814725) (lf 117656804573224) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360931) (lf 15033172008) (lf 100617059360931) (lf 100617059360931)) (node (lf 15101190345) (lf 126459138850916) (lf 15101190345) (lf 15101190345)) (node (lf 1080995317913796782) (lf 828750302298767380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433745) (lf 1053959967663112203) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 125355869110316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167513) (lf 8486466160781729382484) (lf 5839167513) (lf 5839167513)) (node (lf 1720444884026638398) (lf 7010483408616565243930) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546404981246148614) (lf 112160387203096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550815898) (lf 1008922871206674484) (lf 12550815898) (lf 12550815898)) (node (lf 15101321377) (lf 8634112179761805312100) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 127555697705002) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 100066027552796) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 12483280954) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 1071957875511640072) (lf 57731273498665) (lf 57731273498665)) (lf 3391845))) (node (node (node (lf 1630343) (lf 123154362794036) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 1008922871206674472) (lf 57727649128485) (lf 57727649128485)) (node (lf 1080987069697294480) (lf 8265096218100487585864) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194289) (lf 8781650059574266019860) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187981) (lf 123154363039840) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 8412679162496524402732) (lf 12282388643) (lf 12282388643)) (node (lf 8120770585) (lf 1026937271729553492) (lf 8120770585) (lf 8120770585)) (node (lf 3211529) (lf 1044936279357980704) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 8855337958876459368472) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015844192430) (lf 1117015860944044084) (lf 105015844192430) (lf 105015844192430)) (node (lf 8634112179769926238370) (lf 5534653800828964536328) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 891817192172601406) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 119860189937736) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 828743704692031500) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1035922479140667432) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 828752500785184780) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1053968763756265512) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745106) (lf 8634085142770878251080) (lf 1745106) (lf 1745106)) (node (lf 2023543) (lf 909809593067323414) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1080947480969150488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1035930175722176564) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410617757850) (lf 8486529212276024311894) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293461) (lf 1044936279626416164) (lf 3293461) (lf 3293461))) (node (node (lf 828746454143238280) (lf 8486511163792654336024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042054213) (lf 123157516910646) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 8559982879317617229832) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342663) (lf 8781695118660283990078) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 1008889888475185176) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 1008906378532012072) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695943) (lf 125358956118106) (lf 1695943) (lf 1695943)) (node (lf 110620845065368920025317422) (lf 999900281742016524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774704907479523460) (lf 109960223506504) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449600047) (lf 94566456131628) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 9150539935839179931724) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 891795194289618966) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 963853888912785432) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630936) (lf 954873077803057204) (lf 12416630936) (lf 12416630936)) (node (lf 123710025162959) (lf 8855464099248444571744) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 8560145025396877279270) (lf 3277089) (lf 3277089))) (node (node (lf 119859250954395) (lf 7822194192156302082076) (lf 119859250954395) (lf 119859250954395)) (node (lf 118210990497987) (lf 1116992771602710582) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 8560036922513145774088) (lf 131407143297191) (lf 131407143297191)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 9060728872) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 16107044904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758963857) (lf 15301853284) (lf 13758963857) (lf 13758963857)) (node (lf 1076488969238724782) (lf 828759098391920660) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 136350985551916) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885321) (lf 963886876946251860) (lf 8120885321) (lf 8120885321)) (node (lf 16644964576) (lf 101165405077530) (lf 16644964576) (lf 16644964576))) (node (node (lf 118207768879251) (lf 123155503644696) (lf 118207768879251) (lf 118207768879251)) (node (lf 483357) (lf 116556688949300) (lf 483357) (lf 483357)) (node (lf 7181475939) (lf 8855491123045232099428) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 891813893100847152) (lf 3326251) (lf 3326251))) (node (node (lf 86321998758028) (lf 7822257242551085383708) (lf 86321998758028) (lf 86321998758028)) (node (lf 7047028807) (lf 8634031091878768312378) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 999873890375729160) (lf 66527500754985) (lf 66527500754985)) (lf 3539301))) (node (node (node (lf 22541666230281) (lf 9060728884) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 1080980466318344232) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107603027) (lf 8855392028460266979400) (lf 6107603027) (lf 6107603027)) (node (lf 16175145137) (lf 6051252714582900473878) (lf 16175145137) (lf 16175145137))) (node (node (lf 11879587985) (lf 6715317487938654404632) (lf 11879587985) (lf 11879587985)) (node (lf 837769598262853778) (lf 9150593961442522431532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900407449651839000) (lf 1035944470984310868) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3326217) (lf 1044923081460056096) (lf 3326217) (lf 3326217))) (node (node (lf 2214797333) (lf 8043735262827291246616) (lf 2214797333) (lf 2214797333)) (node (lf 105015844192430) (lf 1117018059967332404) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603338648727339076) (lf 5534689829625983565832) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 111063023042628) (lf 3244351) (lf 3244351))) (node (node (lf 10625756950164884619280) (lf 8043735265026314502172) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291179273090748661770) (lf 128656283091016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 7453151215494289850380) (lf 136905372803303) (lf 136905372803303)) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 1017911383462019235) (lf 94566456066088) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1495237412451287052) (lf 131955623329876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15973834978) (lf 7010510422517748121612) (lf 15973834978) (lf 15973834978))) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611177100) (lf 1080992560946429992) (lf 11611177100) (lf 11611177100)) (node (lf 1745044) (lf 8855464086054305038408) (lf 1745044) (lf 1745044)) (node (lf 8121147447) (lf 792716002353086486) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 7379472332187444281368) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 13690830900) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 9150621006130030886998) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 8781695104366632828964) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 8486529178191163850776) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 7010483398720960593928) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 1044946171204288580) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 1035930175722176552) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 136354072559706) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 891789696731480076) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 139275) (lf 963886877550231636) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 8412553061706957799468) (lf 12819226791) (lf 12819226791)) (node (lf 999917328870719638) (lf 8855473095452583051340) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130793) (lf 1071939182068793366) (lf 16712130793) (lf 16712130793))) (node (node (lf 954846693886673028) (lf 1035911484024455192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644513944) (lf 1117002666804314164) (lf 16644513944) (lf 16644513944)) (node (lf 123160269373646) (lf 8855473106447699329120) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 8560289140584953397286) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 819740897712701468) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023060679) (lf 117660227125306) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 7010555456314998652936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162463))) (node (node (node (lf 1105927) (lf 1053936879865249836) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1008916274136809512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079625) (lf 15436071014) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662138928) (lf 999900282278887444) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731789) (lf 1117012563415990362) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 8486403088396713525292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120967253) (lf 8634085149367948017748) (lf 8120967253) (lf 8120967253)) (node (lf 3227907) (lf 828753601639006240) (lf 3227907) (lf 3227907))) (node (node (lf 963853893275631750) (lf 131951596797976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 1117010363385823284) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 9150639029324633423974) (lf 15772459235) (lf 15772459235)) (node (lf 3260721) (lf 1071957878195994672) (lf 3260721) (lf 3260721))) (node (node (lf 4228128799) (lf 112160655638556) (lf 4228128799) (lf 4228128799)) (node (lf 4899512329) (lf 1026922978078392378) (lf 4899512329) (lf 4899512329)) (node (lf 66527500738633) (lf 8781695088973470040072) (lf 66527500738633) (lf 66527500738633)) (lf 3309929))) (node (node (node (lf 79791760605864921497911300) (lf 12482723847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1026938369496236072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 8265105225299742343240) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 7305631311597431685142) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 8043483061248158040088) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 8855473077860397006892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 9150666041026793046100) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 8781695102167609573408) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 9150539907251877609496) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 126452293746740) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 7305577260705321746440) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 909835988728627270) (lf 3547567) (lf 3547567))) (node (node (lf 123705863905425) (lf 8855392004271011168284) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509478091) (lf 116561923440716) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 6124994649384040972300) (lf 132506789388489) (lf 132506789388489)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 702645113813434392) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 119852807651368) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 909804095509184524) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 16644104312) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719399) (lf 11543150636) (lf 3288719399) (lf 3288719399)) (node (lf 6376054807) (lf 1035937873914544200) (lf 6376054807) (lf 6376054807)) (node (lf 7986798679) (lf 855785094336987158) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980732527781374738436) (lf 8264916047727113371672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 15033172020) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 9150666042126304673878) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8560081975002093977638) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957988797898440714) (lf 774704900767809564) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630279) (lf 954863185017077814) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 6493992579054663139336) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 8781650087062056714310) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 1008892087498440732) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 13690830888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 128657893703776) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 828744804740546580) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 116556688949259) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1117004866230616140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 8560199059796312801302) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238650343447) (lf 8412535036313332006936) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276699) (lf 1117004865827602484) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 9150639026026098540640) (lf 6510338081) (lf 6510338081)) (node (lf 3408169) (lf 1044931877552914474) (lf 3408169) (lf 3408169))) (node (node (lf 1946329101) (lf 1026906483658752028) (lf 1946329101) (lf 1946329101)) (node (lf 8486430125394151096454) (lf 126456320278586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 101164197117960) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 581639) (lf 112159246352436) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 1117002666804314152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069697327304) (lf 136355548954736) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175194345) (lf 8191246162823429537812) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288604689) (lf 1035951068658057312) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 8486529211176512684116) (lf 8120868889) (lf 8120868889)) (node (lf 3318163) (lf 7305703374689027883040) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 7896107267041817853976) (lf 1253401) (lf 1253401)) (node (lf 11732412989545260630046) (lf 119855223881780) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 9150666053121420951658) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 8191246178216592326704) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 123155772080156) (lf 6375596059) (lf 6375596059)) (node (lf 13490512009) (lf 1080966173606936634) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281)) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 1116994971229945914) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 1026943867054456872) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8855401035659521736776) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 8781370837496880168982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 774702701744554008) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 954863182198259764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287405265141786) (lf 8486484176279750525014) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 101166075953188) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 8412679151501408124952) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161633475) (lf 136347898544180) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 6051207670890045292552) (lf 15369781412) (lf 15369781412)) (node (lf 3260741) (lf 999910180299456586) (lf 3260741) (lf 3260741))) (node (node (lf 123156108116112) (lf 9150611967044938924060) (lf 123156108116112) (lf 123156108116112)) (node (lf 129206509461699) (lf 125358016593996) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621465828) (lf 6125012663782550487052) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398221003) (lf 13691240524) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925227) (lf 828750301761896460) (lf 1925227) (lf 1925227))) (node (node (lf 900803498022609030) (lf 14362402902) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 1080989262411497512) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 981894678385999944) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 792716001010860054) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 954846689523728408) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 954865381221548084) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244874) (lf 8855446079352376918102) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 855785095276511268) (lf 3195157) (lf 3195157))) (node (node (lf 6789122479188201341064) (lf 8265123213309972791320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55530505150531) (lf 116560447045686) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 6125012661583527231496) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 1044939574134472766) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 900803497418096664) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 8456142888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731143) (lf 136353804124246) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 8560081960708442816524) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112710479093893) (lf 963880280480464968) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 1035922479140732972) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 1080973870188331080) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 855766397136388118) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 10200973336) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 16643981364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658223678075989245982) (lf 1026940570264436826) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 999900283486847014) (lf 3178785) (lf 3178785))) (node (node (lf 120409073868947) (lf 85770363011100) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217821732469624815622) (lf 8412724203990356328502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 123154362794024) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427555) (lf 15301640232) (lf 127005338427555) (lf 127005338427555)) (node (lf 16174932169) (lf 128658162139236) (lf 16174932169) (lf 16174932169)) (node (lf 8855513644349823500462) (lf 7305631310497920057364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 126455380754476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510272585) (lf 8634040113371674230868) (lf 6510272585) (lf 6510272585)) (node (lf 2040049) (lf 7305631313796454940698) (lf 2040049) (lf 2040049))) (node (node (lf 84023517546408279848181766) (lf 116558433779736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454618) (lf 1035944469373550644) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843361) (lf 8855473108646722584676) (lf 1843361) (lf 1843361)) (node (lf 3244331) (lf 130854232637482) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 7822239228152575868956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4899528773) (lf 8486403096093294919738) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 855758700554993672) (lf 66528037642343) (lf 66528037642343)) (lf 3424613))) (node (node (node (lf 1122313) (lf 126452897726516) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1026937269984591912) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080987069563076752) (lf 8412670170690432434248) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194289) (lf 8781695095570539806740) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715081) (lf 123153758814219) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 8855401020266358947884) (lf 12282388627) (lf 12282388627)) (node (lf 12691792315561036808216) (lf 8634112170965712289876) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3227913) (lf 7305766425083811184672) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 9150485864056349065240) (lf 2214797335) (lf 2214797335)) (node (lf 12819316918) (lf 123153758814260) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 828739306377019400) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 999903583229689918) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777241) (lf 136349911810076) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829174317131) (lf 123158724870216) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789404901) (lf 7010429357724455305228) (lf 132506789404901) (lf 132506789404901)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 1053936877918584872) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 125358553464916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 8560027917512914272268) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 15033171979) (lf 614411) (lf 614411)) (node (lf 96768634421388) (lf 1080990361923141672) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295908500) (lf 8855446071655795523656) (lf 14295908500) (lf 14295908500)) (node (lf 8523817079) (lf 999881586956910614) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1116976278524985368) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1053944574500094004) (lf 135802102669463) (lf 135802102669463)) (node (lf 999919527894007962) (lf 8634103164865969160278) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326229) (lf 1071957877390688292) (lf 3326229) (lf 3326229))) (node (node (lf 828750302635278472) (lf 8855446045267516456984) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 55531042086981) (lf 125356540198966) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118569510) (lf 6051252706886319079432) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162443) (lf 909835981346619460) (lf 3162443) (lf 3162443)))) (node (node (node (lf 873787397950718084) (lf 1116976279532273688) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 94569074278532) (lf 1035927976698888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 1827023) (lf 126458467762266) (lf 1827023) (lf 1827023)) (node (lf 110621361578709332567638062) (lf 1044936278015803404) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 918820095555379332) (lf 981896874993221643) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068439) (lf 8412679180088710447180) (lf 135804653068439) (lf 135804653068439)) (node (lf 1117028512710705334) (lf 909809593067536406) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 702645114753925252) (lf 981868287690702872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16644513974) (lf 963880277192015924) (lf 16644513974) (lf 16644513974)) (node (lf 122610245099727) (lf 9150612004428334268512) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 891803990382641190) (lf 3195173) (lf 3195173))) (node (node (lf 119859250946194) (lf 8264916049926136627228) (lf 119859250946194) (lf 119859250946194)) (node (lf 127007083520195) (lf 109963645616186) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805189808295) (lf 101164196904968) (lf 135805189808295) (lf 135805189808295)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 11543085063) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16175079629) (lf 128658296356966) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 7305703368091958116372) (lf 1974385) (lf 1974385))) (node (node (lf 113261375783046) (lf 1035947770123173978) (lf 113261375783046) (lf 113261375783046)) (node (lf 132503030833297) (lf 11543756844) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839069209) (lf 8265123246295321624660) (lf 5839069209) (lf 5839069209)) (node (lf 3162371) (lf 891813891624452122) (lf 3162371) (lf 3162371))) (node (node (lf 118209782161559) (lf 125354526933016) (lf 118209782161559) (lf 118209782161559)) (node (lf 434221) (lf 981902372551442484) (lf 434221) (lf 434221)) (node (lf 6778806307) (lf 1053967665586847844) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 909828291610361904) (lf 3178801) (lf 3178801))) (node (node (lf 87971467526284) (lf 7896044218846057807900) (lf 87971467526284) (lf 87971467526284)) (node (lf 4899528713) (lf 8634040099078023069754) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642341) (lf 1044909887320522760) (lf 66528037642341) (lf 66528037642341)) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 8456142859) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331913224) (lf 1117009263874179112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 1974449) (lf 720658406570197014) (lf 1974449) (lf 1974449))) (node (node (lf 1319057) (lf 85772107743256) (lf 1319057) (lf 1319057)) (node (lf 3557187621) (lf 8855464070661142249516) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 8855491114249139077204) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1071944679626932256) (lf 3178765) (lf 3178765))) (node (node (lf 1677893641) (lf 8265096191712208519192) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 125352782102580) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 5903624711100845686792) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 122058139484228) (lf 3277119) (lf 3277119))) (node (node (lf 88521223381137) (lf 8412670146501176623132) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385855918090) (lf 131954818023496) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506789404873) (lf 8191020978444014092300) (lf 132506789404873) (lf 132506789404873)) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 426024) (lf 1351717) (lf 1351717)) (node (lf 182524098150412) (lf 136353669906516) (lf 182524098150412) (lf 182524098150412)) (node (lf 15973834954) (lf 8560036924712169029644) (lf 15973834954) (lf 15973834954))) (node (node (lf 81000833945388945089052676) (lf 15704342539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634421388) (lf 128651317035048) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 9150611991234194735176) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7453277321781414592534) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 14227767348) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1035945570495938646) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 101166210170918) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 8855464059666025971736) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681115941660810297348) (lf 136351656640566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726957799) (lf 7305631303900850290696) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375437) (lf 1071984262045827140) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483101701) (lf 10469212171) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 1053944574500093992) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 14630764634) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 8560181039900245147660) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 1008922873824018516) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 8486340038001930223660) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 9150621000632472748108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130745) (lf 8191246163922941165590) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848892909928580) (lf 1080947480969248792) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 109959619084340) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 9150621011627589025888) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 8781650069469870669862) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 10469408796) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 119859250413626) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 7305703361494888349704) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211615))) (node (node (node (lf 73735) (lf 94567060717612) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1026930672914726952) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101141137) (lf 131957099724906) (lf 15101141137) (lf 15101141137)) (node (lf 202317723713584) (lf 1044936278552674324) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473613) (lf 119855828156506) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 8633977040986658373676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510256153) (lf 8855446078252865290324) (lf 6510256153) (lf 6510256153)) (node (lf 3252619) (lf 7305658338692754096160) (lf 3252619) (lf 3252619))) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216705591) (lf 117656200593460) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 1053968765098475622) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 8560145030894435418160) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 57729259970569) (lf 8855473085556978401338) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 5534689831825006821388) (lf 66527500738601) (lf 66527500738601)) (lf 3342697))) (node (node (node (lf 79791760605869319544422404) (lf 12482723851) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 1035945568885194792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 8412679177889687191624) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 7453205264187376533526) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 8264843990133075312664) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8855491092258906521644) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 1080980467258097748) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462613) (lf 954846692342661144) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624729795) (lf 1080992560946430004) (lf 13624729795) (lf 13624729795)) (node (lf 15571132642) (lf 8191020976244990836744) (lf 15571132642) (lf 15571132642)) (node (lf 3178821) (lf 999907981276201030) (lf 3178821) (lf 3178821))) (node (node (lf 88521156264080) (lf 9150539909450900865052) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410282221763) (lf 117661435084876) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835899593) (lf 675616912738271244) (lf 136904835899593) (lf 136904835899593)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 83571943735320) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 125351036878888) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214727) (lf 125358687682646) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 999876089398771724) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 16643981323) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 954857684640104492) (lf 4228259887) (lf 4228259887)) (node (lf 5839052823) (lf 8855491107652069310536) (lf 5839052823) (lf 5839052823)) (node (lf 7986798647) (lf 891813891356016662) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 8412490000317058220056) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 15301640244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 1080981566769725526) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 855785095410728998) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 85765396955164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630151028807) (lf 8265105215404137693238) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288167) (lf 828752500516749320) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 8781695123058330501190) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214409) (lf 131956428636256) (lf 13893214409) (lf 13893214409)) (node (lf 131407411994831) (lf 7010438369321756573716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 981902375571374166) (lf 647215) (lf 647215)) (node (lf 62125695688745) (lf 117659287601196) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272597) (lf 8043744303011894837332) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884563640414) (lf 8560289131788860375062) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (node (lf 12752216242) (lf 112158642372660) (lf 12752216242) (lf 12752216242)) (node (lf 193520556818464) (lf 1053965466563592288) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457321) (lf 104465953177642) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 1035913683047710748) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466154191170060422) (lf 128655343566906) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 891813890416492552) (lf 62129454243941) (lf 62129454243941)) (lf 3490145))) (node (node (node (lf 1122439) (lf 116557292929076) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 981896874993221672) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008919579920498832) (lf 16107159664) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16175194345) (lf 8781541973183208931348) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 1053965465221333003) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 3691421747) (lf 3691421747)) (node (lf 8120967241) (lf 8634103163766457532500) (lf 8120967241) (lf 8120967241)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 8265042148516679974936) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070832476190) (lf 1035951066443415604) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 1117021358905032810) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 8560181059691454447664) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 125354795368476) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147913) (lf 112163608428616) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 6124985642184786214924) (lf 62129453998121) (lf 62129453998121)) (lf 3457387))) (node (node (node (lf 684626317392527492) (lf 13422878792) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 1035951066443415592) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 9150548940839411433544) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 8191093041535610290198) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 83566373699608) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 963870381587218484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 9150566962934502342742) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 1044925280483098660) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 8486466127796380549144) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 102266795671606) (lf 15235375299) (lf 15235375299)) (node (lf 15571132580) (lf 828744803935240200) (lf 15571132580) (lf 15571132580)) (node (lf 3293509) (lf 1044946176573243466) (lf 3293509) (lf 3293509))) (node (node (lf 123156108083344) (lf 1026906485403975708) (lf 123156108083344) (lf 123156108083344)) (node (lf 129207314800843) (lf 126457528238156) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461640) (lf 693631311247785996) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 963864884028997672) (lf 3422904355) (lf 3422904355)) (node (lf 1053962173263995074) (lf 117661971955796) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076604459) (lf 7010483400919983849484) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 14362001419) (lf 106507) (lf 106507)) (node (lf 3288703013) (lf 1117018059967332392) (lf 3288703013) (lf 3288703013)) (node (lf 5704818709) (lf 8412724213885960978504) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 855766396733571094) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1008889885857480728) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 963872580610506804) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244826) (lf 9150593984532266614870) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227925) (lf 891813892295540772) (lf 3227925) (lf 3227925))) (node (node (lf 720660063086346376) (lf 8412697165899917639704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412161093) (lf 117659958689846) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 7010456377123196321800) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 8191246185913173721150) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 954846692946640920) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 12214255656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 14362329174) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 101164465553420) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552835717) (lf 1008916276754251848) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 1053936877918650412) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 1117002667207360584) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7305766419586253045782) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 900803493190074392) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 1032244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195735) (lf 1117012562812010586) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 1044936279760633894) (lf 3211553) (lf 3211553))) (node (node (lf 102265051635858) (lf 774704901304713244) (lf 102265051635858) (lf 102265051635858)) (node (lf 98531217821735768226848774) (lf 1008906380545622070) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 7010510420318724866056) (lf 135805726941383) (lf 135805726941383)) (lf 3342681))) (node (node (node (lf 10000343173) (lf 126452897726504) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 15435874344) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101173961) (lf 131956697071716) (lf 15101173961) (lf 15101173961)) (node (lf 1080995317913600174) (lf 828753600833699860) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 117656804900950) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 128654404042796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120967255) (lf 8855401042256591503444) (lf 8120967255) (lf 8120967255)) (node (lf 2040033) (lf 828753601236353050) (lf 2040033) (lf 2040033))) (node (node (lf 84023517546408279781031942) (lf 117657945423896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483381) (lf 1080980466318344244) (lf 483381) (lf 483381)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 1044957166320730154) (lf 3260715) (lf 3260715))) (node (node (lf 87971467575444) (lf 8633895967397272535068) (lf 87971467575444) (lf 87971467575444)) (node (lf 57729259987013) (lf 918836587021303866) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 8560145008904202862600) (lf 62129454243913) (lf 62129454243913)) (lf 3457381))) (node (node (node (lf 22541129293829) (lf 128651921014836) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727649128457) (lf 1035944469373550632) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 5903651740395191353366) (lf 1974505) (lf 1974505))) (node (node (lf 11879456905) (lf 136348502573176) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 8634058105779951190060) (lf 12550824099) (lf 12550824099)) (node (lf 12691900401952093700120) (lf 8855473099850629562452) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3260681) (lf 8560145022098342395936) (lf 3260681) (lf 3260681))) (node (node (lf 1677910025) (lf 900803496814116888) (lf 1677910025) (lf 1677910025)) (node (lf 12819316910) (lf 1035953265466703924) (lf 12819316910) (lf 12819316910)) (node (lf 55531981545509) (lf 7010393326728413020168) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473719) (lf 1071961177267748926) (lf 3473719) (lf 3473719))) (node (node (lf 10625473221738958618640) (lf 10470015004) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 125357748158536) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 666609715228344332) (lf 136904835916005) (lf 136904835916005)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1080958476085461032) (lf 12013854883) (lf 12013854883)) (node (lf 182524098199620) (lf 126458065109076) (lf 182524098199620) (lf 182524098199620)) (node (lf 131407411962059) (lf 747674506776330252) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 11812577444) (lf 1117019159478976552) (lf 11812577444) (lf 11812577444)) (node (lf 14295908500) (lf 9150593976835685220424) (lf 14295908500) (lf 14295908500)) (node (lf 8121147495) (lf 1044917583901704214) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029715) (lf 774702702281457688) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642841255) (lf 1080966172666970164) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 9150611998930776129622) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 1044925280483311652) (lf 3162391) (lf 3162391))) (node (node (lf 828750302635262088) (lf 9150593950447406153752) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926681115943860034904130) (lf 126456051843126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131407277777123) (lf 6125039683181291503624) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195211) (lf 1044943972181000260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 83571944439832) (lf 1089541) (lf 1089541)) (node (lf 125355869642914) (lf 12482723880) (lf 125355869642914) (lf 125355869642914)) (node (lf 1958095) (lf 128657491050586) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332299202606) (lf 1071957875780075532) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918828891648401540) (lf 1053954470104891403) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 135804116066455) (lf 963882478899740748) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 999881586957123606) (lf 2039929) (lf 2039929))) (node (node (lf 7822122132367603810436) (lf 1008889885857579032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136351858475160) (lf 1008916274136809524) (lf 136351858475160) (lf 136351858475160)) (node (lf 1008928926708973774) (lf 1026943868799320160) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 8191246172719034187814) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 112162668904506) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394310) (lf 891787497708011528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 11543830572) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1032232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101173905) (lf 131956831289446) (lf 15101173905) (lf 15101173905)) (node (lf 62129856913457) (lf 8781442893991406600212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 1053962166686400523) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 7822320301741961707564) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120885273) (lf 8412724220483030745172) (lf 8120885273) (lf 8120885273)) (node (lf 3187075) (lf 1044936278955327514) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 126454038577176) (lf 118209782145171) (lf 118209782145171)) (node (lf 434205) (lf 1008923970718318644) (lf 434205) (lf 434205)) (node (lf 7181492323) (lf 9150666049822886068324) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 999900284157935664) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 8633913981795782049820) (lf 2214846491) (lf 2214846491)) (node (lf 57729259986953) (lf 8855401027962940342330) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 8191246156226359771144) (lf 62129454227529) (lf 62129454227529)) (lf 3424615))) (node (node (node (lf 79790579942186610048679940) (lf 12214255627) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438613270563) (lf 116556688949288) (lf 32438613270563) (lf 32438613270563)) (node (lf 14430150867) (lf 954873080621727816) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 828750302432985110) (lf 974947) (lf 974947))) (node (node (lf 1450129) (lf 7822122132363240767512) (lf 1450129) (lf 1450129)) (node (lf 3557187605) (lf 1026915281496997932) (lf 3557187605) (lf 3557187605)) (node (lf 52232909905995) (lf 9150639019429028773972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195149) (lf 8560181050895361425440) (lf 3195149) (lf 3195149))) (node (node (lf 2214797321) (lf 8486457120597125791768) (lf 2214797321) (lf 2214797321)) (node (lf 4765294659) (lf 1080990361923141684) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 6124985639985762959368) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 127555697705028) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938201) (lf 8486457122796149047324) (lf 123705863938201) (lf 123705863938201)) (node (lf 99740291233317385788735498) (lf 136352864600136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 8559955859918876213260) (lf 136904835915977) (lf 136904835915977)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 116553870114856) (lf 29139809902627) (lf 29139809902627)) (node (lf 13758980237) (lf 14228111444) (lf 13758980237) (lf 13758980237)) (node (lf 15772434634) (lf 101164465340428) (lf 15772434634) (lf 15772434634))) (node (node (lf 81000834017446539126980612) (lf 16107233392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1117024657037197352) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 8634112164368642523208) (lf 5839151175) (lf 5839151175)) (node (lf 8523800663) (lf 8191147084731138834454) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 7895981166252251250712) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 14362001460) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001951) (lf 9150639020528540401750) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 1026904286380720152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681115943859833552900) (lf 12214845494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777095) (lf 8560009900915381501960) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 8560199086184591867974) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1080966172666970152) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 125359358771296) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090799) (lf 8560289126291302236172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 1035940072937799756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712016057) (lf 8560181045397803286550) (lf 16712016057) (lf 16712016057))) (node (node (lf 954848893111279748) (lf 100065759117336) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 34638576115755) (lf 954875276826345524) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610177982670) (lf 1035951068054077536) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 8781695105466144456742) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 963856087936040988) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 123157785346106) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 8560081958509419560968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151))) (node (node (node (lf 188423) (lf 1105972) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1035937872303685672) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174882961) (lf 136355146301546) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792662138928) (lf 1071957876316946452) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731785) (lf 119855223881739) (lf 2214731785) (lf 2214731785)) (node (lf 131953275027600) (lf 8855337969871575646252) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120868937) (lf 9150593983432754987092) (lf 8120868937) (lf 8120868937)) (node (lf 3260675) (lf 891800691847544864) (lf 3260675) (lf 3260675))) (node (node (lf 963870386017198214) (lf 10201579544) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 69823216705567) (lf 1008926169741606964) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 9150666050922397696102) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 891809487940780080) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 117658213859356) (lf 2080595991) (lf 2080595991)) (node (lf 7047028745) (lf 1035930177333149754) (lf 7047028745) (lf 7047028745)) (node (lf 57731139051561) (lf 5682263784414951669772) (lf 57731139051561) (lf 57731139051561)) (lf 3359083))) (node (node (node (lf 79791760605869320014209030) (lf 900822189115768890) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267570048622602) (lf 1117010363385823272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 8486466154184659615816) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 8191075027137100775446) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 8486204919017992585240) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 9150666019036560490540) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1117009264277127252) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929289) (lf 8043744270026546003992) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161600707) (lf 1117024657037197364) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 8559955857719852957704) (lf 127558718603428) (lf 127558718603428)) (node (lf 3195205) (lf 1044943977549987910) (lf 3195205) (lf 3195205))) (node (node (lf 1008894837687255184) (lf 8265105201110486532124) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129206375243971) (lf 119860458373196) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803273) (lf 7010438364923710062604) (lf 136905372803273) (lf 136905372803273)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 83571943833624) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 126458199326806) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574827) (lf 1044912086343565324) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293082253) (lf 1106046) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 963864884029063212) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 9150639012831959007304) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 999900282413105174) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 9150359763266782461976) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 15435874356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451359) (lf 1117010363788755030) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 101166210383910) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 10469310492) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687899719) (lf 8412679167994082541622) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 8191093033839028895752) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 8560289160376162697290) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 100064618266664) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 14362001448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101190349) (lf 136354475212896) (lf 15101190349) (lf 15101190349)) (node (lf 131407411994799) (lf 8559964871516177481748) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 1008923973335646294) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 119858310889516) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167561) (lf 8265105231896812109908) (lf 5839167561) (lf 5839167561)) (node (lf 1720444884563640382) (lf 8781650060673777647638) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 8486340027006813945880) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454618) (lf 963886874261880884) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843423) (lf 1080987064327864416) (lf 1843423) (lf 1843423)) (node (lf 3522857) (lf 108863999754282) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397517) (lf 1053928081825628188) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489772093574) (lf 131953878499386) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500755045) (lf 999900281473581064) (lf 66527500755045) (lf 66527500755045)) (lf 3514795))) (node (node (node (lf 1237127) (lf 117656804573236) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 963886874261880872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1080977173958426768) (lf 16644030584) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 132507192074417) (lf 8191264177221939052564) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 1080987063388209163) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 8043744281021662281772) (lf 3959873587) (lf 3959873587)) (node (lf 6510157849) (lf 8855464092651374805076) (lf 6510157849) (lf 6510157849)) (node (lf 3482023) (lf 909828290536620064) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 8486403077401597247512) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251522628260181950494) (lf 1053965465221333044) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442819) (lf 1117024657439916144) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 8781541988576371720240) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 126454307012636) (lf 6375596055) (lf 6375596055)) (node (lf 15638012041) (lf 116561655005256) (lf 15638012041) (lf 15638012041)) (node (lf 66527500509225) (lf 666609713483513868) (lf 66527500509225) (lf 66527500509225)) (lf 3506539))) (node (node (node (lf 7379382255801213173892) (lf 13690830859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 1117015860944044072) (lf 3288703019) (lf 3288703019)) (node (lf 14698569875) (lf 963880279876485192) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 828753600967917590) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 837753097467265048) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1080963973643681844) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 8412724221582542372950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349909) (lf 8855401009271242670104) (lf 101715631349909) (lf 101715631349909)) (node (lf 1017928978064261315) (lf 8855274924974350483510) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1892455) (lf 675614715459846152) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 1044957171689521246) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 837764092583575592) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 128656551526476) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117020816129425608) (lf 7305604284502109274124) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p37046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54287bc29d01b60b0a841c05f02ee420a87ac0c30c9142760ec805905ee42727edc5411fb543ce24a8536a15f012c09643c180c60f02852c5330a6a40be23b850a8edf1ee43b74733854e01640ec90af0e6640ba39bd0a50e6d0d7e15381d9067240bc1af87338e661ff43b547938ee21e4a7fec0491ff901f6023807c8e37202438d50f184423ef2877c06106120542876c3b3096d43ae02e8049010143a61a489c88dfb171c80140bf8dfa02fa873c0491fa943961ee8080a1c703bc870c42b0199437e07790dd885a0332841c1510036420a03ec17300f91c263f18708a1b7022c3a750d98f021b8286bc71d0f05435603083d90b3e0efa869d08f03d543461b983eea0a7414c05f50cf854240ba866c7830f1f202c3c746f780aa02fc37b88090dc201cc0028234a0b30b3406645258d7614923c2c0bf20b2050237dc0bf0dee1bec40487fd0dc21e14038800707412a6607090ca95272a3454986271531432e03082ad0199432617b903ea18f031416b50c58aca08c2861c031012d42e606c841d2171430605f86fb0dca01ca380c701017d42fe35d835ea17b01540b18140a17703e409a43ef8c0e0fba85cc267079e1b5602a86d4a16f1b6c1d3509182c6424285ac6f7017d08d611a823c8fef20343fb867aa16719ac16b50b180aa095c01a806ea15f0ce41ad50ad8dca1d42855c16301ae096c14d903ea0c3015401b83d500e140fe02a90610f721cdc11d8011000a40fa830c0550dd21c5c8305053a0a608fa3b6c7e30ed942a6389871e8e931ee43a450a78196118a3bcc7fd0ef11e2e3b8878aa14b1ee439146f98df202fa821c339017e410c0cb50a3a0ee079a827c209209d428602a80d1012601c484fc6e50de1427607b813e84e70ce4139509b88da144427a50998a2234ba813c061204d425e1578366a12b022c1394bd98e7a201a5bacb75068e2f62849c3471779424602a80d703a2079c09f908f8e261ca237ac7490f721bd24e7c347139d41b6070828b20d94236156824a8e7b1fc439e5027855a409a845c68d0d61422640987ab901a1eaa401c80510051bfe37f80be8f3b20343ce50878d2e145436050858b7e3ef2407c811101e4072382c70510161b8a841c0e502ee01f2840c42f019941fe21d8532a0fb017c18281508e8320243a0507b840a161c12050798ffa1cca83bc7290dcb1ff4372507380b2096c839507582c6079a3a7c057017e41640a347438e861d3c1624ff1808e3fc2839c03300dd1bbe40586eea0e33ebc3e0506f8ada40d633d90350f8141b602680aaa0cb022c02c820520ca09d4398905790161d0a829d0570e651cbe02c90648dbb035414482c48db71e2c05f86dd0e011b3e39787370d9e1b6c370878920a541ae37d80be8dab02fc37b86fb0d9e1b54370878520a7414c03950698ffa1e12833c7370f721e22832c2050479418e1b984a1075141860378003027d417e0248fd08e9f202c3a7505d8852033282dd059017d415682a80be8e271ff438950598e26415e3fe86faa0ab1bf47f6813e8eab1b6c3aa5053800e0e8a387c8090e1d4146037902b817e40ac370504f85660184181824a8e431f8c390503ba0761cba826c1d7027d412e1598322a0932024397504780ba01f238ec80b0e391e064048780a08b02fc821c71d10161be2820c0f902a11c5638a87e30e6940fe09f806f207b1c3c81dc8090dc140e6393903790161c1281ac8110fe940ce36d8736a063204c3ecc80d0fb108d639b80bf0db61bfa117c22f003a08d2817c205047540b608081aca057202437b502980c20acc813c2090495020e02e8082a04b0184159820904991fbe40b86530dbf1b7c3f75023803e00ac1164fb18d1a3ec2810c20f04221a2280fc14d0645407634686c0a03720043abc80d0ead406607681faa02f032c29a50159fce00b2809c04d0461404634c86c08ec320443b0500f88de4036093848ca0170b7411c82f88ff31fe433d47a990221ea2804c7a910221ffa803c0eb059d1d664028758a00b0e4400b877510121b32801c6bd0ca2119640788110fd1116e22d80c508c9400610583429fff12ac251810a9ffb0174073807c89730dd425c4cb988620dd42044cb581f204b2659ccb30b7a173465a4cb3997216fc6594ffb858a3fe639788090e993fde06285329fc33f8435c4ff5886e12ac297476990121da27f9c06307761a9c1dc4ff180ba03940be807e9fdf1e1c7f6c7e30e293fae1dd859b8b22166c3444fe9819200b27f3c20b041a1a227f2c06308620ee27f1c43308113f8635185309fbf10ec0664fdd8cfa1a0c25a4fdb885a14ba7ecc6a10d713f5e289853c83ef03940bb81f69fab039402e818300f91ece40487b29fa703040fd4fd180ba0f7c0404fcf8a823f3621684629f97017407380809f9303ac16b4fc78562192225cc431080112ce25c867f09653efe2158fbe9f8b150421685329f87017421583db07753f0621583db07713efe1ed84629f7b1ac42b68fbb90021f0e40687c29f730f9c27c4fb781fe04240e34fb5888611540664fb38d1a16d42dc85bb0c363ec635886bf0ffe3ebe408880e9f5b04240d44cd58d0619fc2da85af056a092a663ccc719aa13046824cc7898e134c6634fab88e611d40164fa98a2211b42794fa79f4e131c2658be49f4f2f8426e8c1a9f4b309461f84c517dd) (ReplayFast.packedGroup 6 0x187c35f520ba3ea122a904c4710915481e21d8648a40b038c230520386ea0eea900c7c50fb547fe07180ae88271e6420944fb8a3613ea8fec471092147ee2f98574a3f3068c0e551f78d560c823ebc7d70c1947d63418574a3e711bc24651f18a1e40728f7c6ab029a0c82306c61f0c1947b62a98610a3d70fe428247d78fae1e528f4c6ab029a12d28f3c1a30a0d479628984f6a3c704ac24851e18aae155401651df88e2141282cc2cb20b147760f880cca3b7154c2bb51d98f321eba8ebc08d010e10428eac42d08b203328e9c46b09f1474602c878920d240cc835800d0479473e04684210f7d473606f80cca397006c116515183ce454404951c9809e08ca8b6c0ed22d9471e1b983cf238b0e8c86c8072a38703b486e51c180ae12844068fef028d46fe0db8092a37b0a741ad51bb806e036413383d500e546e62ac8610a36f0a7437f876f06b546d606a840d007a025a8d9c03707920e8c8d8d0d900e146be1e683d31ead46b615790b2a357011405651a988ee14128d3c101034d469627f8faca347024c8a881e8a343077417b813ea33f11dc2938504a33b03ec0de81a68deb0a8410286f48357069c0d581090a091d0e13e82030e85466e24a8522a1ff158487f51998562465a2d3c5a10b4e1a228cbc66505ad46561bc83770d11410e04582a32085464e3db8522a323151433682d705b2032c0548460a31f10ac1dd518d8fc21eb4279518b85ea43f28c4c46b09e5461e8008232a30b0bc408c50b381de42ca8c1c437078146062a081fca2ff01c48bed09f012945ee0bc81f4a2f319b416b517782f641f400d9046a2eb154c2ba4363855e0d8a8b9c17b1ff942763a28713213945c636482d6a2df0a94835516d8a8207ea8b5c05f019945a619c82a30e361d048b4801104f145a619c81d9032d459e17a8368a2cb0d9c8b1c36922c30b841a1515f855e437a8aec36f0741456e31a80cca2b303e40ac515780be44128aac15300520ee28a9c1e9012a45463778726a29f10ec891514d85ea08fa8a5c31906221a227efc2b71fbd452621b84ab077d451e2a98616a28b1c1c37851438ab216d28a0c437077144fe38d8198a27b15cc34450e58dca1c1c38990e500e13f460748fd0a277060419551398c9a178a89bc42b077144d67f38232a26705047f686d6a143199c850513188561172850c0df214144be0618368a25b1b84839508f8a76126c0f4908f02813fee14d85830c9e3fec11e512b82821c3c38151298942051a893c48702354496800822ca2470adc3245121828242a40cc4363860a0d8a884c20520921d0411d910904f1447e81d90cea23b0124823511b86de0e8a88cd0e30c29445e2a281faa22b10ac1e05113887203323a1c2990e8609d2888c3db21d5443e30a8c68a21b0adc066510b8f5213ca884c2f521df0cd41b146f581261bd413a50e5823612fc0a050e3856e0da2868c0e5218705f485ec047208d42e6076845ca16b0c940a950ab82c64132850c54508c50c96355831e863b0c743408324a0f7419c1d150658e8e1db41ad423580b208d2829c05920a53fae0318feaa0c7023485c46cf80b61b3a1afc05906bd09ce04582729f4f0a7416443ef811a0fba7d2c08d21a1149621385249023016c83d480d883e418a405c0872141202607581fa900b3e9c7d247fd80c643923fdc06321c51fe60e890bc8feb074485547f1810e430a3f3c2a120c91f96027822c80e70154039406f80aa01ba03ac05500e901c602a807080ef015403b41978112065a11dc0590475025e04380968133021c04c4275811609d20ccc08903310676044819c874b016c1d243a380b60e8a049c08701250fae04683ea8743016c1d043a980b60ea21d3c05b074d090602c8240847b016411e423f80b208fa0a3c057028d050602b81408287015c0a1414580ae051209fc057027d0fa604683e887db02341f64095810e025213cc08b04f109de0458276833702240cd407d80be01f23f1c17921dd1f8640287f88f9f20143e74765900a1d923e2c8050f891e5e40687968da71ff436947a38ffa1e8a383c7fd0e0d1efe40490b48d9b2024366478d90121f823b9c8090f191d7e3b9875e8e7f1dcc39f47bd8f7e1ef23d8c7bf0f611e7e3df879e8f371efc3cd47dd8fe21f723e8c7f10fa11e663f887988f8f1fc43e346d990221b623ebc8110fad1f3640887cc8ee31dc43f347d58ee21f523d3c7710f4d1dfe3b8877e8f731ee43f247d38f721f4a3dbc7e30f6d1e963f187a48e571f8c39546d190161b423bbc80b0eed1cb6405872c8cf71fec33d46d98fea19ea00bc6d9002d1b5e36b80168da71b4c00b46d18da2005a366c6cd002d428e06b80552145441e19c81d905460d6a867c059219d413607b8057209944060e79100a1ab10ac86a508d80c242327e0c0631f813efe0748fbe9f9f03b47e7424b80c2092a129c06104a5093e030824e849b0184126425180c209421ddc0630775055e02f815682b3017c0ac407f80ba01fa042c05d0109055602f815482a7017c0a9408180ba02021dec06307790efe03183be8773018c1dc4fe586ea3f927e5c0491f95417e074905ea20b0adc840415180be05e40a850a3a14601ba820c05f02e24102881c16f03d1440604480f50362065a87fc55f005943f602f8150a1f711bc245507381b241ca87cc05f02ee)) (q (ReplayFast.packedGroup 6 0x4cd46b653378db21ffa99ac165093a20a2999c05d1aea017c6b5931f266635b424e8541117d4cce02e805f03c6061a998c78720d23fb4835800b02814c7e29c931ea65f15442bb4db78d0619f425b4dab9b6e36aa996c65b0c914cae3018601265315442bd5327a39e1b82992c2a721914c86824823ca63f4c7c01184dd09a2137c45b882d024e21a42dbc34f107916ce2db867d0b654c7e01184dd09a2131445b91f311893b166ec81d11ba939f60db8e7c9bff37fc76281b51c1137fe0db81b11bfd4c3e031805f1ce6057c722526b8bca1a9c98751b38d1a1af28a2c3f90c2142c61b983e89d07075c9354e7d812a451408d4d83802a00148e248a7806e01c4452c393108b1ddc371484186de46ca41fd0ad0589008e9908022904b0324031805f0a6a4c7c29945f78bee209445f84df1149209626484cd114d17de4158825098a20a2011d323107e008c362932680474c940ad805f00c63ad40308e831b06008c75e858504be211442384bd0d4216d442086830915008e02f80631d6a0f340308e830192031c0608019004617d42fb90b304663abc2308e971cfa00dc1b7840b01b2096c85888450dc612f43bb8390a64b360c02f80611d06031c06081fd1cee05bc40e825f04b63af48598e96907f4c8c24e8d8302ce20fc994881c907f01840319323093a3cbc6c19325018e0ca4994883f05ee0da47c3532980c2018c79780c704be096c7cc90b31eb5360e031805f00ba360c24e8dcea647017c0319322a64b4c84992532781920304231532580c63dd402f8e9f093a4c8e2598884a6430324031805f0a6a14cc351931f88ee12da98ec1651af94c6e98d816302d238ea98dce4302be39ba98cc2410e2a051a98bc6c508c53cd633384629e674c5c7998f2f0b023cd298bd3171f32160c7cd53178b0a161c7d153159eea161c7c04db784aa36da989c1a3038d20c606380c1232d207e418881ea623096c12b8efea61f018c030930d8aa216d2985c25b1e954a7606480c125394c268239307803a092a8dec1d323794c1614d82348d9f1b3c11e53038d061a1c1095301820e03f40e352ff85c20cfa97ec36f078a0e8297dc20125f30aa411e52f7891604ca97ac04501ba01fa979c01f004a00ac978cfab091d4bbe21c83baa5db167c93952eb818a030c32552e981ea06d40cc44ff89fe06b2973d02104954b96278819ca17f078415590bea5c7075c07b8146a5c30df434452df82e2054a96ec50109714b6e1508240a5b307740a352d781ba020296ac04f0af521760e481cd01f606b241bc4350c1e0df420147dd8fba1eba40fc81b104e045c40f483190ba20c408a883690bb044c088885ca5a7018406652d190021f0c2b552cf88de4b363558688a22b44541f052cb808e020a964c67705e54b1e1c592c38a9615aa80dc6ab096919ce2e686730f8e15b433786770d62406c17946738eb6201c17986730d6119c628992c30cea19c4962c60920621af2961c51324324ae2242c675090a15ba960c3f908314a862a892a0a57f1e6c3e452bd8aa6184a95dc6ab09614ae628984f2a56f18742a78608a56b02a414852b38576194a958cf711b860f247bc52af9b4a3c7c1e48f20a55b3c5479186071e514aae10a856ca5531f143f652a784723c9a952c10d05e54a8e7a18e2d05023d42950c5e90ae94a7e1448e16a53b1974231529b9f5e1afa94cc61b0d7d4a5e3e3875aa1db1a9c8765295884218bc3dc86fea5270d547d852918a9615b2947c5db0d614a361f38608a51717442b6528987ce13ca943c4710a154a16018806e8b1f163c34452838dbe19428e3c41d238d4a0628984f4a4ff00c4038909f0fe149f63f08814a4f740f409f5279855a49ca93bc2e7068549d604582990dfd49ce104824ca4e303bc230526f88420dcc2c383a8a4db161c1d3526b81ee1e12934c1370811499e0b38144a4cb1a5435f526381d60332930c439077d497e335842b08bd431613d90c4a23b039488e480f901e1ffa92ec5cd0ae23eee7dd86b0a4b70eac016524780be491a92cc47723cd495e2a5856ea497492c19852558ca6494e36f8806a4a346c41d0524f82ce3752926d08909e9492e36381fca49313a43d386eaa48f018c259524589e20fa2921c04f0265490606181fca47f181c1f5523d8e421bcc04a419783ae03dc0cb51278082449a91dc01b05d548e63098cb8a46f121c272470587a6121c3828070a46b03cc07b8dd68e0b1c1408d5233820e06b23c2c0570f0948c60eb819721520502917c281040a4252916c203050a4252915c55b24531aa43445227818a030c32352258532080c13e8274a44710942c083a2a443032c062824d003a020290fc10102b1480e2189202a0b7074482d8144a43b0d4c19e52198f6220643d787dd0c3e182433786bca42f0d9c19d916485b3038405742d185b2030c1684b6b8152073250ed217143a288c2e88b6a943b176c2e68a1ca42f2ddc51085d516d1485690c9217068e485290bd21724320d1c3518b170cfe123425e8b14a437188c2e48652a433485c90d86a3176619fc24684bd1761485e351921724320d3c4e48bb3024e2ec425e921b8d8e2eda90ccb03242f0d1c1a586a3136a2c5c0938b15097a48563638b1aa42715242b652118b121f343e0520f8f8615b2837c54920dd04de23b8506826304dc00d8130a41b) (q (ReplayFast.packedGroup 6 0x9c00d82328df71bec000800f24a14c7e17f824ea6370824127530f8802451a982c6850b694be606c86cea5b71a1c19152d186de0e92908c15722b2063a8d7c0e30161360e13e90f68d9f360c36751ab840a4b6a8b8c347124945460278134a25b0e3492b469b8d361a4434b8d58a2574c6c6be931b02ca36427cec5cf1f3943963d687b10f8a20642b6866f0d81326e64b8c9b0c3a328264bc6230c3e325a854c6a90aa216ba839c0e705ad401e7ce8c950bb629527cec5dd0bb22a1a7cbc5712552194a27fc10909fd3e3638a81449ebb01141ef92d69eb703748d54f35808e03e40b9812e9e6311c42834f2d8aba00b2777c34306d53b6e2cb92ee9daf042428181ac9dab10cc28085329d6f040483e4eab8abe0fdc30849a193423aac4d38221135d3aae10e821f137526864cd89a104462672740c0eb22e207f2321c5b30b5e0c6c35381588c83190406586429c6b188c35f88150eca1f3c17c86770b1138ce2a492130c464842704c2ad049937fe854819c917f130c26484cf19ad22d6347854925a21ac2459c8bf116a131c45948bf89a6130445f4d7fa66e1ac22fbc58725f1006600c85f7079a017c02e83c51afd373e0df80ac9b9306fc0d44daf80723d6a6b6c2011ad9365628081a89077074406d8784905708b42bd48278832117240fc039036e034c8a845f78bee006424e810d103e209c2a09322904f0f0c06480c108c6209c45f84dd0d8a2312413c06300be12cc8f9850f1075207e0b0849d021a018c02f805d030e20a4259850f0a7e20ac01184dd1059206e33f8687064d0e066da845c82d33e047bd86071e81014e0ef84a1028100664138063109200641e180c90182151479a4019904e018c0b480191db60f5c46d8eee803317dc031816900c23b540868827261e0084839829b0dc21d0402981af003238246ff81a71dae0cd491740198bee209c0b4806300a606bc086930f00c23b5483986e90eaa0a6c12d80d901820064055827b0585014e031805f1ce603cc086930f00c23b5483986e3206e00cc029811b1dd20e046c48ed682d305a40e8805f00c6075475a88270a7e017c03183c30192030423186671d6e0f547554169904e17dc1e180c90182206c22e84631b2a207c205816901ae00cc03186670cda36bc1ea825f00de1b8c3778d811c6536be0b480331c6a3d746c0909f20e5207e06480c10786118c22e841702d2035c019806300a6199c3368661103e0aa46d783d504be3e34993806e9b5f0aa40b480d700c6014c7cb8f5d239e44b26cac0c901820f0c231882700c60184796866707aa3cc240fcf9107aa3e7240dc8270bee3654394881f0dca05a406b803300c6018402f881b1d0203cc872481b903e05a402e810d07860324060805f20e6061c40d8daf1b6b1b2422f4daf818e03040318b6b089a0b4c8d74d958a72209c2fb816901ae07a42fb881f835e043402f805d030e124c40f48278bee373c4134d81836e36026c4c08b040a1b426c0c0d3012935a63558326904f209c031805d090e3722413c05d00c6017c6c08161021a00849828daf1ad236546c481a9037e209a6cac10d1b6a365480384931165401e031805f0966150c7e94d9580ba018c02f8d8102c204346ca81870362206a6dac05d00c6017c6c0816101e6075c0a08711206e06bc08d80411b91209e0c3882723e620a26d7c05d00c6017c6c080f31b5e36240eb912b25fd36be01c805d00c6017c6c080f3018e00840d481af02361c0c383870f0de2050405a81d1012636546d7827b0502401c6da530580c6017c8fe88b30966143c2938023116a137445b52ff807206d408d529d823649ae383871e9eb706dc8a94dcf9b9e3d6a8bcc40d0129373e02e806300be360424d853f1b9d39f601c80d31cf93e6634184909eb70174031805f1b02126c26284cb00462382797c06300c21a9c2da4e59a4a619426e8c2f50289372e17b87f49b771a9c25d4d798512025a6b9c5510ae9236e33488da9ad7018c02f86830cfa12ea421c8431b7a0f4c7b44843879a0f146dd45f79ae60f346b9806300c217dc1e98f2c8bef35cc031805f0bee0f4c75545f79ad635cc03191af1ae6096c2fb850f248e210a6bbc0d904b60a6c3df87850dc2000c03748438936210a6b9cd730bed35d61e583d11b9135ce287924700c6017c02e8d731b02126c4424d738a1e491c24c88849ad7031c060917890730d3c41c484987a60f5c7c745f78bee21246b5484b840a08d2397c2a10e5d2126063806310920f3429f8f5b07ae42cc7cc4849879a018c03088490a7e3cba424c29b04b635cc06c83d702ce21240ee90c890931b1c425880f109135ce031805f0a7e3ad2407c80f211535ae2fb853f1ad535be6e883c51b9935b612a93049ad7018c02e8dcf078a372a46dc0c701820b5a46cc1a325fd20ee98f8023107623822fbd31f004623842fb883b89ae22d22fbd31f004623842fb84e31056049c41d834f10c517de02e80630bee35cc1e98e588bef0f342fb86c7004517de2fb805d00c235bc6ba931f078603240608d6b1af223846b68d770b0a174c23188db24d623626b6d31f00ba35d42fb8d6b1af20f0c6b64d7980be01742a081869adb01740308d6f00c6017c94e8d790b0e236c35385b90d0612da6b5c53f1056138c47045f780ba35d41e193330bee017402f8d6b0a82) (ReplayFast.packedGroup 6 0x16c421c83b8a8af10cc29954558ce22b22a29c1c126714866236851b243213caa28cfe70459513e0c884f8a7af11b49eb4ae7869a2b9a56ac4dd15a951360868672a897049c2494cf98a2633e2a24c6a90aba1a22a23c51b0a26341aa1ec6830cfe50f2415d3df105551160e08490a887174c51c5441869a2adaa1fc34d158950f612385b899ff146c67f543ba4a2458aa1cc685067950de10f8a24a86b1a9c344543385c20d8419e5431809e12429cac5130f5a20548f289dba72a4072415c82b13b63042a17c627280640c493249db8d8a1b244ed500986d20cf24edc82b13b6402460a8c0b0892504e26e8bdea7db3eec961500999720f8c2028407019610d4015837b06fa302460b8c151816144ca038c0f27da40243539412a80f500c8189428a7fb501c9fe542d84460884500542b86f612c29fed3fd1369501e1a79406935f0d3c4d753e58f721e22804c24b0b7120ae36286c913b640249f2882b0812110420354298c4e1a5435e5009a7ca276c8045427869a2b2aa12c34d158140261f19009069a2b042698acaa8470d3455f5009963a40249a28b24a8432c9ca0fc34d15994f964ed93e508521012a0ec2db0685458e0d4916306814c260739308a8371f4c3c44a138442284aa0cc01d2119505e28a86bc93770d444dd50858a921a3c842541585ba1a7436c5413898e301aa08c6850685503e23b92ba8a07140c344540d95960d34592540b869a2b0aa04c6a7076612c2963c5d3258d501e1a689a8a7e71a3c9f952e186f64b82a02c4c109a633fa415c02b003e20aaa01c54f0c4e1822a00c34d157526be1a689aea7ff0d3456353fd86a22a6a415c37d10554fee02680aca7331a4461349db8d8a276c99d935293b74e64364933b13b54fe62a885e50ae94e663649398a7ef088490953f58852100a9f9c5bf0d614fc6110899ea7df1a9c2d753ed85c248aa9f5c5d513394fa61ba843108054ac6065836896e32dec5b892b11665458e0d49162a7cf06a41a153e5882e4f8e3368290a7334e6458d53e1814e0a42436cbc310d94f7e214848b08e611c420447f38fe612ca9eec42908c54f6e35385b8a7b3048c0164f9b8c4e3e6a9ebc51b09e54f567d5848a9a2f10a42044d03825a1242645c2211471258668b8d03191613844b04d17993e34ec2628d1699f3145467c53d396220d1c5d64d0389ba132c68148a9803222a243ec01910f94cae995857ca7a31abc36553cf868e2efa9e6c0e901014f2e014801f02654f261a38bb6a78f0d1c5e04bc3868e2f0a9e2c34717694f0e16e82f2a783134c61d53bf889603329dec4d318514eee0c891d2a773187c32853b786fa10229bcd3790a264ed63d888190d794ece35384b09aff153c3478d7e8f931e7c3e453b186fa15d29ced39d16494ebe2e2938b26c34d8440a53ad88f600b29d5c14d09654ea626984d71915323626984d719194e9e341867d09614e9608081a8a74703b423153a189a62c6a9cfc13909654e761a789e4a73717343295381a7022c8a9ccc4d316494e5e9bf8b26a72b0d4c0c8833ea727179c6b9539183220d4c3f082db067d4e3e3ec938d8fd619427cdc51b1f354e2e34a86230d794e262a5928a99db4d0432982550b1133966728ceca70f1a8c258538581de0b5a9c1c6a10b5d4d269a48b2093b30d3c4ec5381869e278a7cdc39f1f3533963118ce4a563189c958537f869e279a64cc61f0c4e3262699c61f0c4e34ca673c61f0c4e339a65ec5130a2a32f29a7c4d5269d4df630f862716dd4dee26384dd18c14de623592b8a0132c6458a8b1b164a2c9c23592b90d1a40229bbc47b0d114dd62608b4ea6e7137459553718a26203a9b7c34f13854db628d8f64a6d7152c878c5d521e14da600f8232a013402435853678f52474a908d21103194d960278294993b2c541a38bb0939f187467549bf939e26fa64bcc971939276e1a789e509a6276a9b1c22b0af5395e7288e570d76394a9b0c80321154d7e3119264a6bb2c6c9adc34f13b5416e02b905aa6b348042b64c9589a2134c64a525d8d1a49729abc68d1f794d562688b10a68727249a15353962a215e1a789d4906720cc42b535181f604d263ec4d109a612f463e534f89a212f44ad534d898e25a29a5c347069e272a4e7c34f139d20ce1a7883293930d3c1a389c8a6930d3c4f04b018d1a1a4c580534789a612f45a953458baa2852586c4d109a62cca4dfcb0d069626fa9a1c9b506962c0a8d1c0d32345423e0ea908ea08707648214e338b7a38ca45ac5bf116936be0698daea54f172c953510381ae440a98fc42d0a6947060ef91c09ff709747fd52ff81d607f26bcc0f525fd00ee01d8d789b1301646c45309855a4c22424c3cd109119c630f8670a5cb076c972526d884a49b292fc0ef24bd498e1579262a46303dc91851bf807246fa27dc46d09f509ce15182729f4f036c7d343ef88420fba7d2c41d1f4914960f0852490230a94408480d80b62032405c03110153f863638fe0841f083c98f4d81807236029a0c5bd242545ee075917a8ffb039c3fe47f181a21fc296bc04525ad4cfe2c386cea67b068c284533b8346141c99cc68706853ea61a3887490a30d3442848c3811a230c7d488cea66f0824125533585c20c7a945c22125154cce3e2856c8fe74aec820479b8f361fca993c2ad04a14c8e3e1873aa4a3)))) (q (q (ReplayFast.packedGroup 6 0x507448890fb09aa2aeaa0ed46b24822bf4a10941d0a264d642a5861f29360d3457c82e128ea0a1c2e8834d1429526e23585130d3251cc40987ab0fee3e8416d8191068551ae1a68b20a6b343ec63e42878a96194c13f828726b24a0257ecafd03221b14920942128d651c6a568b22a8d74bdca388abd157e51ac5635471a5ee50741a68b17164251ae34b909b0c3e4ed2a0ec34d16312bf6a4d91612482508457e86c5283a0d4c19f82db25ee0d345568abd15922afc563869928d55076920942115fa1b14a5693ff25ee152c30f86c3102a0d0c16d834d155a2af455f869908da1f8257ed16112c21b14a0e8353067e0b6c57e8b1916422be45918b1728d7152ca39846d24f950764b0941d16412bf634b869915f950762a58b1915f22c5c34c901108da204ca0e87f692ef144c28a8976a5ef144ca3552818a96182a920c1a32502068ca5b925908ee143c285802307ea0d0c170945b014a51c4a57924103914a06a5b86a324b211dc296850b27d2100c25b8029003e4a0497b817123fe0722a5bc1a3267252d60d191e72967249c28554b1a8b60d0aa57c125014a072a47ec21f11f952b61a68ac8a95352a455d54aba5521962a54c4d1156d529e2a7869d0c3a529611c8588a94705d40bc81c6a94300740138132a77f10f49df549fa3a652763ee8608a227018c889549b877a502a943c1a3250d52661f3840ea817502c58e5497a8822c42a11d423163152569ff8b20a90b1ea43e05483a32a0f02a08c7c90ae14d5625a84b7086e14ca209c4130f5d323e0e381c9009604ca630c2b525cd0ef61de8c8e8be3520c63084c912b10ef62f883bd16352d36a428c73098625721dec3bd034617c45a694110bea4d52a49c4df18d952461f192b6a91f03b40fe5427857e28f27cdc47907560dfa1dec3bd0be22c821dec3bd0be22c62637c2bf1481219e329884f0fd10ef61de85f116350ef61de85f1284e31bc5a685f5282215d44338f9b12c2008aa13cb4d0be2509c3628b22a91b10cc202548b88f21a22a44c61f28bd4eee1f193baa90f40dc3c1484f9f5e23321dec5f1077a213aa42c4bf09b225e2a41c4c509be25a2427cb1b26aa2c522f8c5f1109e068ca08484f8be250945a6834d283e4ffc55f884f15720f9c33886c51591213e4278c6f1f3615d2a40c3290d7151fe181833c8be350945a685bb0be2179c1a6941f27fe2b24562861f0d2a400c287851326762afaa3ec3e7256d51ee33f850aa8f3187469b5477841216d2a3ac7e91f5e487436154738c3e1a6435e547186d20d02a37c433080551a640387d10b112d365a68b25169a0ef4a33cb1b288b134c58a5427964e2b5458953738d4e4dcaa09d3ef28030ad4125537b87664fba9b9c3b30b692d365a69426a503071c0e580df015d35a60a68d68a45311ac7dc5219894a1a2271ac55124512d365a68e349f4311ac9404f9b8aae1554a334e35877a50025b9cb7312c935ae26984d709b62572647c3bd18fb500458a4c6f803e02945794b7389aa13646474b7199b21374637497599b213844ba4b61857e517a5afc2e706792d7634c8e3496b7187c7d84867833e068c2ab85551fd2219ca334b4d89a65092599d41318152cbe3478b72961b2c345998b6309a22d22586cb2f161a4dca597cb2f09ae2d0a59cc5cb163d25964c7896509a225ca493c4330a6921964938c7d26f62192596d45b0679249e59c8b2d124d2ce665f8cd70996318a596c4c109ae31ca493cc8f097e341a432ccc9098a31b242dc68d0d261a3c5d4485382a60c721ded209077a216ca2590fb0d8a214c432848b0d06249c2fa8574924f2ce449384c916592ce626f84c5125525864b08b5b0a222d524b0c5150a262d3242dc49310b6122a1ded0fb0779219e2998d6a90cb2d5c5a78b3916be2d945b0886387ce4862430c861125e133c5a7486189c2131c49543bd877a1b2a42dc68708e60d0c0e08af2877b14c442993f9288a0ef42f985750d06155c2aa8491080e048c095802d1fd2031c430886b10b6219c43188650c96144c31383e71f410ef69fc88532896122c249868308e615d41de865b16ba4b2c199896128d22dc25aec53116ae2d3c5ae8b5f16ca3e6c597544590565112a36d45b067d51a627084c709ba256aa33d45b005a518e0cf8342a8b70b9c174802ca8ab07b40e680dd030d514e2ab8212a8532e4c5c892b7171d40e606580c505a5345e0e381cb01be07f2579cd1708312bc620c8ae981c6118a573c11b207207a2429d20910a52b5e30f91b295ab0f9c338485390a6507a466c627243a4992429d42310a650949ef8ad5069a4ffc56b88cc95bf179c35c4ad78832122ca29849295ab1b14a134853a7be5094a34885315aa0d3426390fb15bd2b561a693ff119b2ae41f3945490a74f7ca129469083202944298ae7119a0d3457448cd8d1a187ca31945d0ca216ec2ba8551119a519a429c68d0a26214c1a6945b0ffe3ebca1491b30c3e137457992a115ad214e28980a50d1a0d344298af515aa519c950857515e216ec3119002a8d351149fc93ff28d2508aa35c515183151a6289834d15722b141f39406a88b106433385750d061a14a228342a8cf1a0c2ab855527b34f642485411a82215d2a32c4670915518e3f6880328b551862dd8d72a8bf4954845545d8c461714328545b8d6216ec90554598b6a) (ReplayFast.packedGroup 6 0x3cae216845c9b8f3d546e3825b1e5528be1aa8a2e9aef0ad4126495d92ba25642708c6292bb136c269895c99fb01646bb4cbd97820d545ca4b738a2a33f24bcccbd12f125965b989652926335aa79ce9f1e4a3d3c6df8f651b963b82471c26104aa369246ac8e311aa144446348b9917212f446354eba9ea53caa6dcdc11ea2096c79353d98d5611ec1728688994f3eac9ec487190e228525b8c1ad03952d366538b4d16e1407e355901ea8eb053418e534f8d0e0c7a666cb3317de30542688c3e96672ccc26b84d317c9329e6538cf709a235025a6c4d709a632424c2cb4d28e925e665f851b199925de4bb89850a3625e22f8d34f0be126264c485111305534e78b93111b611bee02d86faa903048c24653c7a78e2c92996c1ef0d954c065d8835517094a0e6198513187d2f0e5e18b26a3bb1d9440a4fb381fa03fc3444e598d1a534a455c0c503f922a60f680cc8d5b1ab478b825f1b61009635294808033154c2ba8019004a4e4c9fc86ca804b154c30b8435265a00642a98617086a030c31b82b1256a118200cc5530aea154c30b84350d9222a484488ab045608a400c8649254200941ff887d23ba00b406681a1013e0722012c401004a2f3e8ee80cd013e2172587c47f0a0d00662a98617086a1b2445485bb211222ac00c822b04521b1c30d80c70c7e4c045874b2f9632146c58b4b0f880200a40d684b906f6122c5e786c9165e2c3c9e34b2f965e2c92587cb0f1cb23eca429c33310a53ece358908b0d222f463478d14979f1aac7d984b6961f0d1c5e88bcf161e2f6a597cb2f24a64a0a980c3ff005a068423f853f0a0d4a0e364865116452cbe358908b165d3ece0a694db25752c3e28d9360915702a495a83f905620b5c0f8885c91530a4c147809f10ef0ac416b4019a1121b1c2a98617045208ac00c857490e30d1c51746ad84ba099c6d242eb95f20d5458140198d9210d42a98b0f07fe0bac33f847f005a018403180c7003219242f488a9115621c443b83551f650bae1ff84350aa61ab431f85950d120bac980802123b91ab636484350c92031c01681a10a0e149c2a186ad26021a22587c5bb042a10d430d8553080200a41bd82eb0d121a2c0d686c90a8a071c0868b0f29d64f3c941875a961f2c9435888070dbe19445878b7925262bfaa75c34705e60b745be50898aa6184c84481a306820adc8b250898aa6184c2ba865b2112154ca7d85750d9617d422d50898aa6184c2ba865b2a0a53eca7585530c2e184c21a840106f615d4a7e86c72a061a0432d84b907c60a4404f861b29fe0d040c88c3318be49345ca8699184a12c428786bd211213daa7dc5530c2e184c0549363256a0fdc14982b10cc608a416b80c101d600b40cf81c8a9d7154c30994fb0d9253aca82c2b127094d869b091b2a9d7154c3098617086a10041bd857529fa53ec2bd86af065a00a425c8291013e122ca755503a1c60cf2a75c6c929fe0cf41a08681037e070482f818f29d653d2a80c7410e4953fe89185e908bd53f601282e124560cf41b09123019a197c04f8290a9f7154c30985750cb64f42a79d4f3182953d6a7a84c129ea136c4a354f98c3e400aa6ac3bd0d925352a7bc51b288953c690e920ca9ab5254a6a94f10a962b3454d868d21e22802a7acc07099e2512a79cc2509862552a78d42105060d345914acf8baa283a489cacf09ae136c4894acf959e138c48a4ad1a9e22b442718916a9e3132c2678912998b0d344954ad995b2135c2608ad095b32b642658ace98f3331426b84c118f1331663484cb198953be5ef84cb180d53b635385b0a9d743f425b54e9a91a20aa68ec68d0d223472a73c1a30a15539633f848aa8f351e47dc4a598a9618222e9c5d30baa173452c54e3855e0da2a70c6c90779537e35485b0a9bb175452554db8a86323aa6cc52724b14e363e1938ca9af07bc92554d5a9a25032a69c6970d322e82a68c6c70779493634b851b08da493435e54cf818a14daa66c46b08da332221fc44f087e03323eec7dd1f7133062638cc0a9971a1c24554c98c3e173c80154c78d4e1a24796c55b1e5953162608d08a987068c19f54c189b6241aa5fc51b13b552a62678990877b0ef469f54458b9a4d8456b43bd877a131ca2294a9069a43ec55e54bd869a2802141c61f050552ee23589db90021ffc3d58faf13b613d2a22c3bd09c25114a5c900f124952e62638b16a88b51141de54b783460d0aa57c3e7272950762f6941ca95b0da415b82b30b651f8616e86990fc150d623c855b28694a0623c922a850f144c7d0908920210a0e2e682870fd61f0c3ec929105064a0253ec5bf0baa29f2a54cd3f18fa134c1dec3bd2819526e26d84c112f151e6a429256a8eb25b465f84cd18c5442e88587c0a5374a6c3f4543786a64902a0ec3b30b654ffe170833ca4831a5c236851b249a1b02052c0a5039934fea128b1a877b0ef4a1292409a6734cca3c8d3ea4830ef458d4afd8c3e174435e8aaba0e24a42509ca13069a50da509ca1315550ef61de940b0d8a2bf4a384aa7a7fe2a9a57ed421077a1b1457e86a324825074807942328ea2b1c54d94a91576187c235949b295a1ae42f7822f285a190478654ad8a960ca4a168aad25221a6416e9034a93717445005475a8d6144c30f834d29360a1c3f494751f5e0b84a398af8a937174450a541d95fa)) (q (ReplayFast.packedGroup 6 0x3c2c7a882551e4d56cead9826304b23c5aad9ceff04ba3bdaad8c3890ad556be2c285871cc9450e32391430c9156b600f80809a8f10946a354519bce37746f484250402351e1b783c520f52a3e1e2848713d12a0e5418d47150e2a5c2de8a8ea4a7494c32c4a83a8a256b454285c5150556b62df85cd151951462e585d50bb635126a7c04928a1351ead68d4f0b92351aad6c5c30ba2355aad5c5d71a9d564601a9590ab53099c03b55a7856e191a98ec16f263935ee0b781651af5569612d93a886170c2c81055a3804e04b2ad0c0310125567e07b8140ab3b3ecc096559b9fce4722accc63f0c2523560e8816311a9565e27681a8a15b42b416155958b261a22734c1d31cd1564e17b8144ab230984037558f893a1392ac6c03100e1562e0828158ab1312744ad5587811602246fe50d383a2434c09f558585320b22ac1c0490aea08caac0c0e907be118c96b845b085210622f3c5510bce15daabfd3370092030c823557d81ce55ee15682d6996b011c65a557981ca07f266dcd2919b6134c6a3557788620dd41e0557581de55ce1ed8080aae3160c97d87390faa1782ab7c00f002a08d2ab6cc4112ae07944f3556b8562431c7e353e5a7ca18aaab4c4270c61559e1fc850aaacb03e40aa5563856a0942a36c14d03194e3e35186b8a62f1a3c31386bca5f31a0c283850b06fa51ba93ed27d0d814aa6219840095d71a1c34084b495b72b6c48d84d31229247e56e8aeb09aa247a56dc4e109b62b6a902c52103321c743da51af8c3e4e34948517f8ca24aa42b5512987fe1412881c47b096d41c69af9071268141968458337900e1b7ca2e4207866e081c8329094a183152c3e395530ad9421e9c786089faf105c9024fd380be51b4080802c9bf3161c2c18f769be70a6c97c4d638f861e742b882f10911239e076905c91c307040d448d380aa4302463d021049d23163639316917b083c1e0948300560c2c12748b983be126ca8948b788464bf2459c0e900ba4372445c41d06e60e8243dc0f5039e066243cc3d3081a45fa434c53b03aa440a42fc1011b2920f620b91af015a0134147470580661c1241cc1df225120be1b783c5090e0e42416c0e30852105c056801f08011ef66fc8d6304be37ca3ddc0d900e516de35783328a7b1b9c03841938ab2184a064cfed0281008e011888b098e2212011c88b0b6e032402f805d110a145426484bd004620b445b818723fa078c46987bd06a614f43dd87ab21360644a25848f107a1a1c0c9833f10f51ef684388190f7a3f5a2dbc0c9111616dc4738023117a47f445c45b790d2231a064c0c9118e16dc445806300be131c26488e7105e008c0bf849b093214ec73945b78b6e0324463888b00be0174264882f024e3f4c0c645b7819222e444540c991160324442851500462382064c88b019222f401185b710be231427088788b6f032445e883910d2008c44585b7099220b22dbc0230b6d21a6263888a9073008c434888a8193222c06485351166008c41c956310d3131c4345563804611c444584c7069e558c41e483988e220e2459c471019214d444585151073217c1a38838905320cc445956109c2134c33f88291102403c41048299116138426388b3201a20a2ab1c88b11c21324806882caac3222c44d80230d46227c28a8884aabf3d9c2c38f62aabb1094100907aaab70f8c3084879aab620a241cc87923ce20e2aadc1271071235606b81e720ee01c245ec88b11aa145428988bc8b6f049c2db55598a2652eaaabc5cd2736494e92986b0aaab36942c38dbcaaa708541474ced8a92204c40a88170f861f3c36f8cec9f333e642bd5551a872184a5b0c5db16c1238624a88b3116e12f44704e338d2a38caaa5c15d2a95553e05484188077035401d525f87b2497a8dfc0d3237d4b7e07c92deaa9b038c88b5295811a4a5282ac05720a946de0e991b6a323038c8c8510985424422998c057266141ee2c3907b0bed552e0e89512a7531cd4373806f000a08f2669c049202931e63e1857098d331e429393a918d2137466955498a264042aa3c14f0645534e7aa94d2aa8b18e49f755438cfe1a0408540dd81ba02baaa0c6850cfa0c82a9fc5a90d1154f62358488aa771aa42da55398c0e3552a9bc557045215daa23c1a1023e072a691c2e503592dcea238b731a4554d678e82571b7154ce3559531829a12daa97c02d033e51b2a45c2e1203d2f46355948a8d371a6c5e8552d8d922012a77d4ef0982135c5f0552b8a4e04daa94cf0b1c5a0a147a14805999a122c2378804978f0d1c5e355278c66184aa92d3df0831548e35d8f04a6ef1a9c9bb529f824a014277dcf39253e3bea7b0cf611eda1aec7b8502fa05e4c7c2845521868e2ecaa8fc5550ae92c3e0d08b0ea59b11dc966551b8196546aa8ec2b10c25546e06282ceaa331a142ba5517820243f28e5c027239554563d491e4aa2703cc0a055118c0e09d2a87c37b080154360a98322aa171a0c2bd40198aa60062a84c825248d541e0a6901f23ee5416159824c8c970adc3255503886e0eea741c4a11d0542d685a831ca9ff11fc0d094ff28de142aa7fc5050a0e100c0d08fe8a9fb1aa47aa8688a62300cc0384a2f945e289a471c8e31b3a4c4477b54fb8646041434454d38d564dda7aac2e31ea9524e0a4818691c7238ca6940198032184a7aac2e50059) (q (ReplayFast.packedGroup 6 0xdbc212859520f61e1c00880c8ab27017424a8dd503a2379cb3983df07b637bc6f484b304ba16546f0878722be564ab39cde701d202048758f8d1bb637a412a82590b2a37846f78787235a564e7f695931bc93e360248ddb04aa3784b0c8dd51bc6039c04281831bb207440ad82591bde080400f8edb1be20aa48d6918f1f8237942bf849505ee3e34120567187ba167c91083baacdf017407380ccacdb0cd4b35c1af034d59a60e9829d0f7d599e04582a320d5598618c96612ccb05e46f1503b8542377a18cc14d02ee40ec6f283110632598c6f484252c8e0adc6f85663a32a3f02b30c18f060a379481dc14d00be40ec06180ef01d237846b0818f06120ca46ee825b149a28fc26384cb14863ed451c503b829a017c0ad82f50172106cb098d61031e0c2418683011bba40ec6f49483232a15fc89b83d91bce37bc830825f0dc24124ade503b817202f420d83cd084a37c406682b11bbe3784102825b047640ec03b565f86ea3f02b2ecde306123772b2dc06f2cb300dc6f3565783ba59566f1965386123752b28c2991bbd593e13e8ddeac9b05646ea564b841203a400e808107ba37bc10885792be2432cb24cddf1bb63784146827d04c62822b23c423116637b2b22d64301ca0f7c04256438306378ab20c3091bc558fe9838080a83716046f395f1078e488ca0d85e0a8335064040563d80ea097c1328ddd2c774cdc6ed56398606378ab1bc3711bcd212e045884a847f08fc829904900025762b11c0e92c460f0c8755623ac46036c6ec90e71bc5588e82f8def0c9e0aa4b1a96332c4558d612e825504b637bc6ed905f1ac158ce2c3842520d241e41d180150bed58c606c933f2c5f0f246f3562d81b60754b0e562b80ba03a47ef56299bbe1cbc39c87710c5618143038deb2c4f140465c5625ac36193c2c1825d053608f483c96238ea20b22b10c16f2b5158762c1825d2c3a587e0458ddeac3b0a6c11a961b840a377a7fdc58304ba377c102872f1ff6412413e86e11bb6379c8dd91111ac157462a08534a193375492790c8a9af073442f524b80ce378a8d8c36f1bcd45ee1308dda9b13378c408c17b094b0f346b0406780ce37640a881790202375c0ec8de5225e492a033c1cf03aa074c6eb8ded1bca487c25284ad00ce57446ee4067a43e12ac6ef8de92a2e05ec6b083cd092a056c03390e31be1019e033926d000e46c2033c4250b0e081404582a900b241ec1d1825b0f061e248348de12066204417a806720d645ec0ad88411bcd019e06b80671bb236240788150a2f7545c6eb81cf1bb203ac8bd94d725fd45ceb0d8def04b2376c8b98de2ac370f7cb0cc0e72c2f584c04255ffac2657fab0ac01f1fa157fe042904707ba006c6f495ff21f9584e0bd8de29ad7193c6f082af0ff516562c3836f084a0ea2112c20304fa08922c7c5950b1d259604f81cc92bb25944ae8d6b09c613744b65611986e134c606560fac120d24581560d971a0d545dc560b894612a48104e6f9b22059c7374cbd997a317a83acb8b06aa2eda56dc0d720e9247e56d891e934f12bc34449159eaa47da474c8e9122a26ac08a89a6922b04440898a9c91d324544748117121d13ce23684f2ac130d341a38aae927b45c449e560782c60512b02c36f244555161d89544aaeb3f0400f9574ac07007c1dd4225a12a0d1c112527f81a249fab00c04b026957fe17a88109467287c1a38a3294eb344c2ea8a74abfb49e414955fb866647daafcc41727d157de3c2933129b7004c1d04ef59b3a3c2c79382571b81367677a825f04b2367277acef704ca369247bc8f713de04544de4da38d5a536a6d0c901148607944cf4d9b820e069a6cccda11b463bd46cc8da11b463bd46cd55f5890e0f144ac4c658ad23192a4eca15285a29126d1cda104c6099412c8da29b3309746cc44f387ce527427955f38d021a142d745e38062178cadb87d50dd53bd612f826704ca3bd2982c681260957c66ed85691bcd435e0d981e8901b203486b92e496c3187c5b055ef855e0332af6c3f5083157ae2a9802905d2184c8a38343086a069420055e9851e0a4c07080aca7bf155c114857aa13f4f7caa74939871a4b0a491c43522451fc684f87f091d7248c49c811711d5579e1d784b6abcb140429752bfa19616c220ac415257e15c2af1c7810f4157869f283a6a1b3436444555df882e038c214845ea06b40d42b555dd853608f26c0c6ef1b01576e0ea8daeabb31b840374d2d83ba544a670d3a5068532566708c951a59575e26b95d6990f321c64a8c64abaf137466755d598ca1734635498b99a213844b7498989a6136c4c5482f808220ba4bbc97713122642555caab2419529634e94a4aba703ec6ca50c185764302ae8c2b325cd573e7d9802ca9a7534c016533d87f24cf277cc43b086646e26d5c4772a1d368677c8dab1b413be677c825b04ae3c0a77ccef904c23c6aae6c2092391572eac882612159572628991b295cf03cc0e88ae681bb011406e510b88d6152c1c6856b07ce442a944c46d2511182e30f860a8a07140c1a155c78876569aa93c5592a4d571683c8751058547fe20b804b23fd570e2de95c18c461a5480155bf9ec6161478e55bd854e08fa9a7c67f269d56ee6298bbb06aa2e3a99fc425267d56e624e954a914b00dc1b8840d114a56de0688072ab6b10ac1df55b3ab66) (ReplayFast.packedGroup 6 0x414081822501e200a400d80270d1215642a88ddf068a081419c874704e609e413d86071bd64c1c05f884b0e42067411884ed1bb63f8c10f8ded0d762f4a983c103020200a4010841b084e10942018ded1bd24efc7ff91368e8f022411280f10e8e415c39086f9033a109421084ed1bd232e46f54227ac82089a934c5a50b5a1a22925d2691be210942bf808902b6055c35386890b2637bc1e7924b0da940ee07680ef01d237646f08d6102c60f3cad442a18542377a113c0270495089681d8297004e092c81d82251be20aacb494225885e40ec14b8021004e03346ef82a31bca09341138224a4d3168ca9f503ba0763772150d30705423772307c4350c1e49a2033c1e100ce0c146f2566b87b244dab0cc42523271fec6f450a382c607440788003246a59ac85147bb84b61eea7c6c439056259ba6a3cfd51bb20f7c077808502b60f2c6f681d500ba58ac6f884270102007c6f3905f1bb619ac2bf96a51bba08041548d471bd21fec2158fbf07723e341578539092a08f46f287350d76464a6a3cfd51bb2056c1e58ded03aa351cb0c8dd5094259cab52c66b2af958ae15890809ba30dbc21283c50afe0e8c3c586eb006e419c6ec8dd11bba0904b1a8de09ba300dc1b78425078a15fc1d1878b0dd61e1c7f6906900b637446f080d904c201c46ed924f209e0c246f280672abb599c6ef4dd1878a00dc8338dd9055a42cc740955d1bde056c6ea90612c7a127405a8dd0a0cf035c0b78070848315fc1cd861b01de37742d982a91bc646b46f28ddf0a8a08140fe81791baa379c17b849d0482419c2ca55af8e7241243c586e10746001c03a555dacca3a02a88c7e31bc53ff61268ddf03fe295e1529510879703a421695ad1bd23f546ec805d2aba37bc1e580cd14ae378406d8ffd2c560ad46f28ddd1bbe074cb5385850e5e1cd483c872b0ea207acac285390c9a118a7fecde11bde03a46f48df10c9e43ac6ed82631ff9295e02e842d01d237bc0668de921960ac46ee95af0b665a9c52b555d81d210b4ad68de91faa376402e905f1bb65a946f08de7019a432c8af836f078a0ac46ee8de51be2074caae91731baa1274b3956a5a0be03a421695ad1bd201746f3836f078a03346f196511faa376406d82bb1bb65a7c6ea81d1093a5aac2128df1056a37746ef828d04aa5a92b55d33107415a9613e8a02ab5b5a9407495acad4b10dca8196a51bba167cb5556a9852e0a7cb5456ab9bde03a487590cb265e57c4b2456a9acde3782b53c25904ba376c7e58de0ad4b3f546ec8437077212ac6ea81d1092a540c2bf80c91be258ac6f282f7028a1c5c6ef9593a06646aa064cfd51bb237540e8959301915a8e038800707455a860ad8084ad3f05ec042569d8cca118ab4dd03d00ed5a6606d80d91bb23f546b05683853e5a0ab4bc0d92b215a5685b8074ad2758e46f256919baa5a3e7ea968d82ca37624ffcddf1bb63784146827d13fd584eb099046ad17012411985512b055a262128df0ad0f4b446f356858f6e1e1ab27c4a1074d416eb0f905a853b35846f2829d01ae572e99b8ddb2c9e572ab41c64f0591591617a824a9ff7018c06682b3055e37746f080d91ff5590e21c83c0a83703bc6f053099bbe4c1e14c82a51bc237c4077842f219546c624e8dd4a33303ac8b5519787ba37ba7fecde706de506a7ead199232e37a47fe96451bde01746f3836f1bc6439c7ea95f1003a006c3f18dd5093a46c4984824d1aee0ab46f893071bc14c26124932f238612cc53951b19bc63f5400e96451bde439caf881831ffa4c24127932f2c9146666f196431baa465c6f48ffd23623794b228def01ca01740c190e71faa376caf8801d04c6378415693092332470c1268df1096637b4854849d0d763442b21cffd2c82420a98cc3db2b5a3f0a8cbc42b1ffa59146f780e521960f6c8759318a23b0bdc86787390f1612749684ffd9bba59146f780e5232e37c488e8de12c863ff40428ddb04b20f6ca28511dac8659146f7864f04ba0394042911d078655c66ed95f12ae1465eb228def232e590c88e9319abe215f4b245197856203948cb51b1a362378a983c64f283546c61598303260e3f5285bc3d51bcd34ee2bf8ddf01160ab46f082b51be2015c14b92752cce1efc3dc90690e4a34ec317864f1bde167c6f491b1075134ee06586bb1bda14d429c85411bb205940f54cef83ba015c17b800d20d61d3c83c801104810036005800d2631327e24a857f07860ecc6f4805b216d31a614b82ad055e37746f2820505ee090438a92e28c5337c40618425084e10846f48ded1bd6064c1d98cb923e6149c7e686c5169a18a46348c9f1a7613446775681851a09f41308a02acff07440e9872d9baa0c546f24227844e03a46b04227840608542d58de90b3237bc0678035079e099403986e301de1cb46f0827d2be2089ab3dc15b02c6593687e8dd4a12b0a6413e90ef2129588624a84a12c9958561e180cf01da03a41ec8dd91ac258846f742259bc6413c6ed40c9892a0aa407480c92cf637a421582252cfe15fc2c18fc32c2a37ba112c05d0e621cd482b872d1fda05140a082f7000637948758ddb019a377c15782251bc159fe97d90eb1bb559f6009801502821c5411e567b892a0aa42c396772cf316546f356778f0e1e247f69033028259d6008823c81930f0c1ed8de91bce))))) (q (q (q (ReplayFast.packedGroup 6 0x89411e859b1ac20164b4c83630202375c044859d0dc61be41ce96590f75167627681f300d637c415882b7020604041a28dd71bca377c19c801b0186378415a8ddd0b1e27fc6f18205044a166c6b080cb0052009c82b877704e609e413d8605046210242b28deb1bce0dcc1f383c9006e0e4a2cdc17b208d163e12d96131ac109060f9806b1be20ad46ee80590202375c15b8de51bbe0ce410282b11bc25a641b180cb0112089407880290e6241e482b871d20d609e40ce841d0c0a1672113c1f300d637c415a8ddd1bbe08141588de12d320adc6f280cb0202375c0828103044a15fc2d3858f1bd237bc12e93070e6e08f2035c36303e604046eb8089020a040c11282271bc20ab46ef8ddd11fe1cc4035857f0e5e45cc6b0825f1bde09042cd8de88483377402c84250df2035c1208dd880d723fc39881f3044e37841568ddd00b204046eb82af1bca377c19c820502060d141b18089044a2f4c37c8bd71bd2161c2fb91731bc6358406b806b1bb205e449f4bd783e6089c6f082ad1bba04046eb82af1bca377c19c8103068a032c01483c107763ffc1ec8ded1bde1aec2c18bd691ff04046eb81f3044e37841578de51bbe0ce41568ddd040a0d8c065822501e200a482b871d04f2067430286070b3b13b42048dea844f07cc0658105020600a401382271bba16746f492690782053c127459d844e3774b4c8c831ac210940138103020a16746f181011bae07cc1598de51bbe0ce4081834506c602240828225004e0c24127857f24961b5440888fe8b3b099c6f78de30612093c2ce9594990707cc061801b2c25089eb1a969906c607cc06581011bae02241128029044e37b42138c831ac233ec6f48d6d0afe160c8cb83ba9adb5a644258dde99f75a642c38d6d2c46376a641c36300b204046eb8089044a41ac83486ff2066320c6f485870bee414c00a800505ea0ea4828849502b6055a641c3630202375c044822503e6032c08281030052143453cc3c31fd61bde1eb8dee8a1b59644694227ad320894014801b004e089c212842117a637a46f5857f095644dcb2f966b0786379c6b08def0c9e46ecab886e90eaa1f4c16290c50bc1089e11b80592d320d8c0f980cb0202375c04481050206089401486ff0eaa40cc1138de50a1a35847ea8dd91f4e193c6f7905f07be376c7f594508a1b0d8c02c81011bae0224112906b03e6032c014850d1bd20f34b19450d89560f041dc857f07861bda113d6990196030cb0e8ddf1bde0814aff85f71ac2089c6f4436383e6032c06181011bae041408182250052008405a81db039e07646f68dd91bca3f7c7ea9263056637c46b08de11bba096c1138de9079a4cfa113cffb095637bc2cd83c083e7008411380cd03e637946f18305225d089e0f98de5044e377408081030a1a58d46f08de306860d8a4d3d63707dd14362868ddf083603140f98de5044e37740808dd7044a10ac8ab842d1bd237c46f6858703b6212a286c0c503e637941138ddd0202375c08287471be210ac21684291bd237b42868deb0b0e13c44d38a791ac2036406b8de11bb212641e6824119f6320c0a5844325fd29e66eb84291bd610b46f684f1085637c47ea8dd901b6378453c8d470b6529e66ee842b1bd2161c53c49a7ac6a37843a98d6122ee378a3a9c25f235a37ba0f9c1011bae03c40f987530e42269c21d843524de37b24d3c7530e4207cc3a381011bae089c6ee81050206269c2bf85a70b1e37a46f790431bbe4c1e0ec822501e200a4102833910961cbc0ce841d0e6213b46f590570812181413c504384ba097c6f0966f1ac1269e01481f30e8e04046eb8089044a07641138ddd00b2040c0828021019a269c37f874901e2377c102904306a209ca937cdeb25ca0ce46ef49a7a4de37b4211841f1bd237ac307d6430c1e269a937c7b91bd249bc20e8deaa4df19242288459106e1a2425685348f7312acb2147538052040c08281f30dce04046eb81d9011208941138ddd00b21d1c05f8021083603343dc8ded0ea61cd486f80e91bc2358412d82c90c9a19247f1c57f0e5e377a3dcc4231bd203bc2d392ef2c2a37823a3c021019e42020f9c1011bae089c6ee80211be207cc06780cd085610b42148de91bda37ac278849924de5a1429241f39be204046eb81d9044e377402c8089044a07cc5e980bf20d61edc8348747092a1ee4b3c8de88f7312540808dd7005200842558ded0a4a13b42788deb231e4efc25c47478202375c044822503b2089c6ee805917a61bfc3dc903300523f8c6f687470b0e160c6f4966b1bdd1d1e35d82271bba0894ab486051bbe46ac17a874702ad3f8e5e98029230637a46f182271bba161c02c81011bae022411281d920d61b948348fe302ae056c0bd88112d4635827f1c2271bba161c02c81011bae022411281d90dfe40cc17a8ef9a356377a5e9c1030202109c21284211bda37a46f58fff2aed07ce6f882271bba01640808029004215fc5e986a70d52055c3a381f30836109c2128ded1bd214d47da913683e718142bf8df11bae076404482250dfe02fc3dc872b0c621aec6f68ef902b6076401080cd0a6a14e40f981eb1bb11d1e0808dd703b2089c6ee8059044a377c10283390e8e09cc13c8de304f6181c0bd8deb1ac24c1c42582572396376a5e9c57f1be204046eb81d906a6089c6ee80590112) (ReplayFast.packedGroup 6 0x2fc14e8df100420ac40f980ef01990d7617a859c83e70a742178df0817f37840358dd5017e37741ae82f71bca0bd40f981910052006c010836b28b63bba1aecde103e602fc6ee80011bd201ac6ea802106ba106cb2380cd01da35843fa8dd886bb3784b4c835c83e75a6414e8df1017e377403581912a8637540eb80011bd203c406582b71bca377c17b833903e60d740ce842309da37b48818536853b02fc6ee806b1baa075c04480011bd208942c384250b4e17dc6f0969919f60a746b082f70dee37922fbc5a7000237a405f8ddd0b0e01ac6ea8ddf093a31a22d3c0011bd202fc6ee858700d6375407880210b4e17dc0678409019a0bdc21684291bca37b46f590ef101917de0358dd5017e377414e82f71bca169c1b4429d80020a746f445a7800237a421280bf1bba161c0358dd503ae022411280f100420bd4204874f20a61284b1a8ded095b437c6f04409800237a40358dd501e2008406780cd085a10a46f691c11bd502fe01380bf08125a647048de08813064405f8409004e089c1ae4409800237a40358021004e106c21284231be237b415a8253019a0b94085847f08f6533a05fc027017e09061599639049502fe05f8def04825a646f082ad216509062bf8de5017e37bc2c98599048200046f48df1053b109414e435d800237a414ec06b1baa02240eb80f1044a12743a74241800237a46f8842500d637540eb808900ae08940788029004e0bd41648de12d32092c37c87010196377c38e878b067206742768613081237ac1b992e5075243cc6f640bf832200046f4806b1baa00842dd835d056a1d1c05f841b019a03b481d80ef01d237643708de11ac21c3c855816305ea0a7205fc06b000206442dd835d056a1d1c2d18dd503ae02246f48057044a03c4014801b0042009c05f8fed048220e49718ded092a10ec29b847f29fa092a1aed5432be616bc341810a8003169c6b080010afe0d740358dd5044a00a401085f71bba0bdc6f284ad016a077c0e881d7027637b46ec8dd7086e041c08492631bbe3784102825b047a41243708a7900ed12b60358dd506ba17dc6ee82f71bca169c6b084ad000215fc17a822506d21bde1578de11bbe5a6412d884a8bef169c6b084ad00020d7417a806b1baa015c01385ab0b3e42341258df11bde37846ef82b30c9e5a641338de503ba49d43aa95848b4f0f6c2d3806b0052006cad68081018a0ee47f9847b096912b625686f71bc912b62568d6100020d7417a806b1baa00a401382f71bba16ac2fb824a8def12b46b0841b000200a401080e9019a0adc2fbc6291f81169e0359690895b01ac2d3924f0959169e20d800106ba0bd40358dd5004e169c06185f71bde099c12f860f9bc2432c6ee45f78b3e377417b825b1bca1d4c6f045a78496377412f825b1bde37842cb96191be112b625680b90176106c000857f00d6375411280f1005201dc1e183b9092a05047f693a91bba167c37b459d85ee14f68718de4895b00a420d80f1017601ac6ea86e10e1e050424a83b906ba0f646f7849b1bda0d8c6f082670dd21d543709049017200042568ddd0b565a0c6f844ad9fc600021b1c06b1baa0084256400180d63754078802908560f041dd849507b635849278001017602e40a0903d0b1d0006014842b07760f6c6b08de7006e01ac92783d91bde0f0c1e084951baa03c401083631bda077c0a080011fda033c06c86e7019a378403a82ad04be37721b1c42b06ba01ac6ea802106c63784256d15f01de379486582f71bb90d8e014842b07760f6c6b083d91bde01ac6ea80212d3200040e881dd1bb237940768fdf1ff637c2000c02908560eec1e183c1092a01ac6ea822501e20d8c0a087851fda000429e436380d6493a1aec42b00360d8c1ae93cd1ac10d761ae8de12d3200a41b183bb0afe0ee40358225249e12b47f686e72b4a37742cf8def07ae56a22cdcfd52d1a56b21b1c06b06c63fb437383db1ac20d746f096990b1f0f649278def20c2379a1cec3d91bdd08ee12d87bb000a08ea1b1c06b1baa00a41ce8de506c607440eb8dd91bae3f5408381091ac212b41e085a701da37c41ec8ffb1bdd12b60358dd501e21254927814286c701ac6ea80f106c50e760358dd501e207741b1c13f2d1e493c6b0435d80d6375407880290ff60ac415682af1be237746f28ddf06ba0f646f78583235640cc1ed87171ac2493c8d0435d87720eec24a857f25b20d1638a91aa85930ab4120c0272c8908c63a7822785ea093a0f9c7230ede0bdc883406b844a03c40148101020604146eb808903e60d8c0358df105620adc15a8de11bca377c6ee96990672016411382311bd21ee46f6860f1bd64b9420f90448463006c0f980c300d637c41588de1056a37742c780590202375c15b8de51bbe0ce4102969906c6022411280f11bc6166c6b0823102b620440bc80771bb21b8437386e90e821da438d87bf0e561d54164835d03d609e40ce841d0ce108c60f9806b1be20ad46ee82411bbe006c06182b11bc2163c86782f502ae07cc0358df1056a37741208ddf040a089400d80c3056237842c7823d0b0a37bc02c81011bae0adc6f283392d32040c1a2836301120414078802713fe0e740ce87230e421d2405f8273084609ec6f68231095a44f21cec01b03e6030c0358df1056a37741588de10b1e377c1208de3040a)) (q (ReplayFast.packedGroup 6 0x96c6ee853d856a4b4a204d6990cba10bc2d48ddf0dc21d0429e8ddd056a10222d4cfd51ac2164c2d3d65900e5164e1e98de68a7b0004824872f219e15fc17a81511baa0bdc6f282b70c8a181488444ad8afe5a1a204c59924e619146ef8ddb0c0a48921b5cdef056242ca1b1c0d71bb25994b4c8de100ca0b243fd8de9079e033c02f962b1be2160486f80d71bb246642dd800102a643f445586ab09623ed434185af12bd0d7eb4c8de100ca0b243fd8de91baa12749278dd52d32378403282c90ff637a41e780b9016a02dc1af8ded21be10b40308ddd20861614b3e967707450d7e9278dd52d32378403282c90ff637a41e780b9016a0d7c14e964f00c216146ee435f879e1e1c3c58fed0dd6051402982f5000658f2164cd612d32378405c800105620ab46f88ddd1bbe160c12f872f0e721e2c1648de9079e49b4ad7849502b6054c92742c99ac25a646f082ad1bba097c1588df10b06377c39787350f6e1db41578de501ae3764164966506bb00040a990fd092a12ac17a8ded0d7642fc292835f066a13b411242c99baa493cb4c8de1055a37741578de505ee097c1588df10b06377c39790490dc21cd47f680b5027e000cb4a429d819e5a646f0962b1be21fec0668de90852051c1b98dea84631d041598ddf0c0e08c46f492ed1bb648943fd8de084630acc1a9837300b61e343b987810e8210840468fa50c0e08c4b4c92250f7e376c93990290afe0c5431883a91baa075c920423188421dcc1b986071f4a0d4c3c687810b763784118857f0c620ea4315851b0d2e196423286c084630acc3a08ffd04f603bc16741f386e610843c083a30b0e37742bf888b092a016c3b98741011a00046ef8fa50c0e13b40f98de1055a09340ff8279066a0ce4112c1ad1bad07ce3a080012d3248943df96691bb607740f081d91bb249cc6ea8ded1bae032c0a993a503de14ba0a3c3cf2445031e03086e90eaa033486582b51bc237c4b4c82672d0502fe1ec8def0856018c06687fb019e58946f040bd8a7607aa035c00d1bda37646b081630272061c29d8906804303bcb15400d9bb235840b180b9017602f40068061004237746f0806b1bca1d4c87182f5207d01ae05c80bb00c23774063841b264a410c46d8dee801b003415890de804301840358ddc801b37646b08de1001a058c05c80bb083601ac6ee80211bca051c17a80bf0a72475486981eb0c92000c39485ab0dca37a41e69066817f0bd46ec8d61001a02ec20d8535017e12546eb96070e2e1dbc8838dde828f35840068163017202f4ae540bf8836051c29a40219bb235840358ddd0836003405f85350042051e76a8deb083a37a42d5960b0499008600692351bae008419a963906d502fe6ec8d6102c604e420d843f1f6a47540c3914f0b5616a46f483cd083a12744ad8deb1b5612da035c7f51b960bd429e40218176106c29a907f092a13b46ff87f8801b0ad415b8ddd1b963792000c021005201ac6ea80011bd202fc6eb800d08361094211841d1be237b46f5850108023f1476a8dd9087e111c15a82b1056e05946ee8de11bca0f2c6e58d60801b01ac6ea822501e200840068ded0812051c0f98df12c3e10ec06680ed21be03a46ec8de11ac2058c41d41f3801a37b40a38021095a00046f482311bba161c0068ded028e0a74204806b1baa0894010963503e607448e18dd8828f10241188ddd000237a40358dd5044a051c1648df10b0e33bc6f282af1bc2377cb1a872f0e721e2cb3c4147819610241188ddd001a37b40008de900d6375407880b52d3237841b182b1028e37c46ef87170b0e564a164c409046237740358dd5044a03c415b8de51bbe077417b90da846300046f4806b1baa12742c98dd91faa3584118857f00d6375402b82c9055a3784b4c82251bbe022c1598de503ba41ac83480bf1bae042408380011bd234ec1d386a7079e0d722c9c2c9046200346f68ddf056a37c40458225055a3784b4c806b1baa015c1598de503ba1c043c9859320d61c4c06580f1003643cc3c287f91a76056c6b08c9f0105164e05f8dd7000237a427685011f4a37aa118c06b1baa00046f4849d05920ab46f0969900d637541598de503ba377c045822501e2009c1184409800237a403591b086bb1a242c98dee868b10ccaf242c9801a37b414e80011bd201ac6ea8021238610b46ec80cd03a203a46b08163093a00046f482252c5e1bea14ec021019e4372006c027001a377414e82b32c8a00346ee829d056601ac6ea81df000237a4250822501e20b24b0f874e8593009c1a2429d801a37740138de5053a0b24b4c8de1055a0d16204857f04990b266f280011bd203c40358dd5053a20e438981df00ae557214ec00d1bba0b246f0969905ea01ac6ea81df000237a4250850f017e375c0848027049e092c6dd8d3a801b01ac6ea800d05ee169c6f2400d853a37840008de906ba37c42c3834500d637540ef84a1044a03c4204800d0e9d169e14e8de1000237a41ae8df10b0e459c1a2c0011bd201ac6ea80f1055e377c6f282f7068a20e21aed61f053a3784158874700d637540ef80011bd2128411280f106ba1d3a14ec06b1baa077c0008de9094208940789699053a35847ea8dd92c3e05943c2459d8b0e58d40f9429dad32587c0358dd5044a077c0008de9094203c4927878483e74744ab783a8817f) (q (ReplayFast.packedGroup 6 0x8d439c911d0f1637541d284950585098e074826300b237c402e83cb0a4600846f045239bba01646f8805d210203246f7825d04b237a42c280591be23f546ec82b71bbe37943978ff91f4d0f2e12c8de9019237bc1318ddd0b0a19341698de104ba291a169c05910ee37c2131c0591be2017415a80e92101096607480591be23e346f08439019237bc7ea8dd900ba033414b82b5056e37746ef8de504ba0814113857f047a41e43a88d832222376a02cc0c91bde01642bf8581044e37a2120c0812442580a113c0e9263101660648def00b209046ee82271bb60964a28422780b237a421280c91bde379c1e3836f07461e2481982270482377477c80e900ba588c6f08ddf0e5e45cc6ea82f71bca0abc066844520e509061e58893044e01646f48425019237bc6f383c706de0e8c3c580e900b63f546ec8ddf054a098cb3f87012d32378486582ad24f2111412682412a6e0b4a131cddf019237bc993931b1bc20a346ed826304fa282a1e5c0591bd210940648def1bce0f1c1b783a320d2016c30d8fd51bb2017400085b307960124104802d0ab616bc32186a91baa409c81481d11bc2377c6f296992ccd0f2e30d80c900b216cc9978241819237bcaf88ddb044e01646f484251bce0f1c1b783a30f06415c0748ddf2c92080c86582ad085211146f582d304f6295a113c0c91bde01646f48de7078e10941b783a30f0e1edc0748fd51bb20214875815b2be20f2c6f681d5093214ec29186bb1bca378c8bb84b318ee4cbc63a4059885603246f7805d000201641138de104ba098c6ee8ddb0092082401683792b05089e02c80c91bde039c8658ddd07b65a9a02cc0591bba089c6f080e72195089e02c8ddd2c96089c6f680e907b602140ad83ca844f03246f7864f2d523f546ec822704823792113c4270d763e9c317878d0e9901660648def2d523f546ec82271bda07542ca8de50b363784b4c864f00b23e9a2cdc2271bda16546f286bb1faa37640ea84272d52039c6ef872f0e6a1ce43db87710c5e55a41ed864d0c0e118c6f585392336597a2cac427019237bc7ea8dd92c5a3784157966e844f03246f796a91faa376411380bb03a6073c6f28dd71ad658a2113c0c91bde5aa42ca8de12d32193c02c82271baa0f6c2cd405980b2017400087510e9a41e48e7823d25f637ac0ff8ddb06ea01240164595ad5259bc6ef82af0e5e379439a876d0f6e165417b8de31baa05ec1ae45958e5e1cd43b687310f1e0004399835b1bae0cd40d684ed0a02269c6f543198c1e069a161c1590632054a113cfd51bb200047d38de51bc605ec83e40c98e2a37542dd8fd520be03a413f83df2d4237c41e58ded019237846a3866b0df6379c6f484a1010a12cc0c483c50586326c63d40c9844e16ec13f8df10e2a0f7c07496a10102007c89b96710191089eb2896990b7609fc6f883df0e2a37547ea8dd901d25a841e58ded084e07446f48fd1094200749988de70b2a0dbc6ee83a90afe089c82d471587be03a4b0b46fb88560f7c6a396030ff91bde0ef81e10e5918c607790ca8c1f0cd48de45fd8bf259fc17a8de12d3258e46f285fd1bc60c246ea965b214649ea2fec5f905ea5a6419a91bd0ed61b94b2d45f982c659522fbc6e10e8217dc6f280c324e6376c37487551bbe03b46c18dd88bef030c9398ddb0606094c0ff90951bbd08ee12d829b2d320004372907900ee08ec0ad918b249d14f66ea81dd21910dae212829f2d320f346ef808b06d63774b1a933e86d70f34827931b1bca0c246ea924f093a0774afb42c38c0a37c46ed82c30a7a358401a85f71bd20f342fc8de12d3209841b545f98ab2547485945f78a7a35842ac857f0b3e377412b92fb20921b842fb8de12a3a1fea2fbc0350b261eea29ecfd51fa203a46a383df010a376400f8de12d3e379c0ad829f2d3237541e581d11bda109c24d933125fa37a4215859f077203260648ddc8587376c6f882c30cd6378414f96990a7a35847ea8fd101d20f7c0428dd9003e5a7c6f3815b1f8637546f481d1093a10941e2836f2d5514f63358de12d32193430282610e86377a161cddb0586032c2158429085a37a46f591ed1bda126429e8d61006a0f34445878b0dd6419c6ec8fc91bc25a6413080728a7b0f7c2fe42c39bb60b0c6b083df0bfa10262a9857a858714f42fb8de9058637641e684088bef0f641dd8eab08bd102629e85f70c0a37c41cd84091bc23f241569450881300d4b4c836b881201ca161c53d0bee00d43028df101ae05bc03786e70f4a0b0c6f483cd06d517de13082570c1d0dae212803520ce1b843a086e501ae01541b58de1235a37942d4cddf03a6599a29ec605019e03b407780e91bb237846b0816f2b221026370874106d748946ef42c387b20eec1df92031bce3aac24a91ed07a6116c2fc85390d5e13a213fc5a91bde165c6f4857f04fe03a46b0836b1bc210bc32e8de3081214f46ee825b05363764b4c816f0b2601dc9d48df30dd21cac05d8755058516a613f8def085e197487a453d81861664324427f9bde378c1b58de10a7a16a46b084091bb25a640b7859300ee1ba43aa827f2102017c0c3881c85870b0c1a881e684ff0adc6f28ddf04fe43da2d4cfd107be021400f969f1bce056c76d8dd5079637a425983c5093a294229ec42f0a7a58d46ee4409885e3f540768d610812) (ReplayFast.packedGroup 6 0x377c86790490dc2077a063c0bb000e37a402c8d610192019c6ee96990002056cb308159095637b42138df104fe0f5c11d87291bc605e405e8dd8800f00040f980bb018e001c24a81532cc205620f9c0671bba04f4064829b00b2358412d9699058504ee17a800102b604ecb26413d8b0e161413f8df0800f01646b083cd0192019c6ee829b00b2358412d9699267e37c413f85851bbe1cbc39c90490f161b841d280070f75031e1cd80c900ce377414d80591ac2096cb4c8dd5018e15fc09e8df104fe10bc2dd83cf053a108c6f6800d0a8212740f98de51fbe14d46db8f2e83e7096c17b95bd0e6a41247f686e125b2000c3dd413d80b2358406480671bba0a6c12d9630818f375406480671bba0a6c02c8d6104b65a6402a80c71be2161c212859d112608d482987bf000a04f4aec40c78192019c6ee80591ac2096cb4c827f0b0a0f3c6ef872f20921b84927807680cf019c6ef82b51be20a5c064969900b2358406383c30462376c0f982671bde378c1ec8de91bce37441b541f38786377c04582b31bca0ad46f882972d3201646b082710c9e37bc1ec8de91bce10941b7803700e6234c37081e103b2074c3c081f31bda375c6ec83a11bd6150424a834484e30a5c15a8df11bbe0acc6f282710786032cb4c80591ac2000416282d30dc21d3403b8fa71bc637643f1924e85a7022cb4c80591ac201543a087730f1a1efcb34862d03c207646ec83571bda375c2a0853304f23b54276801507de37aa162c297056a37c46ef82b31bca09c402c8d61084a10842138de91bd637b41ec8def1bce46ec37086e90eaa3e9c6ec854122da06bc8b48ed51bad09c602c8d612d320f0c0458055000218143038deb1bce00dc03986e10dd21e043aa82d3058a3e9c13d82711bc637643f18dd503ba1efc21284271bd237b49f4854122da11241de8a3685a70f0c32786210c3a37bc1ec911b1bd108c601a826104fa42b403941478dca077a063c1471bde032402c8d6100ce032c06381dfa376379a0a3c0671bbe0ad46f880c9028e37a42cf90d5231e480c1bc8deb0c32181c0ef931b17a2083c6f141df9bbe0aec02c8d611bb60a3413081de828f01646b08de70792051c6ef80c9057608c498d96811bb508c602c8d611bce0f2401b814700ce0ad46f884251bbe022c1598de5052e032411882611bb60dac6f14231ad3201646b0965711a5051e03382b51be21094064969900b235842bf8de7006e0dbc1e481472389077e13e8a0c828f01646b08de31ba2379a033c06101925a6402c8d6100aa41746f5808d028e37a4033841d06e6099c130827f1bb6378c6f89273209e4cdc184829f0afe37946ea81dd20d641a41e683a2828f0184870406780c2019c86e8dec80cf01646b083cd083a023403080c92d3201646b080671bde09fc6f8829f028e1b54469857f006a49cc6ed414780b2358400086f703c2077c6f28dd5046243f4370815b00ed019e064969900b23584066842f1be2160414f90631bc6019c0ef8dd4819337840648def05a610ac8658ddd1bbe081433583d908c609fc6f8814705ae0b44157827b1bca0d7c398873520ae1edc52b82731bd6375c7f28495240637c42c881932472589c27685251bd90d7e8d582f51bc61b1c19642d3819237bc33582d32af63772169cde900b235846f383c91bd203246f3836f04fe37c4212814700b2358402a83a305a641a43a9835f1bca376406b85a886bf37a4064827f1be210940a380591ac21d4c6f18de50a8a07f40bc8de71baa12741b782f703ba0ea47f7926685a71094b0d907a8593016425242c3879a1b3a131d0270525051e0a38ddd0afe03246f782591be2161c6f482632406106492f42a9acf63762131c0c90739096632f8876828f15fc15692d32bfa546a064c0591ac20004064857f04b2051c6ee863124f20d8c6ed8035085637a42c083cf1be201cc21a843b0dc237ac6f687811116378c25096532c41051e06485830b0a37c46f482b12225032602c8d61019201846ee825f108e032403180610b7620c42d940c980b23584064825f04ca37746ed8de321960ab4813830908360d7c6f3842b1bd221040ad85f90a4503260108df10b7601646b082a9019237742d98263019a377c16482af0e5e379439a90490eda1edc37082c2819300846f880591ac20004865841b079637a41e78429085a4c246f58ded06e6051c3c586eb0192409c6ed803505a601d41af815b21f9032602c8d6106e6051c3c586eb011a0f3c15686f701921b5403a80d702b6148e7408dd887970ab43fd42a98552377431882ad24f2376c1b182d323250d8e02c8d610002035c1af95111bb10d76810824c85a701646b083cf006a106c00091c700e637ac37084330f0237b41d3964f2caa5882154c0211be201646b082a904c603346ef82c9055e1cbc6f2873520921db43db86e105a637a4212829c85a701646b082c3a16e01646b0807702b60d749274263855201646b080cb0836098c8c9829d879e1b3a131c0591ac200041af829d06c61e240ad9033229a43f212cc0591ac2097c1328ddd24f2376a064c0592cb2358202cc05d00b237c413180e90192378415882d30c720332064c0e904c615fc12c8de900b237c40648def1faa376402e80012d3210bc0668de7052e0ad415b83c706de37746ef8de504ba022c102872f03a6)))) (q (q (ReplayFast.packedGroup 6 0x456a186c38d0ad50c1e2a885e90af10c0e3468c3485ef4c8c94842d5809e01240c542d387664c32164c029003e04b2162c2c5022604544e042c593e604445a342c3858627ac0888b408587044c08a89b8853b22fc14e84db09c232fa15cc429082e1012154c98913150a8621980cc802b00547128e0d04fa387a14ec8bf1a0e22fc26a8cc8847f08fc4c78973097a260213fc2e11a4509c61388e3b02da35f2138c16702c235c211fc23f293625b211fc4d3269908f633f8687064108ee6bb8612846b0e7c2c642318b7a15248bf4225a63a39ba0f9c46d297d077e17d849b2021065607b912082c719f4340861727760d0a0a3c3e32a9d04ee2ea8a708193064c147861b2565031e1838368817f0fe430b40bd8d0a19f418f406b9052542202cc0fb11c1005600a8f3b050a3c0a00ac28905023bf2006c2b10cca0b52003c371247d00163208649086a185a001c3f3237100061508007000603b400040038192378402c8d6104b600146ee400180060164003800d1bd637640638de9002a37540618d61017a377400086e10e1e412409d8455017e01ac6f8413b9fca480c24a857f2cea1fe2006c0151baa0164210841f0019000609d8000817b04ec00380c32c7600546ea80591ac2058c0648de10276001c06780c32b221b8437487410eaa377c6c180bd1bc900160648de1000601646b0800522f504ee00182f50276377400a8dd5000e01646b080ed01de37643fa8de08277001c02c8d610276376c07680ef1bb2378413085fc8277001c06180c71bd24bb46f780050412005402c8d61049a03246f085ab1be2193c076924f030e0f5c48584571205031e00a8dd5000e0164212842301da00366f8800d1bd900161048007018601646b0824d019237841338def25da1664b448de88007031c0028ddd000658e400380591ac240a46ed82612835000e0028ddd018e000c0ad8de306060caa001c13b000502f61019094800700146ee961f002a375400380cf00b2358402a9051000600d482a8ddb05ea051a002c01500b2358492780151baa001cb0f80bd000904ee00380151baa02f60e880ed1bb100160648de1017a00546ea8007019e031402c8d6100aa1efc835905119fa1b8483c8005092a01dc11e83c3073e15fc1df8de8817b001c02c80bd1ac1031e003941b018e01646b0819504c2096c09d8ddb041237720cac007019e01646b08055002a37546f281dd2c3e1efc37080c7000300046f341478412001c09ec0c30495000602c8d61006e000209dc007018601646b0825b04963772000c007019e01646b0800100de03b415440c79bca001ca0d80c70112375c00582f5002a37540ee800700b2358400080ed1bb2058c09f90910e2e06bc3b78318818f0bd400a8dd503ba001c06780591ac201543df906b0e4a1c4c00a8dd503ba001c06780591ac2015400080ed01de37646f090ab236e375cb368ada817b096ca0d4015800e03bc02c8d610b2601646b08de10276377411d8729018e00546f484ab1bda01646b08007019e03b46ec816f03aa02f200acde10276377414d80591ac2096c0638495028e1b843c09049059204f411e80150749051e02c8d611bc204ec6ee825b000e033c1e685a68277000409d964121f904ee06380070186053409d8de9094e12bc973413b818e05340ad8de1000e033c06180591ac204ec37095912c7504ee063814d02b6378424a8007019e030c02c8d610f02378c40893371bb60984ac884ad0bed031e00081592cba031c6f4813d0192378414d80591ac2096c0638de9000205640a99661000e033c6c486ce819303bc00340c7800205640a9966102b60bd400380cf018a01646b080ed01de37640c78de106120c1418683011bba3794a41825b0536074c2bf823e80cf131c2698c06800f031c06480671bba0a6c02c8d612d32015409d827f1bbe022c003814720d5001e09d80071bd2018c21580cd056e08c209dc0591ac203240338ddd04b65a6411a8ddf1bce00dc0ca87910dca41e4037813b219d06560f980071bd210ac0ca857f07760db4ada81df1bd637c411a8ddf0c0e031c1f5840b226208946f681d50a8a3762112c4ab0a823b120cac1df1bd637c40038de9085607cc11a8ddf0c0e019c6ee8205018e032414d80591ac2096c000872f0e621ce482b878f0ee209e431583350c9a117c20583ed09da065411242358192019c6ee829b2d32077c6f5808d00b23584063825b0b261432118cde5085607740f081d31baa37b46ec84ab2ba107ce6f880071bd203240338ddd00b2358412d969907860f6411d8def0ea25a0a0efc067000e37a4031905d01920aec6f882b9000e37a421580591ac203240338ddd04b63fec6ef8def07b2480c2bf872f1bce412401b86e107a61eea063c0071bd203240338ddd00b2358412d9699018e493c6ef81df03e637c42108de71bd600dc901806f07b21b846f790490b061cba0f9c0071bd2018c0ef8df1084237ac82e80c900ce3774b4c80591ac2096c0638ddf0afe18a43978fe520921b842c741df83be37b406480671bba0a6cb4c80591ac2096c063853d1bca001c6f480631fbd077e06480671bba0a6cb4c80591ac2096c063853d1bca001c6f48063084e107c6f88deb056e4172063c0071bd201646b080c900ce377412d8001018e43f40a982f5095637b42138df104fe) (q (ReplayFast.packedGroup 6 0x8ccac192bd131e0a4434185552a823d6c6dd840321ce0604587836b1cf239c47368e731cf639dc73a85810d7654e21b5c9791a320dac7478e851d0e3a247468e8b0b02036c02d86bb252934660e981d51d5125e675c8ebf093214ec60d436b86d63a9c75a853b0d7631021b5c08b00b634f468c89791d7a3a5c75780db06d525e635d89791d4a121c71e4d3d80b6022c6c4860701b63aec1b58eac9a33346469e84c71ab936ee090848e872b121c02083949b37126474e4d899d0a3a643038e9488ff1a2423ec47f08f9360e8768479275911f623e802c997f0824b45496f8d0625ba2d1c049208e030c9398209197e16642d19582997f32fc1208d82997f55fc0249047018649cc1048cbf0465360e0249047018649cc10485a52b0505960e88165027d351e10495051a8d35c62e58a4a9adb13042698a709ad73d2c24e8e909ac3308c2608c129abf28f42608a3e9ab7311ca6e8c5a9ab305cc6abc0f902a5354e02482329a8f0824024805d165a547c1194d41a70a032c3974d3b8bea45d269cc9c91369349e30b84350c25348e026823299ff0aecaa9493f927e2c4a67ec5610c2533ee0b3969b028133be67781d703a207747614cef99de073c0ec8e7099df39a47334cd38bea4e3a664cd331a7132fe2f490a8996b06941eec47f021509061ee96710b3e00ac12080c30499327e7ee94ec96cb126c3d1483f81b2099c41f91ba969f2d9428d8b4e990b33fc6974c838a26144463f4c819056477a4d3c9a71fb904f609e808098ef017402395ce926b11dc25a48f99f0637e47934117858a23e408b893498eb52c41b24c69893a3c825edc49d11151cbe07784628e5b1cbc3964bd990f643344454bd78be6263a5e9c49909363a9a5bcc6810d0a16c25b4c0a915e52d1e1fc91b8968b11d40964b41aa16122a594c56104252b6ea8e9384936f05340c489b7004e11ec07e90ed2a0d29e6217846294a303948754a378b9628f2506c32d031127fe08691f2931f263c2ba49eb8052007c09a49c18d0a1a0c4dcc14f021526163558984936f05340c4946d008e04d24d4c9a90baa177c5f349a9a88629124d3d5031b6d263e8f0898b845615f24c4c3d90ae925ae4b58728930b12dc11e82b30ed524567aa891492d71c4c3d149158d56412c48a492d81a24a12161c2c312d6045c4964073878601ca4b7c10b1e5925b67d7926492bf1a1432f495b981e189c608493f869e274a499c14b1b6d0a9e15382a31e29242e199865e920f1a0425b48ffac1a312a47bc10302b123864708b07069626da470c34f068e273234fce590d3e2eaa46dcb731a4d0486090812900591ede0e787b691a703b488248bf853648ba286c0370a1922e62f69544916f1a5ca0b483d81c620f23fec0270ff921ee20e90b08e4703bc39140e781ce506243bc27b2c1d0036077800c90d705cc65a485581a25632425c0312b6d211e0bb9578908b10a47eb416182c222e2420c499116d20ee0d8887a8d371abc34d4839837a0ea2418c0872b0d20a602e8cd2903b108c741481185ca53ea406c37528551ff600d94fe8d371a3434d47f585c651223f1cc71190a145464047dda5d249ac6bc47bb81be373a3dcc04f20291ede06990d68f47075cacf431b805243f4189831b23291e2614095a08f0b017c7da477182ca423a3b6c3c72c091dae33f92da8ed304ac0918f2c8ea70acc1284751857619623a7d3e128b51d3631186da8e93186c9b04747848e084a3a1c62319da4e2a39bc1ef038d1cd692a86b08e671524a5247318bde3f62129c25306791cbe3978d570c4e356a397c61f0c46354a396cd591abe18746ae4723885e5a72144c2e11b35035612a828901aa5712390d0b521f91c561ed842b01d201741569575048250643539263238608f425a46fb843a087c5b446f78aa647eca9646e98c3e4e3496146dba5361942118c623046117c62f889848dab472c8a846cf84a20acc19e46c38b92529a32fc32106460acc1ae464b9e2a0ce478e42538566094a304c3e70fba1822321c47723d518be1cd84b68c5b151c33792990c2518a602d836a8c4302f42d8460fa1fe185a2fec7ef0d8511965bc834717b5096636184652565030615b83670392068c83f843b0a6e17f4307805f00c603041a9861b0d8e36dc79785bb04b20a44a068fb110aa0d3443545fd856e07241b381a320fe17f4307c6c9229d17f615b81c906ce068c83f90e3087614dc0e682e10bfa15649678617087e183a30cc1d103d1183e355950f25ba1004a9893ca8bfb0adc0e48367034641fc21d86c92b4d17e60b591268bef1664ab145a9a0364aec0a7925a8b4f43a44d440078842001a2cec08f05023bea2cdd19507711656594838d1655164e47b85930226045c499459392de04445a2458f89ca1e843d187810e520e8405d80b903d114f6211853b09320e84af184e48a4b1e0c37183a1017201c2132c2650ad201d442283948a470f648984521883e14ec290450d87a621a483b9066895f03d438244ad883e4912252c1c90096071a1f6c04f009a072a139c205213a09ca1e7c52b085612ca1e5d5eb21124f9a1e4c64b06790ea607d81a8874b012c056439f96e635021cec561017d0de62e68fb086d7581421286da86c700f406981b3247a0662041c04901050d7e3e18757259215b21abc5db251e2f6413543198c6e) (ReplayFast.packedGroup 6 0x11fe011847e88fb008c23e496f804625ba14ec023053936ee0118dba9b07008c6c147b980461ee2090c02302412f5e0118bd6922b008c48a4c75804631d23b4c0230ed1234e01188d28e9f008c3a7460f8046183a150c0230541377e0118f2c9bbb008ca6345a9804616a218cc0230631376e011905c8043008c0104dd9804644326ebc0232bdd375601194fc9ba3008c8f04dcf80464f52596c0231659372e011952e9153008c4544ca78046329a21fc023087d36260118f54979f008c5e74d7180464efa6aec02328b5351e01190589a33008c8e64cd58046470a65fc0231fbd328e011915e819b008c0664c9380463ed2016c023005931de0118faa98e3008c66a4c619136184a5eac9d106a22ada5e4c9d116eb0d3c5884b6f9fca16e2473c02316d6239caa74b5d85764ad25abc67506192d3e054954f03960f8ca274ab181520a4a54bc6df2182194a542cbed0b9a2fba519cbad06922ada503c4f118e1280e01191eb07f218542288fde937750e430b49af8d0e539a4c7c43b214925861fc80bf0c2a15648a74907a3d61a0c05f48bd804611f4894802c913f1a2444dc02321fd225e01193d52c012246096813101fe122a442c24729bd22061b7839090fb1a1c4834833847217245ae48258b8a2092413c4ed08012096347861d0e690dae1b58ea8904302a414a4749816a01c238ad03d0f45018e0318f0680d7186c36d40638b0e3c32030c54928d1017e30e865080bb451434191ea8047227c035805d0046018c02f92471b6e143c41280612ac101760358715110a0174419471580c6017c9238db70a1e1c54030c061275e2242030c06300c23cbc9ed85bb0e91017602f805d0d8e226c26084cf110220840f78127030d1c56363889a80d7225c38a888500d6114c43e4715912e125443e8453004516b61a183410d0a0b842d5d0e30c2516964d789bb1545168e34286810d0e16d463095f289fb17d490543b78bea15f21d3c557041215da00ac0e9002a083e0238080802b083c00a8fc101d24b5c1d381770b560edc2d185ad126a169491c84fc8b4705dc38a80e9076e04fc02e84a30a82549c934960b051e07ec06683bd049248ec04044fd8d92209a1d3c01525ae04fc33683a6802b55f400a446592c22d3c5ab40e5940e132c5014015a5ae04fc0728015077203140408047074f073414a93fc827b4b5c09f8294802b03942d685a5041e0054123814d18ee0622073ce2d036e3b8a072c015049201740728fc1076e033200ac0e7074e4b5c120813f265e083c1dc8fd9051200541468465027a011c72a8f6f23e6121c55d4465803a4f321d3c0cb018a58fa1abc34715610a2614485d3200e324c2ef8a8485130a2465195ab152d0a267ce90070ba2296a107d2d7027e060c0c081cd05264ff20d5c27d1c1504fe02493cd07be04fa007d5f7001e5aaa0b2c4fd0866543a09fc13f0b4606041ab8139041232fc98d95051a31050e0df81fa827f0f7c45e813f084a0d5c24e8d5d0412263c6bb931b00920934061904704664af40ad82f50786085411b806500ba351c01295830aaa478407881430e3211943c58449111645741d393f50b023e4a09fc8bd131e4c6c0248209049a0a5ca828e0906ae04e40b2822d04f60f7c68c813f21ce0f6c38b8ee91eae3e3c3aa80db0c9e0b1a0b2c8bd1aba263c98d80490412093406190470466056c17a8357027201940d5904d027e16ec12085f50be608246bb931b04664af4396869b049a030ca828215046e05940c48b7503de3b3423282890679059611b820f0d62201c39e8bd516de0cf4519413f931e4c6c0248209049a030c823823302b60bd4a8283570272017468c90e707b6560c8f080f102ca04fc0ee8ee4835722f46ae8209131e35dc98d8049049a030c8238233257a056c06595051c120d5c09c8215046e019402e8711206e0f6c82f8d47004a3464873820f2b061a0c2aa91e101e2042c232844908a64fd429a81ab035e449c7268e451cb6036c3b848bd87be3574104898f1aee4c6c024824d0186411c11992bd0aca056c06582f52a0a38241ab8139078601746a380251a32439c10795830d06478424788bd01e2042c6b88e4f1eb23d7c243849d17920d1c59f4d719ae239747c88ef1090e036c6c48c149ae312740a187110e321ddc3c5888b1ae23bb406d8c251b13019c8694d7186de21041ca8e611cc614049db4d5d8412263c98d804906ae04e402e83db1a7b1aac25b8db70d0e0a725eac26b15252dd60c4932d03f528de1aa8bbe853b2f44a69423f853a08fa40ec08910390dae24d849d1f0d0d5e10485a307be0d5cb4582090092017498d814904664784ac1435787be168c104898f263654141ab81811a310d5e1ef85a3131e4c6c01282091aee38241b58049042a08dc032823322ea560c341848f146e2f545ba8e9306ae38e25eaceb106ae38fa5bac64f189e35c462d435786ae121c6074357952a0d5c62d861d18ad2a5654a8a4a86af1a3c1ab8487182528de7598ec11c82121c6078a3718291196396869b14662dbc232862716e92dbe1ab8a958c46187454a4a3396de0d5c5194b6f97aa0d1c5b74d19aa82560a4c7c3df197d0dae1ef820907b60dac4bccdb72b050dae1ef82092d16168c1ef83db088a114c22482091c124c6c12695051aee14d414b80250c9a0f0c024805d045a))) (q (ReplayFast.packedGroup 6 0x33bc5318e9b1e3a3d240a0825d0e2e089cadf87d30bc1298e09695bb0b9628bc5314e7182ea2abc73886c9144939c61d985bb1a8e033431d8e6fa7de157471e4a818b7e25ea53ed1fb15021a0ca408dd082eb1b240ba4a67888a14cc533417582ea538453e4dbba7d20f820bac6c902e932d660784db129d29ee67584d31a6d266e1748cb482eb05d42e585a59c4a266c1a6899c82eb16940ba4a6394c6134c7394a679fba47ea512ca670d5e29ec5124a7d8b4a39bc2e58174944b29f45124c71877a21da584c349176d169636485a495672e9c2698b9a8b4b16941de93f918e12a8e5598b0906922a8a43bd60910ee2a6a638d60910ee39bc2ea8aa297ab51dc6384a01871a30122d2d3f90b490b4e35382d28b4b2f542d285d514012f561a685a506a24faa4d8cdbb051d05d60ba89b096ff0ef45ea4aff95fe0d1c5bf4dff824247ca557cdff155d39b650a834f133d38961a88a0095670d1c1a68ab29c17377c2d84e09809a013c0e64b0b91520732557cb0b0bb22aba6b6c0e3052134060168dd117a1171668085c496172abc2ef8a4a956b047c1ee4aa585c223324ded19f27d238224d8caa506920d4458583bd137905d61a68347069e2ad41de89b0825b04b46b681751a0135b609685c51cda04b455785d91495282e1a68a0a8b8b17145254d4f81960f022e2c5c5148d34a6014801f1215348673a824c9a03176c2e58c4e99a3030c0658460998f331c2ed8b399ada39c20bad46102e92abe51c85db17d929e69138a78825b1b240964a81803634842dd951f0aea1a0c33e8e24921716ec482cdd10ae904b66ff81750b7604b4485890523f6547c341867d1c161242482c905025a512c5408aaf14bd2a0609681751bfe1124355814d19862a040ba8cc3155e04b41de8e6f2c122ce2661c5bb22e92a065eb80290ffa11ec9aa4a639a6e172c540490b9a4205d2096caaf1bfe05d43578cc314c647ec341867d121604b4248490b8b7654644854a639986241655782a98552172c6688a6309c22412668c4d32981330e0ba8d29155e37fc52f84451985297e6688a5f098e298a668c4d3098234042e58a70998705d46ff84491a4216ec0a6857522ea1a0c2aa8fdd0806330c5eb8cd101f64292661c6ab0daa353c6614e75855a0a3a668ccc31eb6351c1484cc3829a47a48b6818694c733442e58a6294bf330c2e58a5e9ce733ac2e58a6e9cdb4a840ba4e5d823e524a66cd521162d332e66c84c71995019e0338c1b0982302a096c0f9025a013c6904dff8d5e54b26ddd3fb052134a62dd951f0aea1a0c2ab8dba9a4316ec2be4083810615f2685c5111a6d269e2aa89a688a3114422080cc99b703140fd4aafa7f205d60ba8cdb155d29ce51284c714e5336e0ba85bf0baa291a53aca7d098e29d253dc4d314f6336a533c5bf0baa29f42698a66955f310c2e58a448b4f169c1a58351155d3216939828e94f7172c5324a25944a29ea11ec23d06b929ce53985cb1a152de66428d2094eb1abc2df8a74944b172c69449a98312063402393cc934b1a0c28248b9934a0d3c512462188e21a220bac98d135222e46ff81750c4218e422b8e692896393a310ccc10d5216ec124855b0b6105d64c68661135226346ff88b90d5216ec66082490b622de43108683064e05d42474dff931a19844c689a911721abc87d83331bfe09246604dff8d5216ec2d88b790d060c8c0a980f9091d333e6ff84928c431aa43104cc1888a397245cc98d135222e473686c9027704ec73885d51982333a738ca5f098e298a737d609142904eea0284c109a604ea736c5bb076605346db953b048e360c71cc07907c122e64d4898d088a26a445c82491cba263245cc8b91c7214d42dd898d13520ecc2d9863b1cb939ae02582949cd30d8406648b9917238e4357823e9ccf424c5904e5b863e0c8c1b0916a917326344d483b31cb64e9c45c4e63880e39860538af29cb7396c4c689a90492397622b80cc9cb726a41d985bb274e54ea727c9c9142a175458e4e4d891611cc09084928ab715742ad4e458d0639063b4848c8ab71a0c2ad8dba9c7f11cc2454e3d851e348c1484e3b8d06128c2d74e398d922632712c7b9092138367068d0909c2260a706c4c7295137c6215859a9ab717346ad498d9be217343578d5a92ff25fc68284cf131925fe27084c712fd382e09187b89a7b053c69e4e098a4e503a6ffc12b194d37ce123953a87bb06841ee4df1988e176c5224def869e2c72408c8112a192d3e23c8ddc956f0d4c3164a85871a4fb227dcbc917ce2a1455b8bf117021a4c9e9908b1bde20043d58bed17c62d3c1a98c8d09f62faa646d08b18f7201c36f93b889f726ec1a0833d07c6064434384f709f640342878be12a2e2baa55bcbe717e22e049e98ab71bde57542e68c8d0982536463d4def83461a4c5f68b4f06a60d025a7d08b0ffe3ebc7d8935f241a186c5f4819317d52ade5428693211620043d58bed17c62f7c588846b05ba0d346b187f7156e0e342b38bdd169e19ca573c15d15cd37b60c98b209bd7149c49a4c738fc6144c28d8c729bd302a40e44a978c3e2a5a5a7c10d169d379e31e863f01992dbe5b791b89bcb0a447f38d2295a70d345694d8d818607ea6bdcd7b1b1a059c7354d8d9af636325b8c0a916e1378e14782931bc3038416b402380464bc269ec0231a79) (q (ReplayFast.packedGroup 6 0x1b2440088070ffe1f6436f8ee9058a3bb49dc8ec5964630c47628c4e9ddb30d462e947d18a53ba6a6c919f1cea5244749448396121a4c09d8ee917f62c4c5f986b127da152c16e880109061fda774c349161204ec34986c919f2312c6238ec398f61ac267ccfbb12723b92584d0fb02510d2667c93fd19f204a449783bd201e0d242698b0899f333e4094935d09a63b0687d935299f324bc094900f0d5e3334349813b1dd21ac47608a730ffe0b142698b1b1d8630e2162c8010fb2403c1628cf9181d3ba634996110d62152c40087c31dca134c1868bf89dcb2c549b58a3c9d8b153c23594149d87153ca0a846b18513b063fe8bd70d953afe1a38bae9d7b4f1458c4e4597ae54b267cd403182d014603c8050967f33e459f84c71685171609385c49043049c738812082532084094935309823a3a16fcebd069e3914591412985be20844978493091604a434193fd0af608a46e74ebb88da2f8a6afcc13152e305a16fc2df104204ec0ba86930d6220042a586931d76357a16fc92f10420b7a75ac54b28ca1b6216fc13b09261a4c09481751d6a0b7c904848b1ce231da75ec99f13c61b0c4ef4ebb85ba0d3c3fb935308d2275a75cc2f1252139c61738e4f87520d0a722ca150d862c7a410ce45125e1a4c09d86b110021d5c4108e7103de1abc727810d024a047c2608dd1162e4f0c10a857a9ce3512c34986b1100e1f4435794ef289607bc7278125023e3ae463e4821925e04eca2588210d261ac440087c31ce213049619291071a2fd47488cb4904304ec497944b181a1a4c35888010f864a444108b149c8b39140334b0996122b0275ccdd117ae15d46098a3d0bd21b0c6074e45a89624be4978951125e136c60890fb099e3084497ce45125e24da722c4db099e24bc5c390fb170924be75c84db1c8a24bc63e4e459c8a3ae64978eae9d530d3458b4e45899e24bc87d8cb5962e0d3455e4963960a258a47ac94509a6252a478c8f5098e23c2497ccb51c8a3aa2494c92909a624ba722ccb5127a32d449282dd0d2604ec3578e45128a3a04a7584d3129653644a4895708d6422c6bf8801129e1fdc2a58a731299391665a86930276391436489530d62201c36f93b912ad39164a584c721f6251a16fc2dd05bd32d627084db0d2604ec3578ebb1c8a2c5474094eb18161ac440387d126d6303453986c9196a1b0c6094e459d76138427184cf0d2604ec75c86b1100e1f4475e86c91c8a43ec5f04e45a1f64a8472286c3183d3af687d8c1a9d731a4c09d8eb89d77136c51e84cf21f628fa75cceb905ba43ec58b4eb99d6a43ec60e4eb58d6220042a594650fed2ab65568af89d674dbc57c4eb1889254b2722d0fb1c893abe488834d124937769bb8ddc9d5b0afc55e4a738bd229ca754c8ed069e2492753c12b02463742752c25b1db13a7612d8f489d330d3c9f84e97a85a527410f8a9a9abf2c5c2608b14904308846af47518ea220824b8d2b3051d0b165f983e71811045e08b82c512e13a561a78b229d272eec58f42df85be2c0a748c21515613a3e58b8b5d869e275a412cb5d104921e6068887898e331c49fe4a6387be298a4d3c551134d13ee35784fa9c771a9c71d469f8d221a7a3a1c6950e851e2606887889d1b17cc2be42d38bd20b4a442c55d11093a2e07691808ffb00a43fe4311862223da0efc69703bd035614d80d484cb01548284035806a0992676c5d119d921e601e88789d13076c90247438ba21d0a2cec2bb0b3914860ea8520895f05b425742a381b659a2103c2a3040d1c160b687049d0f172c832480d8d462032742c5f32a312ab61a68aac9d072a5c9cb4e819d02136c26b89409d0325142718bde9cf3138c73c49d595760d444ea4e61803e398273dd08b152e201a73cc4cb128d2c1626b84e312e12abe1da85b8953b30844c6c4c1182117160f78e4e86af52f450a413b827617144c692a1155d0d261ab8a9d06922c121abc34d06ad39dea1f8b1e931b04ec4c64e75a79e2c8a739cbb9068e2c72738cc1d09823032551c3bd154539be30f88b69c9f283490f81c69c8b254c2678c229bdf0684a9542d985160b62246c1552aca11d42464a6b99be17545354d4988ee149ca044cf989a64dd253ec61f1a9129d658f834f13bd29ce1d995370aa2504c1694457831e03e40c641679d36059c6dc424b8b9a4e020bacdef13b904ee557813b08ae05d453e86c921f629d4539424584960da45af4175955e05d409d812d0b76115c72292a10cda19845bc85e1048a38f25bcd4e50b61115e0ba8aaf0cda115c22489b0827704ec2248aae94cf33e45bc4a5f809e07122f0c24b05530824147413b82ea04ec55785e117ae00a43fe845327f20aa452f814b14cd18ee5af8e3c82772abc2298a250cda2abc22b844502ea04ec31d80cc8277114c2dd813b076639ba5ddc3471775332e66584d32989298e1ed813f0b6517862f08457155d17860ba8aaf0bc2298c36482a9144a297c5eb91fb075e24ca531c12d0bc2032c2dd8aaf06d24a8431c83b12be60cf472747d38052006c59645e18d9217840334717905614222f0caaf1ce21b242f092a10551178655781751ce22f5c0a5812d0d5e178417481fb068603ec50645e18b7604b455781751ce22f5c00d92a10d5e0cb40a5815b2a6e093c0788565092a19341e183651a8e07ec506818d26a2) (ReplayFast.packedGroup 6 0xe344c64c93871a15c24fec9fd069e2db24d0c8e906a22682479c3fd10552016a2593fc82934ca435781490d963a34402465f829e197a402c6af02922012193c0a3253d05267af86af19260524193857b0aae0ccc7c84327992605247ce86af0d923d7c2bd8c6b06660c9c05e414991e6324c7ce86c91ebe3e646358148992721dc7ce8f5f27fe0c9e1b08c92829315ec33e868500a237440a4832680a3028c092805098d731ac6904f9983de3e7c2bd8dd1024a3e627cfc2e1033e047c0a48fb702153e7635786c926553e660e381cd033e028c6e84f598ca2103c753c61b2ab523c6430834f11e1213e84587ff26924d0c4278a7491e74e5c7af84091eb23a9c845432791e60c9a7c8cd21017a23ce84b828e85870b0c4794ea78ffe3ebc9a4939726862a9453a4c9181960d9a63fc6831d4e12424afc68312bd1d1e3a384c709ba31fa3a3cf9119210b8e17187469f2705340c44f91899634227c7c24319353e36355921923ed3e0e78982551e6d2a8611c8cea925b0d441a78aa08a5714ac06647f18fe224b27afc409025129f62698a7c98d7090c6f142d7855e0b5a582d32d0399258e4b18b0509b631aa7acc5bb23b604ea782d5351e092b2e5658a4c9eaf1974424447f9ba211fa7aac689042631da6ccccd1270934d690192ef0c29344e7d693a509692dbe2ac8b6e95972b2c62d4ce9aaee590c30a4cab9806315c1f38c3285b3013416c4c998c3a0f9c8434bc194862b862698a3c95970afc565496f8d0a25ba4fbc5e9193123c647884e1099e27da48dc91b09c2131c48b491b9236133c5704b3984a2366253fcb3914fe29dc25e8a6c93cb37448fd434b93ca0d2c5e0437f86fe00b256ecd1319d212f469a409195ba32ac04889f49e770e34a3c4f2f8c2618542af84009e5b57a4025829288fb0c64309437f88fa0dfa77cc02d1ddf0ffc3074eed984e130460b4ee9a0ea3102772c6331bd715649bd46219136188267ac9551bd62792673cb8306aa2eba672d3dd083122f629388bc939f273c6738ce499e3030c0628648992b309c5c383551765321e64395d71929273e67a89cf19e10dfe1ff837e9d8b0dd430b4e83a602305a702c3ab096137ae0f28c3e9a4b4264692474d8d2a1d326bac3f70c2d2dce219861494fb136c4c848db8c3a29f2288d4b30a0d0e7e5b9839f11b6144468f44b7a32a12da6b7c4a70645358e1fb914697ab11ac36c4849909235d45ea4b4f8ab24ddc5a7802c9abf480c97791ec99f313ec52d499789c6137c53f4825932e2092652cca50b0616147bc4ca59e4216047944c9b800a184a64ccfe50b2e47b264bcc611f8e00142af8fe89907034406b8e0498f73bdc70882851e2931ce1e983cd1ed104be014801f025d1f8e63987e3190632424cbcc9b132d2f564248d6e96af1a0c33f8bd4950b3e8c7a386071f3d29ce0748084932f3264652497b81da1182322c2b10c8924be7bc8f290b0a3e0a47ac5150e85216ea828322904b325c65045c58d5605346f544ef9a22133c4cb42df89c6132c4bd42c591ea138426d8c0a825304a45c88129155a04a475982df0b8a04a4162844710b50b1609482c5104a17142778a7310b72e0426b8b8489df04a454282df104a04ec42d86b110021f64277892f28512a1636482de925f2e0c1f38b88904b17140948b8509822e1a162c13b025217144128b8d1d662ab4162868d172d20965c68b83172e1a3467c45c5925e04a416f8eb30d5e403c2e242df825224bc57c936f1716134c5c2900f098e2e1a094c2df025252522b5c7c30f3a15ac3a8c67509110b7e16f812926910d260d192f885bf04a4349892f02760b7c62a834903de20945b58b21021a1ac416e8801100e1d5c36f82f3042a1d42412c129104a24bc62c900f18220b7c62a869302762a1435888070dbe135c5f58a7328ba3132542c129125e20948078c1117fe31141c681290d2604ec59086b110021f0c4c6cb571ac50d26094892f069220960948c21098e30ec49786af0b8a2632011cf9927be08ac01142df8d9204a449782df0693403c9e08c1085bf04a461086c90252131c61d42c58d6220043e18efc825304a41a48a84825304a41a4813b1abe43ec16286930d62201c3e882df1dda4d4a16fd2a105bd0b1609482c51abe0d2409d8e8321f61a4c3588ee5104a536477c48258d261ac43ff8ec5104a31ec62992a11ddd3b1676292a11dd13b966098c7b182d3a0e35783490d95357e1a4813b1abe1a4c358880702ea3a0c9c04d5f858a04a41a4892f0276403c77286930d62201c6af84d7088e13ea6afcd5f18193be673a8c7b17853b964978129058a04ec34986b110021f0c7728ef91dfb3a449484ef989a630da772d00f1dca3032761c6c918e12c264ec8b1886931b24584892f02520b141a4935d09a64d4a1a4d00f0d921abc2248ccc858b0b141a48a858d2604eca108ec328e1120e2a7862729490d263648348858b0b145848129069204ec9a9893f090605d45428eed89ae2f22542ca730d921a4c35888070fa20b7a241d3530d2604ec54242c586922c240948693125e04ec3578483058a54b4358813b1dda31ec778cc171ddf135c5f84eed98263ba626b8bec89df467c29384771dd24fa49d942c58d261b2453986b110021ffc16287d91f5e2c4c6028c0117fa3ba495b947305ba2fdc2778d7e858b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278e4f181e51879329e14982d097a7124ca9381290d5e122c239846f024e04ac1998811048e329a533cbd314ce3442822d0450be645d2825d18f10914116362952c824308a448381210045410e29f933ca07f3ee43d78799293140f61c685d10dd140ee2e185490b1512a625484a31fcd40ce40087ff0f563ebc4d250298b2e49827c7cf8f0475390e0988e42920706341128902a04f1b2422e50218956487a80ac33b2465349638787810942108ca6d805297a7299c692491197a62442803ccf103f93ffe60982bf15752f4e15f895286d72f4c1b54a2f945e293a7feca3f1d5b3ab46114ffb8196431a7fcd2ff03993fa697084009fc70abc19e4fdf91564e8a7ebc6b70af93f5602a805b1b793f4621384251ee919262178648902319fc4084fbb9e42108c7924fb5825a3ec2412c5310c8220943f18f809f57425c1484fa7a7be3e9664b848a92bf19f44af4ee5805202a4af68b709d8331fc2ba4ea7aa0a0cf232fc6830aaa197a4c5d537131600b232fc6ab1b12197c0164915829e2b3c48a824c9a9b08ac9954c978d064d8c63b4acf8d563a9a554d48d0b5126e617289b89443171c5674a1d8aa6326a37ec6230df9283e3118d4c921f547464b42898b762a0c50e8288828f051c843422384462aa45074223843e088c5104321aa1a40940a9832091fb137c2688944863b339422d423d8d4a08f418e48fb91fa23ec110890e8fdf16f43f792649d67173c8d74eab8b7a484c311938c9d4f0b94aa342c985924bca74bd2e1080d204634186871021398e1c58b369c770fdcaa74ccf9c7e333a5b1cfe508312d265b193471691373e65d838d19ed23f611188fc9aeb379c2d84d5b829a43b46c182470ed534863469398998b159474b4b45a6fa2c825a1cc610c2e10d46ec47698d5247cc1d9812b0ed216d41238dce960319bc90749b988f626e2568c0e921d528760a68a09876643b49d5847720fe38ea4c2d25122a1258e48a83ab1309246e343829c9227122c5a2849288830b2c33190090d0a184a162c24b08820b142e9c66d256911061258129058a1abc43b86611d56113422084492a4e184c30a83bb0d06174c434c48b10c9174e4949457274d0b16094824b058a174c0548ab10a8a2dac0e48e0901f6226c301cadb2569174e12585d32896246a2e9c2d1058a1abc2b288690662111c27d86031226174c4b184d7284e3d4248fca1d069a2822434c2c5088e174c2b286af0c06092c168832d045e3d4478581ef1dc6113c223815b035e276429f80811efe370443490772d2d246e2b282c5088e13ec27184cb21f63314568437991c60d5a162c6af0aca356c125837912362ac410a82c521f6124c430944d12fd246e48f837921f6246a48fc91f06f304a41bc86b110021f0c1258b0101520a4c14882150ada151c56d4b018496512c4c743798d1a1a4c1bc4ab3993a134c53ed3c91635263e69f84d318f924a64948683131d25d653e897493df15644f749f3909e1ee24f7cde70c25276609280a492530fe4a73491f8d5e247c1a6892909b613845a1498f87f2451499e81a3131d213e01593688e9f08541a9862d0ad90de65d38ab3098e43ec5d1424b86f2092c094952706f216fc53a4379909e04a44ec934306f23aca070c28f0526241c0538b2d256203821bcd3970d261ac440386df27fa4e0448389e706f2194c1a982bb0e9e0cf24f3c61b0c46064c53a49d9a7fa1b244f3884f13de4d0c9ad812913e20d4c9cb880f0a2627624f8c9072aa20cf4331874e93df2c0435887ff1f5e4d0c9cb8b1b02522c646908af893cf04a442783d526850176287805c938f186c0c949a5ab923a9c95c43d587f2185c4dd868307a9213e2b2884e9347064c31f900892db484c4b687c0909f24fc427834f268a213c1a78b27109e1fd410a8129069e422c8428b1f10024d0c3e181930ae218fc1c6900929964d4a427c9e70d1a1fd410a884f0276422c7de88010a961d5c59089c727862634086849313e1213e3fa8215210a213c2e685d51346549c4ef484f8fea0854842868d21163ef440088070ffe19dc3e187570dbe3ebc2b8838d136a0bcc0868493069a151c4d589ef2696184ca93862d0c3627cc1a9939b067a0aec1058e3c8feb05240ba893f26864ff43fa8e8f09824d4c796884f098e4d72427d39709824d4c36493812692152c30f84f324122c22279c51b09e51fd69a193fd1aea26949ae84d326a63cb49cb934305c204b49ae84d326a64b3c2a3846f0d1a213c7de92810fea3a646ff8dd6934b4d0c9fe8d75025a26949a493970d1a4fb41c68ec09baf24942708b1a89130e3424449a585c20a4caf48343067a0a3c070801b0352349c29483fd134937562ac8dd49aeb35d449f47338c461cca6bac12927fa4d0c1478f2d05764d4c1c688b514ea064ca9393970c364e0434695569237246c1a6886096df186c5b747338b861cca501d089213d0b8e2ae82e292c317b4772469f892a1a7a483c55f1ae9225e00f8e628c53012c44b43c7878e18a21eaca0312c2241a01ac3d500690d8e0e7836281c303846eb4fa388de1fca796d5e91e5a006c00f91fd1f3e1a149f34f9f8c2e349c200498d8f8626327cec22118f13e663498b9a9f23184c6f38c9a9a435524ae483530c365542567c6230ca1282650485cd159d282650485db15d92aa61108aa8931b) (ReplayFast.packedGroup 6 0x296e29d924920cd21ae3578f1f14b63b4c362886a94b73fc496f8da51cfe0f4c24d8be090d73c7c0ae80c10a7642447908fe51e460dc420f8fbf1b4a00dc1e980d700e21f8c37084ed0ee60fa4205913090234d447634437892a126c1dc84371e491fe63d18e7e82ab03040aa8f1f0ff23c8c1b8881122623cac7928f21090205741e284990a7a2f847d18ed290233c7c3fc8f2306e20554240815d01820f0c4088127074a384401e840d07221dd43bf87810dd621546d283db10d63c845ed8e7e9023482487d881094a731a473f49819e4225f61ed8da492571264790481182ba14c44bb8f248ff3055421492090f13543c245476b8c9a181479080c1019a0c6414b8f29194a1094af0471dabc6139a1ccc3cd02e10e3e3d18ec682e3436442a415582aa049c205848102ba030471f8f1f21f6122c904867f0d061a1c38e83c3087a0e3c1ed83d9290636945bc80370ed605c47fa91571da63c949a7853b20ce1b8c37387770f4a0e6412584ea8ed7369401b815d1cfe1dac0c68fdb10723c94763849b0f461c4438c87770f4e1fe41cc438f9c7e3c7c0aa90fb24121c7421e83c30916049c205848102ba3c841b787891cfe1dac24e85311e4a34943ba87a1071e1fe612584e68f1305740b88ed30a7a14bc792471da26e3c841e28be1093224aa0aac71d1da6057478f848b241219fc341868708de03fc40881551cfe1e243fc8da5008e0f7c1ed89051e4e1ae479085b5093a25f454089808ff30f0c2058481006e419c37086e30e1e1ddc1c880130ff2126c495c5311e491e260ae92cb1be23c8442195888e3b43ec96f8e7f02ba48247ed88391e4a3b1c24d87a30e2207e4495871d035e0d1c0cb415d8182056c0ae8ed303fa05742a28ed282d74344769415d82b603040b78da502d639fc0ae90bd1c8d05ae3c4816b1c8d240e06080848f1305bc6d280c100f9168607b8e7e88af06dc22b8e46836706cc276845987523b1a060c0cf01c603a47088da500623a4406081a700e103060748da50182069e1e98f1e81831b8c3778dd11e5203a46d280e31c2200c40768ed301de3c5c06781a703aa074c0e781d11e4a3c747638e7f0182217c7178f23081a3c7a0d3c6e70e563a440768ed301c6384406781a71c8e06dc0f341a78dc61bbc370878101d236940718e1101da3b4c0778f171dca069c7908f1f10823c9471d8457835e06cc22ad5d31d8d0a666ca8ec6834f374479480e901da03bc0628375034e3f949018edb1fe64e3c2d08da31e4e3ecc52d890314a604b4253845919f21ee40a441a78dc61bbc370874101d236940768ed301c638440778f1707b211542258da31b76181478a82990f120a040d781b304ee3684763833508ae069a772c6e30dde038c70880ef1e2e3c8c78f8e272369294e769890314a612ac29d8f249d2303a46d280ed02de3b4a6e8cf1f01de3c5c14f80e91b4a01540718e110062021c0768ed3019e0f4c83386e11ba23c9421381d50f7d374606780e901c638440768ed31e3e369401883d320ce1b9c395816f1ba23b1c0d981cf03cd374637186ef0dc23c7c0778f17053e03a46d2805501c63844018808701da3b4c0678dd10f7e074473f8e2f081a3c8c42f81af1c771e2478a4e2f812e389e1408f149ba3030c21284211e423c8c96e8501087e3fda641c3a72801051e2a5814694a3143c4f14a03834616b24f1c12d101d229e49483bc8fe73a442b646b3845208ac23f45f1845e0b44781432593c6254a0f2c1e5129d072e6c483248247048c5b58de901f617c405481af081609ec2b28eb103962ac495a822b1b8e37447fd836d2a3e57b49c28631004206b482f954f247216e45019433248604a40ad86b31a820f0c2fa832d18a238bcaaa8c83114e202c71346b39d624ad45588ffb024637a41158b6b01f618c40e58dd11b8e553c05495ed004248e42dc951f088e1b1c30041cb9d621a040918b6b1bd203ec0548ab1256a371caf693851fc606b2091d09f039606f42f880ff2ace15142a98fb3023e22ac2998eb1024645d47ef86b307b21fcc11f45f19c7642720e5d09f21123b942a28eb10d9602a40e5909f0046154c3638d3b213a2ac40808109020e294434486a30d6a062c2f8509fa146427c55880a91b8e511c5b4509fa14607bca8f954f0852199c84f86ca9c5f370c4058e2ea1471514a47509f8bea4e8a84ecdc715613ac63628eb09ac742246b15099aa3a26c284ad07f28ae1852849c33d0d0a326a77cc6990a2653e23cfc1a51df117cea9685f31d811d462b7879f0ea132f665e82c511fd2eae34e86951755424624c83c510821e1c3d284e8a11f140495450818de60d348df507d885a0332085c6830d0a042a030c68f00c24fca83dc01d2b4541e6045916ea0ef13b4298435186a2025283ace09045941960958c76a0c704ec7d84adf8d422b7a6b1c55326c60f5430986171ac62cb46ae89230686268c7d68dd4a0bb11b428d918ca0b7213c20050598d320be48ee901092db189c4b65055909e3e7a829c13b26ad414609d948885af44bc16b4f1991524ff259ecce71679371e1158229005936ce9d893f484cf371c6d9826704be3c626d9cdb304ba369a827c3471789413606f93fa84ab47ec2aa855327e9035610080d504aa5772546c64f0b0609745464cc5998a527458e821d158507964ef81e51871)) (q (ReplayFast.packedGroup 6 0x1fc29f81731e4a14242598499140d010e78f836f00b6024c70881c31da6070476381cf0112012c0d78059018202bc04b828b0a7e3bdc78a8f250086080c42087830da201f42d040978a72057478b80db03d21ca48348841012d024e0498f1e812b3ca414f8f168127024c06880d302d63692049c1af0182024c73f80b9012a00f6763803d00b214e40ae83d3025e21e442a840b1e461b9c214872b0f6e3b4c2a0904125be1aac6d5952b02ab12e425840b9812639fc0d78059018206f4769807d1b4a143404bc53f1e49025603e8da4812700f40d780590a7205740498495093a126c7908f25012e06f476986190e4e1bbc04a840b081a4b7479140979d8e016401e81af0a72057404b80950dda1bcc38d872b032e186476981ef22e1025e01e81af081a3c8cb2f85411fca369476983c311a9024e02c803d035e057404b87870de6024c04a8f210816103479184b909da02e476381d7032902e621581af00b2030496e81bd1e4a3b4c364850d12fa117a04bc1af00b214e40ae8fed0e561e8c30c8ec7037a3b4a049c36f078a00f429c815d10820e8479280bb084a15047948ed3234609ec0068e271e2d01660ae80c110d60f0c78f8059012e06bc049840b082e384401e812f1b4a0f6c03e8f211cfe127405c80950de21bb43898d250f463c9476a8ec6817321ac0ae83c3012e06bc049840b00b2105c7088f1f007a04bc6d283db1e42030403e8e7f093a02e406992fd1da61e1c0de8fed071d04be42a80d122f9024e04b81af00b210a443583c302ba0304230812f1c22024c1ef866b1b4a3c5c713880a8127016421480c108c204bc708809710d605540498ed3037a434421480c108c21b143368ec7078605746d283e11b46215425c8a7f0dc2125409b84ab0e1e1fe2049cf1f10d6016404b84290182118409782891e420dbc02d8e1101a600f404381af02ba0f84362807d1cfe12740e881b909663b5476380f70f4648c489987110dde024c1378f14837303040aa807d1cfe0744790849d008e3c7c1b7805b025e3844069803d010e025c02c886b0786057411f8a7f023e06e41a8913301ee3b1c1a286d486a307fc10b89e504663bda144c1e3035e0f6c6d2850d1e4a4b740e441b9967e2d22097c64d012e016478f886b23fe070c0e0827b1da6199c3368ec7039e3c9c3308f1701123ca406d829f107e0f1c4c0409780b2030404b84170749025e02c8f1f10d60f0c0608e11025e36941ef83db1e4e3c8485e817d1da6034c1448ef70ad2025c2248e8d0d8a1fd40dc89fa812f3bdc2b4836f1c2200f421480c108c2102c1c987790de231ec04b4289825e36940608155217a21ac1ed8f2100fa39fc24e83df1e4e011c1a88289147e331c36e8d1b0ba2172468792a115b91b7639886b90cfa15d460f85c318390a269c78db70aea0a24541930516ae377236ac1d11e4205747928d250a761c940f54351825e369443583df07b63c84060815500fa39fc24e8f2700b210a41e1876b089227ac9fa412f9c22016421480c1025e0d44333846086a321ac1e1815d10aa1b8c37780d11e3e00f4205835124fd0506326866b0cba3c5c794829f0db904be4358e1100b210a478f8141114a04bc43583c302ba0164214815501821b54224825524a1229607d8ec710d60f0c0ae88550dc21c3c07c8e7f0f4612540148f270f02019402c84291e3e368c77a88a5089219942018f2903261db4abb8f20914b21ac1e1815d00b210a40aa80c10dab1184205927f04f61b520a0c06502aa05048a88ef4828301642148f1f10d605548a8812f9e4e0f0c708815d01823bdc2b4812f081631ec93f412f88c21fd432685e280b30504708815500b2204409780c100b201f443583e1085605047088da51e3e06bc0e18ed30a1a2a04792481181f258020a0c12f0182016403e886b07c2369478f8f230786057442a840d0dc249fc3b98f150502001c78b8f2905621fea097c0c100b201f46d28f1f1e460dc443583c302ba0f64790841d025e384442a840d02e21b8424a84990ee63c9483b83e8825f3c8c43583d91e42107478f80c100b201f46d2803700aa02341e1812f035e070c0e08ed31d8e035c833850d039e1b8479287bf085a0a5c066412f8096055485d80599e4621ac1e1815d018239fc09783d907be3c846d2849d028205c44458e110f0e0e947f6840b0f462f6476384ed00b104be7918f1f10d60f0c793812f0096011c0278e111b4a3bdc77a8569114904be73f886b02aa204424a849b093a3c94790842d07b62de4097916d031904be097823f1fb20f025bccda51e463c7c0aa815d035e21e470881c30382063411f8fe128f61ae2408ce7f1e463c7c43583c302ba20441ed8f2111161e0c3c386ef1fda1e8c7638b79035e06f40e08ed31c2200f4069917896f3057443583c307b63c8444587871fda1e8c7638f1f16f2102c2068f5b1c212de643583c317b213b41d448119cfe3c8c78f886b078605540ae8da5006e050438a86e10e1e1e8c40847159b4a057403a88551b463bd48368e1082833c7c01b886b078605740d788791c22070c0e08ed31d8e1c5483340138f021c3c1d0801302812a06255853494b70e94708486b82aa333443580c10d8a3f32435c6af01823c9443586c514b6083e1078da494b712547928f1f02ba030401b83d314b63b4c18e81c32a99) (q (ReplayFast.packedGroup 6 0x57423b81311e4a24d40b584630a721514aed8ed282e73694068805882d73c9401e8e471e3e121c8f9844d0d8a4fe44ae8c8723d20b146368cd707a614ec6d281771da504c6276803d1c8e057425585011cfe3b1c0eb87dc825f10c41c0406f807a391c06084172bf212e48fe806f07b20f6c78f8f2722ea369424380d91e2e0b6477b8d9d0ad22992037c4170862409caef40599e4600f47238da500660574060842900b201bc22e83c300e21b8437387810e1e1e343d281611cfe10a4060845d0786118401e8e471e3e095424388411e424fa425c852323fa3c9c302864d02ba03048b582970c6e3ca4213862b0afe55dc24a8a2509cd01be01e8e4700660574060840b082e384478f83d3025e06bc0db81fb1da5016601e8e471b4a00cc0ae80590816105c7088f1f07a606ec09740598a7210a4287803d1c8e3694019815d018204c403786e10dce1e0438787a502c239fc78f83d3090e210427284eb1e4212549f484b906ea59acabb8f270ab204b490f8de700b104c66d28539007a391c019815d1e3e124c1e9848700e21b8437387810f4a210427284eb1e4212549f48375226e59ac2298f2722ea176c5354119807a391c07981b700720574aa587111fda40dc840811881ff00f472381b101ea05748938f1e81ef03046ed803d1c8e1c7c88080f71e2e0abc32540f7807a391c07a81cf0e3e066427680c11bb603f4794815d01b607a429c8f1f007a391c07a842902ba03dc893853b0e063c943c0852f1fea1254790842525f903f60ae82b101723c5a07bc03d1c8e03dc6d280d701f312bc78f40f7807a39fc72380f502ba3c7c89387030e1e56e43d18f21092a597a05cc0db03cd025e01e8e4701ea057403ecf1f1082521c8934059aa56141c1e0966b0cfe16c2021d3fb0fe900f601e8f211e3e010c215805900fa43ec245867f0d0e11ccb31859b2cd636941e180370e2901f603e8e7f01f23c7c0218f351b4a0f4c05c4059807a3c84215807d1cfe03e478f804300b214e40ae86e70f4a025c07b83b91fe6125487d84a71e6a36941e984e901fa3c9c096813b0f72092c8ba8ef514a903f678f804300fa39fc02c803d1e420ee487d8f351b4a0f4c1dd80f90b2245443648131029a15ec27d40f7807a3c840218377091627aa04bc6e30eee00f47908f1f0086016406083c307b6111c22983d91b4a0e9479386c7006e384404b836d06ea0eb4791840d19660e4a04bc03d1e420f6479380590d8e111c1ed807d1cfe03e478f8043012e1a1c34086850f723bdc77a85790fea15a45434097807a3c84060804300b2111c1d28e110dce1cac372842b00fa39fc29c815d0a8a3b4c3db8ec7234e025c255902123061aa472d409780fa39fc02c8785052e010c8d380c1007a3c842a28ed307b6369422383a51c22034404380551e4a0754835842728660cf48718f2880fb00f47908f1f0086016429c815d0182025c01480fd01fe03ec763807d01ee369401b81350e2a1b84373870f0e561e8c5b284371e4a111c2a083a51da61edc708413588560f647f540f780b2025c07f8029027200f4790842b07b63f047f9853f096901f607f80fd005200f47908f1f07860f4403e40979e3e030404b83c307a6083a04bc139007a3c8402180971d8e03dc0b58da5008e04d487d848b0cfe1a1cb31416b9da63c7c02180590a7205740328093031a1b9c39587b7215e384207bc05901ee150c79240f7812e3b1c02c853902ba030424d8b650e323fb43d386e709ca120405c90c31b4902e6021815d10aa58047084097812e010c8ce8839241204c40be8da5066a00f479080c10856033409a829702ba012c0278e111dee21543708741245a3c5204bc0971e4a126c09c803d1e423c7c02180590a7205740608ed3017236940c680930dce1e9427284810261025e09c803d1e42010c06091a5091604c404b818d0173011cab940978a820162049c03720cd00f678f804300b214e40ae83c5007a120424580ff012639fc24e958f0f421e043878d2511161e8c79282991e45024e02c803d091603fc90490fb09023c7c1e280430a72057406092df274a3b4c763815302e6369401b80d700e21b8c37387770e5622043db840b14b500f6021803d1c22024c4088e7e8127024c02c8f1f078a127404b844717c1025e09c839b00b214fc259403d81263c7c1e2839b0086016429c815d088e00f473f849d17c212cc293854107523b4c04b8ec6807b024c047803d0831024e78f83c50086057406083a51c22024c791840d017239fc79a8da510f221541cc86e1092a1dcc96f887b03663b4a05cc0931e4610740608043074a384478f840d078a057424e915d17b21e1c2768fed0f461162049c0c100860e94708839b00b214e40ae803d1cfe12740498fbb0a823b4c22a809792d61eda01ecf1f078a010c02c815d1e6a369442a86e10f022104792854110be3b4c22b803c8127010c78f83c500b214e40ae849d22ba1e1c7f687a50f4613a476387f501f6454203ecf2708563faa021cf1f012638440e18ed303823b1c0e78059035e14e40ae80431b4a00dc06b81e90e521b941e980708087024c70881c11d8e012c0d780590182010c21583db00fe05cc73f8db501ee14e420b8f230a7e3c94278849b083e3a22021cf1f012638440e08ec7009601640608f21078a010c20b84471e46) (ReplayFast.packedGroup 6 0x3679280091e5210ec0038f1d03a600e4791808d007a391c0ae80c120d61be437f87bf0ef21bbc3aa8725001a38440228055035e02b4055840b04f603341588f1703d60b1c29c864d1f7e3c844178f1e80ab074c01c8f23011a1be437787bf0e4a0034708906b0ef2057405c8f171eba3c9c0498f1e801b074c01e8e4702ba06dc8df80b904f6003478b400980123c7a008c0552056419a004c0071e3a0aac0e980391e46023401e8e4702ba121c03e8da50022002402d8f21015e384404b849307b6228a057c40d1cf9004601c8f23011a001c78e81d3055601f46d2803d1c8e004404b8e1101a610346c086f8812f0f0c96b401180723c8c04680071e3a074c155807d1b4a00f472384870022034c06d8e111e2e3d7479380930eea1e043b68f2107b63f2c77b857d09263192049c0391e460dc401e8e47090e01041ca83910ad2102c16c8ef6802300e4791808d03a60aac03e8da506e200f472384870082057483586f90e0e1de482b8391081610347088f5b01ba06bc13d91270022295c78a407d80aa0f4c06b902b0125001e79281e300723c8c01e80c1085a3c5478f8371000e36940c7805507a6035c04986e10dca1dcc65f8f2920f20fbc0e781d109da3b1c73f902d020239a487e40079e4a03040038cbf1e5101be07a8ec6800f3c942168ca300723c8c78a86071e3e030478b806f07be417c77b92250e961e4c003840b070101be78b8f15054a00e479186070c3600f47238f1f090e3c9c1e8864f00de3c841ed8493221d01be3b6858127c9018696b8e1080b3014c25087190f16457201ccf1f00b206bc03783750862018476380af1e4a076c01e8e4701ea00e4708815d224e1c0c38d819909da105c20040598072384402c8045018201f2037c0391c22016402280c100de01f620b80ac80df02bc7928f21007a391c0308ec701ea05740d7807c80b302bc79280611d8e00e470883e31b4a016406c8f17082e01bc16c8f21079a02c40d780968163126401e8e4702ba1fd478f84870e3a2102057c0391c22105c219803d1c8e018476380f5007238440ae80c11e3e034405880af01ba06bc00f8da5224e12bc2008703016a13b489f40d1807a391c78f804100c23b1c07a8089007238440ae80c104f6034400f8045009a51bc6d28ef70c0a01541e982a1052e3c5410182750e8a1b94369807106de01bc79040d19e3e059407b8433007a391c0308ec701ea00e4708815d018202b40d791270e061c6c0688ed301f210143fe92f909da066405a81d703b21c1473f8f1d1b4a452c87c40d1807a391c0308ec701ea0574893870701a103e630281af02ca10cc763803d0182071c2a18f1522d23c7465f861318c23cbc28889c106c903de01e8e4701f203dc2438f1e81f300f472380411e3d03de19a803d1c8e0184763815d01f23b4c07b871f0e0e3c7c01e8e4700c23b1c07a815d224e06bc8b640f781820a8407b84ed066a00f472380611d8e03d401c8e11033a066c0ec81af1e3a0abc41e40f78072384406082a101ee0ae207cc0f503624a7488040f78c0a00f472380391c223c7c2438041066a018476380f502ba030414b8f1501f2046c381874122d203dc13b8f1d03fe080c13d8cbf1dee4af480940f98072384406081af01f202b400f92a881f300f472380610072384478a8f1f090e124c1fb83430d0a3574a8e8045014e013478b8ef711c609f450240f78c0a0a5c19a82791e29018601c8e1107c6030420b80611e4a03dc0d78f5b1b4a016406b91171da503de07b803d23fa030401c8e1100c23c9420b842907c6391c6ed80f91eb64fec6d280591e3e1fd406c848713ea3c5c36386c524e103e607b80391c220184792841708520f8c0df8b0f1da6075407c840301fe369406b805881ff181414b804501ba00b413d81ff19fa3c5413a950101f903e629d803d1c8e05741b683751e3e3c8424383c50932163a07bc0391c2201847928417085200f4723815d105a12e420081bf1e3e3c841b68ed3090e0f1429e4061882e140484782b90abe184c29f907e807300f4723808f0072018476980d3036e04bc79280f71d8e3c7c24394d71cfe2b9c29c8ed481ef0184769803d1c8e06dc068870701fd034639480f680c300f472381311b4a034403080f91d8d01860988da502ba065479083cd10aa1b9c3d286e30eee1b843c083e302e63c9401e8e470a023f6c78f8495090e0dbc97e92d109ce0e5421285bf00c106561f1813102e63c946d2803d032a3b1c28085411fea062c745419581a200f472380f9836a03e2098c0c1032a0dd41ed8fc3026227bc65c410786ea10c47f28ff3020e365449a81a8820f0dd42188ff324063f94013801b0212041c25a8b4f2c4d065678f8f21032e06cc73f83c5032906ce01e8e4702ba03040bb807f0036054c78f91f32be9065e790803d1c8e05741e183df1e3e3c9c24381951cfe05dc0cb8f25093221043c18787206e1e946bc84e71d8e04b4a8b419782ee3a2a0cacf2106de00f4723848700b600e4043815d01e612740ca92fd25a202eca8991330e221c6478a87770f4e080c1ca908509cd06563c190370376449a0b5c1611fde2102097c3e302e600f4723803902ba030406981d5036e14ec8a981e908161ca478f906910823c841ed812e826300f472380c1025e3c7c243840b06ea10c47f992031fca)))) (q (q (ReplayFast.packedGroup 6 0xf48f98e471e3e121c4ac80110316052c01c8f23002e3c9420f83711b4a00cc0038ed307221dd43bf87730dd60fa4256885509da3b1c6e48e10802f004c78f80111b4a003401e8e4702ba12ac251818b091e121c1e989588027001c769801700263c942a0931e802f3c7c00883d31b49004e009803d1c8e00446d28033000e3b4c0ae80172622215406c8e111e2e46448508714802f2f8401c8f23083e005c0068013077200a478f8371000e3b4c0ae86e10ee60fa425684ed0a363b1c0d487e303de259a00bc00d01820152009c42b0019004600683db0856001c7698039007a391c0ae8f1f090e00440098e7f02ee07dc8aa92f50926467c70888ef274a06d476340139e3e00341ed80c1002643ac77b8061007a391c0798057090e00e479183710082001c769808d02ba103401f83970086005c36886d70eaa1c443848161023a3c941108020808700e47918371081a00f47238487008200fc1cb80f3000e3b4c0ae821b04320474381870b0e1e1d540b081411f9e3c9201fc03d1c8e03cc02b848700723c8c1b88041000e3b4c046815d0efa1dd43bd87550e1e1b343848161023a3c9410b802182823f3a009c011007a391c78f848700723c8c1b88041001a0f6c0038ed31e4e0f4496b8e11081a0e443ba870f02c245b47924011807a391c78f848700723c8c1b88041001a0f6c21580071da6057406081af002205dc0f78e7f226203cc205811b08321c34850877f1e4e0f441c84011801a0f6c481400d800e3b4c01c8f23007a391c0ae8f21083a00340088013035e00840bb8f1f0366124c24392fd07be25a43c18f27271e40dc4b99127025a03c487c40219e4236941e6803d1c8e004c00880391e463c840038ed302ba05c44458e110f161bac98880d923223c5a009c011001a3c840038ed300723c8c01e8e4702ba004c29c85411e4a008401f81771b4a0f3444587871e3e1e9491b403f80723c8c01e8e4702ba055ca8b91f3233e3b1c27882c28043001c76980c103ea001c76980130a823c94008800d1e4200e4791815d018205dc0a68da507320f347088be1088e4fec05840138022001c769800d00723c8c7908373007a391c0ae80c103ee36940198399079a384444585250f0e1ddc78f87a5105e121c205804309cd004624a8f2109323c9498f80070a863b4a006cf211cfe127473f8f21001a3c9401e8e4702d63c7a006cf2100723c8c73f800d00260084388903711160f0c008803d1c8e03cc0ae80c121d63bdc01f8045035e4612022c00722da3b4a010c0391e463c8473f800d0026222c1e18373083a004401e8e4701e6016c046815d0182014c6968f251e3a43ac77b803f00420fac3c886d304063c52010c0c1197e00e49564013807a391c07980391e460dcc20e815d01821e0c3c3878f1fda0fac0298d2d1e4a3c7465f92ac802339fc79080391e4600f4723815d1b4a00cc52992af0022222a006c03d1c8e39fc07980391e463c8420e80071da605742058f1f081a38440068da5255e016479285410026125498f401380824574008c7870f163fb437587492a25003601e8e4701e600e4791841d000e3b4c0ae80451eb61eec0d78ec703ae0f1424e912700261c0a004c40d1b5d001e78f80391e4600f47238487000e00847638065011a107c0ea800900fa3694006807f002213b49d2902d0926024c1e88f2703c63d740e64093800e14ec01c815d17c22564631948b0d8e31b409486c9228e13ea032c0391e46023478f8007083e0754004807d1b4a00f4723848706e205741e183db0a7a3c82008c0391e46023478f8007083e0754004807d1b4a00f472384870a76057403287a101260f0c00884e4812701943d0803d1c8e00e479180071e3e0084763808d083e0754004807d1b4a121c29d837102ba0304006807f0a4213943da83c50f1e3c841f480558856102c02a407f8a1e00e424a8499243e3c842159137077e0ddc915850504fd019601c8f23011a3c7c003841f03aa002403e8da506e203043c087730f6621041f485211e42102c008842b00ab36d4898402181ea06c427885f924d620ea008c3db125500260048297000e24ac060842b019900260048e7f01823c5415382a51e3a455c79440099e3e00f472380072a9600246d281191c224b5c01e8e4701e600e4791841f02ba0f0c1ed80591e4100267f686e70e261ca405b803d1c8e3c7c020800703aa0574060806500e2418495783c31e4e10ac00484630a7207aa004c66b0cba0252003cf1f03c63c9401c8f23000e107479084211e52002401e8e470022369401990670dce1cac37187770dc21d0405d841b0182121c1b88391081610341f28e11019a008478a80fd1e2e06bc91293fb1ded00460f18f2500723c8c003841d1e4210847948009007a391c1ed8f1f090e00342559149226e40a47ec802925e63c9c636812d02b1003601e8e47090e078c01c8f2302ba39fc0c480f325ea02bc7084009807a03041e181a71b4a3c7c1e88f2720523b6c255801f031201fa003cf1f00123ca400381a71b4a0f0c79283c507a23c8479380972052384424a84ab023239fa003c0071e3a074c01c8f23011a00f4723800d1b4a00cc06b82a7002100360048f29000e3c7402a8093054e0032049cf2500b63c8402b8e7f095600f472383db226e3c7c97984871145015606d80211e2d) (ReplayFast.packedGroup 6 0x1120d9c5f7190506c63029050834f10cc479419d85ea0b120cdc55d1be506668218928800718f400141978aba084a0cac479096d05ce17f947e82e3157c762416d8a920e3481a4165825a422a0aec2e71c7905562a7928c82a71b7c3cc87c72b620e242a38f5882a339a49ff414ba70a0a420a3c7b923e505061658290816b02d42044137857e293a098c911120104be2e882210ae24a5c179411d85fa1d843e0411b8666216a082cb5916a6041459d411988161fd2089c2e103e6261a009c5f5002504462f49174821754746f04105a5122c8207fc67f0d0e11d419040fdaa463c2207ccf531e1a09846e140f7a0464c3a07ace9d1b71034e35580d281bb329447c40438d92010c45393fc80c7095c03140d794262a24577821d16d900d647d803481a70c7c6b483328087035c06e81a501ea351c14780431b8e0286333951e8087035c36493e301a603d46a3828f015203748d2853500861a9c6f240438d8a1b241ea93e30142034c07a80cd286604a46288d47051e029c29a832d04664c6c003820b09520f24333804281eb10b406940f1862e0d7206ed3390a15035e1f88d4701ae0fd40698501051e40046e38e3c81af034c28082e90685034e1ea882b0a0a1b2423b91df0d8a112443240d18346187c52c83e3018326bc1a140bb8c3e051a05cc52d24b102de089811115f502d62a98617045208acaf583ff005902c609480af85c252da056c46b206502ae590813b27d9025e0919470812b08e400340939b56055201fc03f152501fe051829080eb370c12d8f5280df55546e140599aae054c082848e80433314a388059281a0084a05834d00c2494c33794ab0ad901963f5865880c30afc50a4059998a51c4a05940d1536016463e8673090e49745664059845e5034a38940b198a0d5c40282d106663bfc4888a9b099e19cc4ff8eac80ab286410f8a9e806b2474498821d1211008648f940c80030084169857d002e004c1e182f5159e001c02c8061025a34a4628858500aa288c01a8e171aca38a48678065209200b4370802f009e01d48f98001022a29b201ac021159e15f400b82d300c234a46e3812d002628440038c510b0a160c17a8565078600d46de8dad1b860ebc86782810e7236c48ba87d52272191201ac0610042001c00982d3025a31442c28583159e15f46948dc705ea15941e185e3006a19347a28f3f075e45d43228acb1e710196355820b1ade3f9a030c0590042001c17a80170786370402a8e2d006a3d0a02cc0210afa2b3c026890480ab01540a68021002e368c56780591d0a1c841578cc080b3015401080171b46016400e802b2a6e072c81c82af01de45aa02cc02105a615f402c822b0cbe15d202cc021002e0b446d1405580421aaca8c8322806b447c4254021a54215f4104801700260f0c93c931b004200d4189814f029a3404026804f045647cc02a812d144628445368059121900d62be931b12be15d2010c5750afa4c6c00b8209204a49e400983c30d0a197c8f7804d009e08ac8f9802100aa04b462885c9006a2ddc4cc8af700b304540008e490502392a02ace2d1b82395495188e9035e05b440540219aee4af476140178afa005c01040538d1e2eaa022c0271a79004600880439bf224ba01fc6230c3e2a2a00bc3db002d00f64f18bc2807329bc5508b9a806b33cc2e48a6c802f009c02480e9208e052c4bc4013a71e1a8c00980172206053c01a4017802e15f4010c0491209005e1f08013a71e1a8c1d58013002e24d409b8477020200840a8857d0202371c7f3907527f9008600980170d4624d409b810107561b1c9c78301259a154c4c58c70802f008400b403582960caa010d17500260eac9c786c700720b84010814f060a0cfc0d480351fad00e69c7832b22ea004c1d5938f0d8e3f5c2ba86851fba33840a580359b8e0ef2010cfdd0ae9005e9a1857d0026005c2ba86831fba155c2d4902d07d9005e009938f065615d47ee902d2945004e1d786c70a66128c351938f00260ca42be84a909560eac00b913b1052560c085899b03424d0a00bc4a30d460ecc9c780130652231c2be84a909560eac1d784fd0d8a1b1c24a84ed02b60f0c4c491750d0a005c116847f04f603c455a916d030e4d4463a834325f2142c677840b108a008451780351c0e37dc6b380d719f500d63f880351b8900860108039007a49fc6cb8d8b06c6373201ec7bd1c3e38c41398e00807300f470a4021804200e4add85c9007a37ec7078339177d00f693f8d8f1b0a0d8c6d440399b4e49fc709402184be00846e28d67006b364c1b18d86804356ec2e4823915fd005e027804d030e45b44bd83ed1daa1062009c57d0d8e45d4009822b18e1004e362857d22ea0ebc27e86c70026005c448924302461ff47fb8460802f15f400986a3094615d434284ab0d8e4d5435983dd13364d0a009c57d095208b2006c0c305624afa003cf1f00260f0c01e8e4700223694019800d000e3b4c0ae83d9002e1b8c42a80750e2a38448c88da2802f00f4723848702ba00446d280391e460dc4006801300660f0c1ec8f27006a3bdc0038ed301821ddc81b83910816103470893fb035e06fc0379126802700446d28f1f07a6004c78f800d000e3b4c01c8f23007a391c0ae80c123e6121c4ac801708161034708913108161b1c0f78c6d209a1fd200bc01302ba)) (q (ReplayFast.packedGroup 6 0x80a005c08901de2264005808d0116059440087ff0fb23ebc450860d112a0c8c9ff83531f6a4d7c0594165801602240b288a081132164428800b02520224447827f069e20d213fd0891f510226005886f0d2604a407788990112023412585cd0d6220043d58323140622248e984f9110611b487d888681df1b2444680ef106a0c7c005827f1046134c089900f11050c7e44680ef106a002c18f888f05fe21641a3887505c2280c19e88a111120d4c28989e2863f21640778835068e21d4844885084ff1384005c00b106a03be1a788588167271c449400b913a1b1c0054087822a302a005c00b10a22162005c32306c609fcaa79457063e0224043808b1bfa09fc18f81af0166002c043808b01de4ad470e94e30702385c97f8eb71c061dc46fa40ef96be0d8c13f954f024603bc55892b504660ac4aa8889681df0c7c13f8d710d8a03bc95a427f86da09fc1b1831f10620e041c78391291a101c415880d06890e3e80a92b107250e06043808b0652385a13fc36d04fe0d8c18f838f106240541c083939fd20a4435294e287030c7c1c0438f863e0d8c1b6838f0722101421a88a1010e022c7108e1d0d7638621c8c2932112554441b9054871f0224043808b1daa37f21c0c8ab03990db618f8087011a022c70d427f863e0234043808b1c360d8c18f836d086609fc203880d06c61b141a2c88d068a21fa13fc29321120fec027827e86db10141498281211247221b1c31f0112021c0458323034637f21a8c2930522490c7fc432183423bba18fc6c501520d8c190831f111a0234043836c8643022404688e511ae22c41a891d721f61e549b388ba863f0c841b18899013e028c054888d063e0d0c34282e916860d0218fc08d063e22b433888ae86c70c84422902e864721d41a3885886431b14191836303420ddc0d180a906410dde051860e86c702a4046808706c622341b6c36d0f2a104443f436d91121ea4044808d23ca21b21b1c3230146067c3078362863f0224046808708220c7c3ca9515119d0d8e3628089011a022c1b188dd11be2394465860d0c3e1f7c92687b11182474c155436381520224046808710fe0d1487d836311ae22ec20891d923a50d8e1b188cf063e23421b1c089011a47943d7879923ad0d46044808d010e235c464841123b2426a1a2c8a1113202340438411063e1e543d488c28673027c05180a91406067c14789ef0502226c48743238d8a2112190c87f11322254436831f811a021c04587d708210c762cc8d7685ff04a416282ff062f0c042454305a23226ea180c68308e211cc7cf42ff96660b1e0e782c700cd0b961a38b14858f0b1c12584c7099e512c4a542d3868e2c5a163c1cf00ce073c125944b128e138460d41cfa1f6073c15ccc4109a6305a0e7c1290572302c0e782b90d1a04a44b08c0f0a922c548788bc085730ae4094838d116a0b1c2698c3912c230f2163c5cd09a6422c400898d16350ae61628bf921f60ae2056ca0317ee144c056868529750ae62698bf2855743ec60542a7854e0aac15c900f069a375a161c5d50b9a292a15cc34d29722c6a155c27b131d0a9e13d93fc854b0a0411942a1967a339c5e3429982524f1a077c0ef06390a266f2828e8507092c0ba4281805615847cf427f846608347cf427d9aba0d0a13ccc5718be32aca034277a86208ca111c22315d9046e0a782e5004e1aac08d95fa80c7018c037427382464d0a137ce590d3e347a135c2091a45098624980471225097e993828e84ab030c853423f861a19d424440b791d602dc4e281151365084e110838d05e61d6c3ae87c70ea107760e58c8909aa319a02ac1dd00aa2d420eec2210425057e16e869d0ec21f34a0a82fd0b16119c09c862e801f08e416e869d0a92088494587c10f961d843e6873f0ebe0be417e8589207609a413593c303ba0aac31282c102be003a116c6671091087e928924284370e34a088488842f08e471942078b7a17045f641138226085c40282171f4e044c10b944b02ea4d24103813b272e39ec3649380842f081c364813b153a35846468eec840f019c103812884270874571420f88ea11cc6e38b40840f044c09d8493024e4d24103938126860b8419e8e4f06a64e5c5288c80840f049c9a182e1067a0d4c5ad9396822753d4107813b02263e9c2458687040e133c65a4207924a0d344908917123224f40f9908a8227081c277820f0252059460e8e73099e044a103c20712a2133c6104207843609eca7a82170a9604a417a813b04261a34845861f288a20043ff90630fb23ad40f082070c15086e10b821b0506084a10dc13b041e53d410b821b153e133c48c94f71241086e1a68abd099e1a4448c8921127a1ac410cd4cb03e5085e2a594f50276085c4bf821917a6383434d908b20a61ffc75a82ed10c1086647882178a9653d409d86c91a3a1ac47de87ff1d6a0bb4591421392ae133c613420fa41253d2105c2bf158d080e2a98613143a33c484c40c1834603020ffcb2102764a420fbcd331a6107d62cf931a83d7547c42741e7833e241c44d81e38b562cb20ecc12d0d61075e3e6903a83a724941108900839f304c51e85d1211620043ff87c30f563ebc58a8c9d26a64a2c50185470cea269460441cb89be136460541bd844a238c48041bb8a36570a0dcc34f142906de3638ee88163066405840458036) (q (ReplayFast.packedGroup 6 0xa8c6098c1714421fb43e78765170a1a7437e850f0c46171c11a85890b1a301c33b839b273e0bf2064c153019230320a9c00f17be0a8c0a98c1280d70a8c6098327181a003c5ef806b182a054e2ec8b850d260b145f986b1100e054c094432780d6032460a406ba72630343638c0b182e0c9c6088b850d32003c5ef82a31826173c1ba806b08b50dd69c98c0d0d8e302c60b832718222e1434c800f17be0a8c60985cf1812144c0eb406b87aa2d1c741806a864f2e1434c800f17be0a8c60985cf0a96532430f8ef9210e143c28a8c0907c646a4603400f8546304c0078c17064e186c30f92bd18210c9e1938c15001e004c6038c170d8e302c51e8b85116e20543e783752542303a1bac2a318261b0c69d8c10864f003c064c129162a0d1c5d8832718f9003e606800f182a04a460b8375181e15641518c130b9a2e1434986b1100e1b7c12582c5162a0d3455d83471762280c7cf884f01910dd61518c130b9a2e1434986b1100e1f443998a3c801f2e1460b8699181a28f40078c0f0d8e17bc58a82e504422ec41ba83b30b4652b419e4375982e0a8c60985d11816301c28a8afd1822075e2ac86130c36400a08ec53b1dcd003e60683c3170a0a8c6098b15147a0b742de869d0472003c110831f20de04743e0849f03ad0b3e0c98c1085471b2460b8c0b0546143c2898c09162a0d1c5d8933b10ad0a8e3628c15182e0a8c6078a3d0b964d84407861b12b60d4caa88c9c85730ae41674371993a0c9e8449352859f0b3c3628c14859f0a8c8428c0e8573088458a42a38546549c60842a38c0a305c58a93f9181a152c36282a320a63052151c22114790a5e7e5857c850b1b240104273992e099611482e281cb09cc17092a10aa21aa43578113050a03944328ad90d92083e69386171ac6140c7f440e5850a09cc2a886a905c21a24950820f01ca4a8414282730aa21aa41708689041e09949fc82970af6085403e88070dbe1cf409694410226132c7fe8269046e2dbc32b429797da132c5724285869a0992139c26504e64a841a38c9d176612fc5d6427390ee15442bd822904ca01f44008757042a325c2a886a90d121a1c16d92a5092109969508b1709962c4212fc27310ed02c69fe80b110ed076628d8ffc80fb01f469081d880fb43ec03e42138d5e0082100cc9d09a62eda0cbc4dd181501f60ec868f025a422c629812d21163bc4096908b0766099426d807d08f254cc4ab407d825a422c13284db0426097c03e895707660764345814d10fa440c100802d048e065a100c079064e111c3fa407d84be099426d807d124a0ecc29f93aa80fb0a1410a812d211601f462e812d04ca136c1d9825f042601f484586af0ce62f0c9cb810d12ae2c149d58201013e14aa142d2a1025a422c6254265825a422c60b425f825a422c15c4213825a422ca1041378ede04da100c2e106c209246b4407d8d9204b403e811303b21a3c348908b0e8e332c7068d150bda18cc4428e4c80fb43ec09681d90d1e422c3578b4d12ea29ec0a685ed1411002e005807c836b002c802418980160a8a0c2c00b04c905de005870082d7002c3df4161801641aa09bc00b0dfd0466895818512a9041e62e8137159903ce1c68221042619dc33c856f0f921222073d31b04bd035651b8c5c8133312c5008c1681234ac429a4085a6e60ecc4998dde810316541c48e6280af17d42ba867d0d71011e5af8dca807731bc55f402f9df616741428efe802b0dd41be85b8801303a40428081008e3dbc72a80571efe00247bb836f02b6121c1e2816b0a7a3a840bb8ee28013015c7bf8081008e00bc00d90eb010a4b5c00481af002900267b78e55090e056c716800902ee3a840b087110f1e40dc6bc8ecf0352041c2768f7d081a0dc420f83e880133dbc72a84871c5a3b8c07381d50a7636bc8d180090816046413d8f7d097210ac46291fd0121005602b808121d600bc00f808525ae00ec1dd83b9002a3c2c716857f000e03547a88f7f02b6026477181d50a7654a48d14099915205dc1588c9e80af02040238e551ede43ac785801f00360074042815b25ae02642168057036a3ddc8a084ab2a064e3c6ff8ea1031215fc997801501e622a40f78007224e0a5c5868c8704021c0c1109320836b43ac04080471caa3dbc7858487078a124c51c8b2b044215f45f340999caa3dbc71681af01ce06d40bb8ecf1d4206a46ca84ed1efa103404c8f77078a12745ec4099a282467c0fd4057801602040238e551ede43ac785802f003e0074042815b085a02647bb83b90956540c6ff8ea1265e005402b80f3090e449c4f6800713d21c0c10083830d9902660428081003a3dbc0238e551c9a2a3a01dc1af019602047b790eb1e1600bc96b8e2d08563ddc83e84291efe3df420683930de2026401d827b059e3d421c9d06910810e46353930c871f2e8404a8a7687033dfc2c28f7486131b14184838f18250c2636284770d4a0e041d985ef28123f6429683090b66450ca198c9c87031b14609847700260b941c08bb10a1e479c9a9438f88ee004c876901b0a1e0e066068c170e86303a08ed341047204721b6c19f13710d8e3cf8342868b48049c44323871a104c914431f8b864fda13fc5d10175080e2e4886682cb120c3e88817119903be1cf8f3318a102ce1f9842f0c21023605a83ca811701140d640899ac6) (ReplayFast.packedGroup 6 0x2f8c5e4825906b62fb4a4b8a3903ba2f9c06885d107260dfa12cc0810d8a2f2428994970546271c0ee8be700d64f4c5f6830927fe0bf4148835304b10cde2ac861305fa4ffc1488bed0c3628e41a982bb0ba217f20eec20707120cdc0ee8940866f081c1c48b3115a60204035832901a2081c1c48b310d8a0cdc1a38bc506ea31aca458824866f08a4040806b0652081c1c48b31066e541c170904e866f0e2410380810d8a03445988825068e0dd45e240d1810203449c982a281a32dd45f38a3916220d6c5f68bf113a24f4c50180d1068a2faa035cbc905460204035939317cd01ae9e982a3066e01ac5c08b1105ba2fc434c8be501021b145f6839517d6152c30f90fb17c2145473792c510260f8c3fb92871d750e56151833700d62f9487d89a317c21a1c80683918992250219bcb1117022f945f882a327a60e445f382dd0d320cdc3ac8396866f0e543d687db01a22f8c19b8fa106a606441a040d181021b145018bed01a22faa1cbc699072a1f143f08c8b090a4f0a1cac5470a962fac50181930c2e2f8c30d83e326f10e4e05d8bea87230a8c1c4d39301010cde289833686fb322c5f342a397d2081e5e4835b05460df41038bea86fb0204363837c870711ac3f0437f97d62f8c5f28ad517b90df61ad845a840f2fb45f8949702462f9c10380ba85470a8c5f84375a1120222151c35b17da188ca4b82a326be204c9e98bc90f8642245f3934119fe1fba151c37506b62fb431194970afe0d4c9e985390102424c19e955113760d04158868505d20b9c9018ed503220a3c148804d06fe2cb45f1880d05450dd604086c717c90d6e3628080866f11ac93e43098ba228e2151d24d17c103f607e8f0c81032fbc151807d0ffe3ebc40087c3292e2fc45e4808117de4f4c8448be705464ffc17e8353052618b410a812d0ad90a8e5e48081292e4f4c8448bef054613ea17ec09f01464ffc1708e690686349c0cf889a81030bf40408bc885fb2fbc17e812900fa20043e1813b166a3284645929081032fbc17e812900fa20043e1813b17d64a4410a93d301022ac4a6a4081866e2fbc9e982fd025201f43ff8faf10022fac17088cd16621f0c09d92c3100e1b7c04093b906110cde17e8bef17d6152c34690f114710c265e98bec85fb2fac9e9830917de0bf408990fb16990c265f782fd06122f9c0508bed064f04ec646430996fe28ca17ecb1117ce2fbca20812917922fbc03e87ff1f5e2fac3648bed14720524114822b17e24f4c346920d1d0e0b841a98be91b9650d407242e58c023b02167c81529e103ee333917501f50a8e5f386c905fd0a761688efe853318042ba4297868e2df2100c3470401065e26b819684a7134c64e42359d7e2c4a0d5cd63011900be77d802f0356388a0a7ce9513f104662aa898a81f7028414c40efa68602863339519014203ec07786c90cce54dc6b98ea7085a14cc6a3804308ee36cc28586c5034a0ccc5eb80831b4624044cb8a3881f7053c05040ef814203ec08c80ee829f1b2498f41198cce54dc08c86850aa23a9a08cd5370aee35cc1269433263503ee3628fc5046a45b2077c0a10d9203bc298866723ea03ec0d3850b034a0464342867d0d6615f208cc1a50cce15dca8f8dc681f71b2429a40ef8142199c36280ef002e046407d832d095626a207dc66707221b1400b92d7052e046414a8129065a43ac62892eb01b903be07786670d8a54dc08c832d1dea368c0c6822b0596547c07d41198cce0462077c6670d8a03bc196811985c235a42ba8361029a33044d340efa91604a452640a18cce03bc05085750d06155408c8dc7029e406a08cc6670af902863339537014235cc12740a18cce02842be40fb86d23f4a050c6670142030c0a0951f045604a46e38b2d18ea067c08080fb0d8a55349fd832d08922b4408c40a18cce04a46b986c5065a3144050866101ba33048c740ef8cce15d4a1c80ef0d8a111434186c910d103be34285510cfa1a0c41586672a6e1b241e494830d8a14140778361198221a2077c12904a603ba132cea51b2109263ff8faf14ea4e5c4669348848f1e742358b67091204343d586c718a2136c4928e7714ea3a4c39b81ef033e06440e691d32452028c1f1860f164108d675887fd1c89072e132855105c203949b1829c801f0a8c609800f0212305403e88070dbe04b460b865100be303c1518c130c36187c1674109a6a6003c63e805f181e042436381cb254217bc012820f81522ac492883508397017c60781090bde003c0128945147a1b1c60582a318262fcc60b84c9180e0c241728c0917622b541708c11286a15647cf4109801e2f7c0848329128a1b1c0e5410980be303c0078c17193a083c123824918fa0b841518b15182628f45ef86a9046a30341108eb326a630442ac8d270686185c5018f910d12543c08492e1156203b4704802c846b017c56f8c0e841f1b1c00782e117be302c2628c07203e23f45ef405f98fa0a8c609805f0c3a304411a83711819017e64e8c7d001e0b8417e8c150d4a305c1518235181a0c9c93288170dbe083c02f8c10841f154c107405f8546304c51e85c900bd0c9e00782e124390bf660b800f0546054c6094137826e0d6a11acc170546304c31185bd0ca21fac3e18b15063e28f20a9c33700f9003e0358c0f170a003c11c8a3c801f01ac607800f17be))))) (q (q (q (ReplayFast.packedGroup 6 0x2940f380a903c60ef20f3caf316862cb2052c44b289607f4052418180b205ee9048ccf0256012c015817b15e6079c93b417b838249da02cc447241243ec298804b00b20e7c0bd833119ea07e4770417b892639c472640598096016207fc259174a131c5cf40bf88ce13d202cc129017e393402582c721f6123419881f90916244c3418261044a016496a849280b3096449d404ba412016402593fc80b301e402c84fd066603fa02cc447089601e40fe90fb00f2012c22384490896124c29880350256411c1178cc500b235ea07fd2a100f243ec24580ff1681012e904849300f211240a989131cc2122c3418adb0095054e24586831c7e02a45b4814795b60a42098cdbf02de3b82045ca7d098e238201ac22f05a225dc01a81311e0101ee410934280f338fc90484931042512c9a1403d8d5e00f419940678d06246a01ec08b030205ec03d803d07b601e40338121a7fe054465f8b7280cf01e4249807b0966019c221815080f3124c03c84b3068e003c2608bb280f3124c29f8200807b0f6c089953308ee00ec9d5847908ce143c0228181092601ec0bd807900fa20043d5802d007a13d40c8827d156500f61e780cd048600f440d408b82420b240a390e70b6e06040bd8493162a130458b85c5079e01ec0248153038e05440e6808b10ee02a425c91470549054e22381530b8a2c5c260935282a74ff49a182a505c202320a3c5b702420b240a38079030606040bd844708121abc010849316461fd439b81cd0672054c19081a106ee36240168ed706162ca20a9c191081201f440087ab00760a0411a8c9d1786054c123846b1b062cbc27a42c9a7a2051e0a3892503021b242499466828f13843648b1a824316dc089812107be01f40a68b2107b612cc2878b270d061ffc7d793172366186c9bd8b1e82430f7c08980170d5616dca99814d00f201ec8f490ed2bce0eac2878d890d12158c1088d69007b0d4c734803c812b4c6c04a40b39d02008e1aa8ad1024e02cc0908355004604a49fe9343045608a464b95eb1a05008e09080b306aa0cdc09386af025245d430081471a9a22440114147800645d416491cb028e0d6a090c0b306aa049c18b81290712124c09080bf0fc90e261aa80b3024e04842d3437f96c610ac574431789160b96904868308e63e7c09440b382520c5c0938355066e1abc1728ad1065a049c1aa812918fe02cc760812300d6472c8118843028f27dc7f9846f028d0df68458f990d610d567af8126866f049c09483550bca0cdc2a9857b2046357c0358ad11eae4af21adc06b065e210a1aac12722ea04a219bc1270d5e03ea0ecc1d9020d0bde3468693172d049e035812705bf135c00741278366092c16f812700d643ec73c42df8366092ca25806b23e639e20d9c175036643ec035944b05bd06ce03584d718190426501803a816b0f5405a40818366064a01dc08100d600ec4a4833709be30a201dc03b0d8e30a4040806b16120bdc80784d102110bde01d86c71852020403584c51831075e268806a810300ec58481d701020bdc61685ef0d8e1da40128c29021213544a442f780760d6c6158081148230d43628c310c461a54676926506a60bda040c03b0d8a30c41ad8c2b186a2c245c4869928460df40548081185a188c2de80bb185e10f436d835306aa2ed41488fc72aa10206a118b0906fa02a401d81d706b630ac61a86c5186217bc52085d1017630bc2ac8ab126e6020499b437d80761b14618835b18560df42e88a4086fb00ec0eb86c518620d6c6158bf7186a508c87d8109071a08c461685ef0dd230bc2ac8deb05024dcc31f908d0bc10d6e01d801303af00ec0eb84fd1832042419b84bd1851075e19b8c2b163200ec0eb86c51861075e60c8c351852145434b8c35148208842e8874315fa30b40eb8c2e868b4ffc17e874f05250cde363803a856f0cf480492b1056e3cba193c2fd05250c0e26f806a83c302a46678cfd0cca0a4201dc1e1186600ec87d8c190d92131c61442f796324ffc9e241e1986600ec36493bd001d043e84480a0807700ec6178c35186230cc193803b866e30c4615835b007630cc08782c50b9a0c0c3588c35100e1f445c48a410e660bdc1a285590c363ec49498353176a41540f0435b986630ac2e68c330606494a1a2c1931859043e0878c2b066f2c24a1190891d79043e2b28021021e08545848ab1066e043c10a8b0915620c5a19bcc3300fa2004096833704422c6219bca1b14ba2634530410f963230cc03e87ff1f5e20043e1812d278a15b49ff8ab718690106020810d0786512c248893d0602102c08740f78aa6451c7cf83fb01ee1022184c28f05260384a198de085ef2e243998c2c807700ec61842a38b92059205fc561004e49dc05f81a884b30bd414141e182520d04070829306721fd20dac0bb29a9012e0259364821f045408781b482ef078421181771081081e17b826882ef1e2c0bb40d181a2189c30e8d5083bb350c46d8d4481a3283c6a54081aa3a0a42035c0810d8e2c441038be914720774068825917ca02045f88be30a26034487d8be10d8a01aa12ccbc927a643eca5a41dd81a20204237847117c21f8c12c85eb147201ae1c48be717da07740358bf10d2e2bf45f5949717920cdc9e9425981a211bc5f08be5010201ac012839083bb020410a85e706f903465f28bf101a2) (ReplayFast.packedGroup 6 0xb849cb95590a264d4ca3289da830f0b1403e88010f8607fc10a8b2101d604b45588807030e1b2459141878dbe4ee49cb4181964601f440386df10021f0c09680eb05c250cc1a183d5120e458c7d6801b1baa326c2a3856d042a0a3c15d939b13ce4e5a02ec07d0ffe3ebc0968fb5203a4dc430d805c828b141401d40eb81d61594357828481d7263c0a2880501d632d42678eae81d74ff443b94d901d600ea0a2d0fb196a131c69f40eba84205140c080eb211506062e6817b8d9251c20a2d3fd10ee0bfc69f83bd025a01f417093710a2607cc1a989db196a0cfc23386ab033e478c44f40eb90ee43ec10c8cb48083159402040df85ea3a0c1c682f50541010602082f505fe04a4364834716461a4c2ea86b1100e1f4459392930e66186c0c98b1e80830bd417f86c9177e1a4c2ea82f5049604a435888010f86049c0ce8baf10e62c0c7ce928b131a08841c2854d193a010433940db99d608e4537406785ee1ac201ec03d00d6019c05cd0fb032d024e7049134807b024c033814d21f600f40c380b9024a036c1d990ed1b0612cca1e847720fd036e04986af0042053403390fb007a061c05c812501b617ec5598125029a1aac17080df032a070413e40dfa7fe0d841f087fb0519036e87d810d00fa20043e1812d042a213c8e4820d1b124b34140961106be07fa05cc9850fe900f63578093025a43ec01e814d05ea12540ad8f93136e06340d7812512c641cc6ad85fb1d423b8c7a881d1028a036c389872903d214ec4598f7e80cf1abc01090fb029a024c1e785c50d56037c03380b9019a027c0a5406781261aac0a685c521f6037c1e7885d179e028c033853f2035019e09684671f6e019c0d68243038e4c0c08682151ce6327410d823481bf1fd4928884f035245440c3813f009220a47ad881b04fa3eaa05cc0c302a1024e04980b9029a037c2e2803b0d5601f49a1939721f60b849a994bb0a1e344c57583432685037e05c809302f6336c0c0815101be03ac148418181264d0a0bdd0fb01260a9c0bd892d09a627520bdc9ab09a626b205cc28301271abc05c812703de024c22486ca80bb017401d40938172049c0f781cf0252024c3428e7314060ada049c0b9024e04a40f781cf02f639cc5018617056e14cc340809282f702e46938128817302e4269900f001d02e680781ef181606040bd80b9075e135c03540b9830207bc8078c0b029a02e401d846b0332143c259419985c201f44ed8c40830307bc0f6815114f905ee0f78a7c82cf496401d4153870e01aa095d313007504260cf860f0c2e185403f85592ad502ce09d9360814b304c04a8fa505c208a46359452812b0b841398e3480f71b1422d40659eda3dac2788eca80b3082c57a404f80961b147478b1700f6307402c8c21184628fc02785d10fd64ee4613405980b20b4c5d98a0305022c5c03d8c1d184632d451f8e3d009e174415d806480f732d403d8e8f2112336203dce8f1842308c02c8bf5009601ec60d8cd9012a17d4052803b15aa309a052c3490ae9025666c805917ea308c610804b00d64e4c60f854f0b8e187464c90870076022e1f180c080b332d402c8c1d02463a3a02cca3f162e309c0258347069a0d3c0278bb3157a275c3f580a90d8e1b1460d8c230ba202ec02c8c2125ee0a443a182bb183e271c329407b8d8e012e58b8b5d184a01ec025944b128d01ee03d806b05be309203dcc250096251c747944b1d1e309403d8c1d01162c5c0078c27069a422c55e88010ffe1f0c4c68faf17ea0b1477e8109184101ee6138a3f1d522af458b8c25068e0d3c5d989d7021e422461181291d0e039460f404f8f86013c18f8c1e8097056c357804b29d501660218199184606d4610404b80b2012c60e405980b22c5c74783471766039460f8b1700fa1ffc7d7834d157a42240528c2080b301ec02c8c1c80f7056c35794eb00971abc025405982b602cc09486af081228fc0ad8331170e4a8404a8c1e80972c5c6128e8f02b601ec15382ff157a01f4096880100b23084025835f068e04345d982fd1ff20a4202ccc2500f60bfc03e88010f8604b402c9290814b2a94613407b984a01ec094813b184201f440087c300964a4203dc0a500f504261a29520814b3a3c1a68abd0c9a122c34186030601022e09685cd058e01ee3648c2280b3012c58b404f809e309402c85d10d8a308a02cc059183608841a38bb30f561f0c9488c212a4e15646118617184e4a2c1f18675069e4ae408489d680b3013c3638c24809f08841a38bb30f8615942ea9291069a308455e95270326308c6138d210c363ec439a8353057618ea025c221147d00d601a86c700b100d6025804f28960cac02c804b009e01ec1b290fb28961234249812b241214c436284fd0896411c0a9803502ce32542648ee880f705ec249404f891611cc249920900f60164249848b0cfe1a0cace804f08ea41ec314826103f2012c87d848d0d8a549404585ef06563f62045c23b06562b6c0de4059a1f6016405284470116029402c834a814b111ca2580592412012c87d853103c602940c041e3a41243ec2988ccf0096512c2468059254231fc2bd832f041226240f1839f18a23a7c7ba849d071d078e49e84e114f906061b28180814b02941cf4181866232f47b240a5858e299a02cd20900b2111c0c0844b00961244979868308ea)) (q (ReplayFast.packedGroup 6 0x11e455440018002546400b833303de397468040b182f604ec84588070dbe017405a93b9158d025e02e8097016202d65b0946a8163025c04a81230162017409d908b0ffe3ebc05a8ad7292902d605a812905ea00ec28f851d154e06c44268a9b05820af41a38136816b04ec84587ff1f5e1a349068aa6812f02543648096812b02ac01e8c4b012a04a403e88070dbe00f409d8c452772311a04ac6c9012902ce01e940a812b04a405a80950166174c03e82e10ffe3ebc0968111007623640d1835323e21c5a096c03d18950446401803d0a2607cc9ca94bb022243ec65683e71a19044666e83e7195102d601e8aa2816700f461b40ab807a05d204ac03d1ce501761ab80ab10e201748448095117102ae0ca8ae10155025602e8871022202cc05a813b0142422c52588070dbe1944088887100ba02cc05a80a1149604b401f861f14d24a8404a8022816701740888871015600ec2898147014202cc01f84dd254201aa0a3c03b0a264af430d8cc326c104b626980aa822302ac269805d0292389443880ab0a721abc0a3899d142e0ef406485f30076292c289812d275e01ac0888a1e828f01740a48871015614e435781470b4a0ef406486f70076292c8ba85130bd24ebc50540c9834603220a3c06b025b1374055410b8c8600ea055c1b9133e00f45228a430d92292c055835710e2422403e88070dbe04b452793b9149103ae1158229024637bc45e89bc81930fb489240af8dee1b2a055c12900ba0d5c50a8871069e42244cf405d948a00f602e803d01561a0c23984711f3e02bc096807d10021f0c02e80c90fea08540cb40c98192085405580eb007a19fc02e84710d0e0c0474b80af025a11bc341828f052603240518c771eaa0b8c63586c90cd2198c298810b16421194542410b815e02ac096846704420bb45238d7f14910326055803d00ba0c04057807d10021f0c09681ff06be043424940af807a02ac02e82e4815b0a3c08582928157122c01e40679c821a22020c471296900f601e82ff0d920b0c0a38067007a092c094805d180a422c40087ab0082280c182803b09720adc1f181632312146c343850f09622fd2020c06700ba00f45c180411475019e01e80c9007a0bfc36482c3007a04a4055838d060a0f8c03388010f2e103a055c03d04960bfc2b281270d5e02b40a3838d098222d405784db068e012c17b86b1100215ac0868e93124a35240f780ab0e6d051e01e80c8815b00f405680c8815f0bfc36482c2815b00f412582ff071a22d426086c90aca049c3578bc31cea3a4c34685cd0d62136c400893d131a15ac0f78b07021a071c6a480aba05a283201ec05d01d61594096807d10021f0c3ce80ad001e02bc0558147047e130464984db05e208543fa8327127a00f458341478156003c0a3818100ba08d20c0c07d0ffe3ebc40087ab0f8604b402e82e127fe0d0c1a981911f6a18b430d861507c6474c01d8a0325561fd2055c05d015a01f400780ab100608d41708bff1802051c34682ce815701f440087c3025a0c3433780aa828f02b4007805d0aca136c776803d12ad02be05686af001e01742b284c109b6012c01e9170815701f4400812d071a263405540ad8d9204b403e88010f8602b410a805d001e324c096807d10021f0c94887ff1f5e03ac559893f03020d145ff40ad8d9203ac02e87f500fa200c559833505c20c9c0c080ad16362c840a380af295e00ea0a3cb372ab252dc01d40ad8d1a01f40078bc1028e43c42a580ac8303003c0a38c04815b0ae45fc8bff015a2eba0a3c07d100204b44c693a080bb017416286af014f50cc21f84510d950176053818100d60174162807d100204b40c38199068e2f3487d814717960e2c63c419980ba0d3c162807d100203ac09687c325220854558818100d64b1c0c38199139643ec4e64199868e01720c3c2c500fa20040c0806b097e061c053805d0f8604b40cc810d1d720d1c8fe8bca83330664162807d1002029c02e87c3025a03ac1af8347028e3bf469c4199869e01720c3c05d068e0174162807d100204b40c3810d06be08840cc90fb146206a40c3810d058a0174096807d1002152c1af803b0ffe1a44236819c83530174162807d100204b40c3810d06be08840538a34830f01740c382210332029c2488a350a96017411090fb1462119c02e82c500fa1ffc348819d85da1b620c3c0eb058a04b403e880100ba029c0cc819d0f86061a0cec0a9033a4bcc579419d815204341af821505250666162807d1002060403584d7014e01743e1812d01d62f2c77e934a814f0174162807d100204b40758565033208541af810d24a2029c0ce80eb2866239c8b1419d8aca03ac02e8199058a04b403e8801042a029c928835f021a2dc49a140a7873a4b040538232833303ac55880eb03320c249a141998cda0a3c0754197a5224d220c3d291137d06063578449088e1b2a0a3c2211469017616281470302061c58d939700ba0d4c9ff934283031b240a38187058a06049a14147830e0b1403e88010f8604b407580a9032e1b243f98547028d065e0c382c50d5e2c6c0cb805d0d960d4c9ff825303c203aa0cbcb1b01d6061c35784d30d9607845a54187858a2c84075812d030e2c8c73d8b26832b43ec0894187830e0b1403e88010f8607fc10a80eb156206540219342832b2c6c03e803b2686) (q (ReplayFast.packedGroup 6 0x3cb202fc0112562012c0a0829320121a1419d86171e6203ec82d40118166017c008828f064e538a02fc011051e0a4c04782cb059a012c04d80a10002017c01d9165032203ac05583e70645017ea718e690166069c060401180961b241a98011208a0254a9381110002152410a86950156017c1c6856f01661f045018faf01721b02008c0a1016600440d1900107da08ca008c04b042a026c0508001007600440c880eb015603be2358f3a802302cc008834301de028c52f410585d2518a077c0a105ce08ca025c5d301650046053801105960b3407f80cd05760d4c3648809021e0004077804b00d2175c222806a81df0c6421486148097043c000809b008202540578069001e12f41108207009625b411b8111199a18e4a0e401181fe0a4407783610d920044059809f1a3207f40c18cc1085608b403540ef865a004636480ed03fa07ec00880ef108e05f40828cc108a241f489884b309262192082c10f020903be36480ed03f6004408780ef020b0504147807f037e461a077c6c919821144076913101cb210c035401180220d9c159866700db368c03440118d9203b40fd88d306ce324415992b5051e42e482f8a6307b6004408840438166010687d804101fe010c298882b2a9d019e0d0803a808303fc87d80670236026c07780010a9602540538097009e0b74020803b01ca4172020d0fb0081019e33380ff01de026c000854b024e43ec1708041007653a4069853108da01b404a80ab01ca044c34b84f3231a044430d82ef0d52221472f906500cd01b6082806d0f621a5c40c921d0d81049e87d804a81df17cc077400180023122092c00112a9046e000826e8227000413c410580020412088c00118a103fe00093c681ef00046e740eb80023052072c0011955034e000839e81a3000439640c98002533205cc001250502d6000940c816700049ce40b18002341a057c001187d02b60008c5a8157000460140a780022c9204dc00118ad025e0008b94812b000462f4089800232ea03ec00119ed01b60008b7a80d30004526403d800233ca00ecb0f0075006606881dc801311c401d40018002007400480190111002601e80091ce5007643b80098112000400e8009081201a484480c9088e03da034c6af000202bc004405d849e1d4c5af4009816601a404480010012110495a828f00fe280c15240098d5e002401e85fb00d2039c02e832d18864a9c5c640698112000403486c900da0bf4a19814a80db1abc1428069800200f4044807d10021eac05982e114060bf41a1803b28660a440c8819f270a351c31a8d2718c2185434191e307c6474c27b8ce30043144c605401d811206bc004800100ba00f4357806b0bbe02542ff812700fa201c39e801d04f6280c19382fd2866085442782911a6a0aec134826d00da01a49c286c90ba642540108f9f0d064aea010c605212a299c7a386f51c6d007604b8001003a157c3418089012a049c35780210d9201f440087ab05c2002401e86151a6a0d0c1f1819103463b5495d803b14ce13da04bc095024e0b8430d833d06a6025a00ec0890002025409386af00420b8400480a7003a006c75380ab0c3618dc31a809702a20d4c04d80d310a6049458540ab8c260002053c0010c2602240008095024e1abc01086c9045e0b8400485ff00ba01ac2ef803d0c3618d40a8809706a6530c5968ff717a2299c9b080d71e21025e01e8fb51895025600480010d5e154ca968298811302ac000904500024ff400480892685020656282bf189d002600095270012025a011c5592b3100260008023012a064c31f80a70102549c004803d03660c244d192510d0e1a044f9844711ce03fa053c001012a1564a9380ad007a00244278f9f140605d2040c001012a064c30d85590c2e349ca938009007a008c0d986a70766029c0408dab0b460ba414485bb057602b44f9884f05b23e7c8fc814f28be27f2056c0ad0001029e004803d0366111c000952727a1008e01182e10129025e00482128047002401180010ab21aa404a80818d12349c30b80812a1d025601e80091ce502062818616804700f435780a71ce50026000855900120394011808117a24b347cf40818012039400092a10ab21a1c17080811b120ed4a99806b09c624f2040c2e126c621da011c0010046113c4f740238012039495080b900d5002602e92a100d6177c000808127f21564357832d0046002456d8da280474a84011806b27f2000402e85df09ae0df4403873d0d5e0cb404a8215257a165c639826d1ffe008c03584d706e2000204ac30706a9022e013801b00522452000c08b0d5e000404a809718e2028453e85f304a5025e0458001012a03bc638408ba7a2000604b808b00020254052c123272d022e00080950252025c04581cb1785022e052812900021b2403e88010fb2316462e8c53256e4e5c0458bc2814b04a404a80010d9202940728c05007601f440087d918ba314ca3e8c58814b02540a48097045608a40009397000202543578bc305c2072c680811b023e0db204bc0012841005e825806a800302c4000934302520254000813b21160b840e582488003025436480b10252000403580171cea135c052401782763234094813b2116201c36f8b21068e288462681cb1779000605880950252025c0a486af022608ac11480eb000215cc9ec8dc71f36) (ReplayFast.packedGroup 6 0x15c00041a5836e0002009c0130001068e56f8000834308f4000419f99a600020cec3b7000106663988000804b00940004197a71e00020cad3870001061e90a800083033f64000417d865200020bbc6b5000105c6352800082db1a8c00041678d4200020b1c5ef000105562fa800082531ae4000412180020ca40bf811f29c637a40168ddf1c16048400686470252044a0a9c09d05a1053e0c88fa101a5052e5918b1f04622c720a0c0d3068104ee14380d2825b1adc0004127811a2c6a092cc6b01cd04860158b2c8237000436281070539023e08d8983011e264208dc14f0606342208bc94f11ea252a07bc11701ed0456069833f0d0e0482025c0dd00950406094847b020212ea088c251000d02de2c98239016d021e0438b1a80e700dc039410f95e2116a084c00104a24b9c341938281ff0a4caa8828f0682198c19c40fb80020d1c5db8a430d464e3c00985ef186e30e411090711c660d4c11b8239266a2e2a07bc1f9064a390a078d393000103ae007804f097a290a068c24f004e0562066cea309363e02064c007262a126c6cd40b5983e2e746828d09106629c2059ccb704722e62005c00b1db902c63a18b92815f1aec7a740ad9afa36f403780ab893a307a053c03f152a2a4204ec6c50001026e32081712c85025e47f85c3145d02561688f0303b23c4203dc00109fa01ea046c6c7000102268fa801d27620482000c001016501f62878513021501a6234816c80cb0aa471e405386fe116a025cc1f0a36342a00ec01d02410106020833d05d255444dd8435068227bcacb8fc7022626c2020c33d05d20d044dd809d2b2e03ec6ae403d804e565c8004001800203fa00ed46f00750056289808c802310d44134001816a0044364801d033e0104000809b002a0d8417e814a802b538c871804a80030074020835301a6064400a8001007a538c95a805300ca43ec08d80ab07ce025430f920d20622962032c54b00d1014e00886c9015900f600e80410022034c364836100ca43ec21f807d007a11ac029407d80ca43ec00a80010a960074069819100d301f430f80ab07ce527c0754065809e01041a9801d01a60644920809480830104a65833c8083010419e4053802a00042a5801d01a6064400886c900d2182421f80aa8083007406981270022007406981910d9201043d68053013604241f191d3001d014e3f687ad1f7202ac95a82bb015a01a432a4041802a029c170800100a6026c2a5804080a71f143ac8011002a029c16d801d0d920004029821505e6043407580ad022a4d04092811103de25944f7405386720a4a020c0950fc2025a00ec3410022010400e85431bd100760088041003a1504252401d80221b2402085ad2b8e007413e916106864ac41b486810d0a04ec1598aaf019a026a020d339091600440b3804101d60054000838d015501068b08011008207bc0f8801d06864ac419886851bb2184c09680648083004436481c9013e4584958845f038e0434252933906a60d0c63a868105d2381408d8015003a000406480410686318416d80a70c36025435f88130eae1e743fb82f30ace54f40754041803a032408d80110d920054000809b0a960d0c16d87f7102602b49068094803b0d0402085ad003a0252020c177002100761a9809b01a60d0c34386810d0a0b8409083e327d20074871942f056616e408840118082034c00840418082004602980110681014e056864d0d9501063658191028202ac0088095002a000405780530136152c04487ad067a029c02082e101d60e0c04b40538a260044a9389bb2aa24ffc08883e30c36014c9da91e481130f9c8f293d724520aac058407d811201f407b815480ff041432886590c360aec025c07f18c1005600a810f2112026c091804b01a101a6056861f0129012e05580ad012a01a4431804f2542012c0b190fb02a603aa068c015021e422404d8123019b044406880ab0a9e0254279805f02f900761a192170681005608790890136034c00e850f0d9603c42a184a50392027c0668343068209f434386812b8e0acc09083e3002a0444a03809480430f9c02f8021280d05f6007817ba1f6013a093c46b01d500760698127003a00ec341837b1b8e15ea093c0d3024d0506362801113e202a40a0954f10563b5466a8de882ef034c0b3c5451bd1058ea4c879b27710556235903e80e30f0c0384077878601da0a8c3c3074501ae1eb806a829f133403541498bba01aa0a3c5cf00d504ee2768536826f13b4299412d89da1012094c4ed035900ee283803a824f142401d41218a1600ea089c3f9007503ee1ff803a81e314a401d40d3834600ea063c4770075030602d817681731a7480540a18ea60acc078408f898a01aa046c65120062c043f5406da41200ea02fc54f0d2a05541f3846b0fb6527c9c8942e809716ec2e48d730221010636480408087143c2898166802f445400b40118022012c36480428097004487d86c90096549c088805f05c20d0c046819100021524036829105260b346a39279042a048423e83190abe185467483e307fa00ec06984f71e661eb42dd933280db0044025805f05c20d0c1b082fd1e5a3d6c145804d011e06941b1862118c20824063865b00d9023e008804b00be0bf479682e1011a0d84a1d405f8d92004402592b1225e024402f808f14061e24182408fa7f6)))) (q (q (ReplayFast.packedGroup 6 0x10c0cb809d0182058c04590730279030693981248117015c072405b8086065c156805b018250cc43b40578086065c02b814d0626129c18d813480af065c021859f0116090404e895f1f1e02840d082ad00ae030603281550195015e02181970b3e02744af8f8f00ad028615980a1061e40941b380c7024a0d0c0009596817f28bc7b34071844a06344804043832e03041ef80c1033e0664021809d01b6038c4718007109e02fc07d80f700e202ce6218239171901c687d8199032e16ec01c80b300e21d0c58f8743042a29d4749800f171e4ad434c8bfd15fa263462687eb00fd03de5c98239189d02fe060819f0086038c471925101b6023404e90fb2486044405f80f70152523c0e640bf8182067c05f894d033e023461b819f21f6135460640bf8086038c47190fb0182067c92892430332065c05f80388223010c07188e321f603040cf9251248606640cb809d011a00e408d8111017f02fc05990fd00e209c43a1894e8237046c6958cdf09aa265208dcc1312a613540438b1b01e632c205fc0e3018206640cb8039022202cc03887430086038c47190fb0182067c9289243042a036c0cc81970b7602340b6803914ea3a4c68b933501a606441a990e5017e0a22059c08d016600e2088c19f011a43ec6068c37033e16ec03884d52b82264a07dd01f029a0b546c440e381820664523809d1496036c060819f008600e4522828f042a3aaa06dc0c1033e010c07140c180860274046805b01b60304071c22f06f1036e046809d01ca10ac067cd6d08c5032e046809d0183068c08780e480b7065c046809d2b01015e0468c708087023404e8d4101960304021805b000e08e40cf8199013a023487d8039188e2e4c0078b23063e022c02b87c125fe03dc6478e750f52053a065c0c1013a030e0468c3c8183010c02d82bb032e023401c921b0fd23ebc9c58071016703ec58d40718a1e144c06383d90329010e02d82bb032e16ec04e808d0072292c31186530fd23ebc4388e6d1486010c9c5405b8332291c0cf8199188602740cc8c4f03322c7c0cc808d0072088474980fb21f6003c04e956b032e16ec01c84d5129e015ca719551235e313201cca4f00b601c404e81991ff60b4401c80b3000e314c04690fb188208e45cb805712ae135460b40b3953257f202bd4752916425a01cc071013a016c0cc956b1ff6293c02b8129011a19fc0b89327000e02cc06e8239035a2e8c5d384bd007102ce69b8c1f175212f424580da80af01c40cc8c53013a3174038809d011a16ec02d82bb149e03040598b1b16aa12f402b8b4a818302340388155013a34bc68884bd19c6015e01a805681670884a55934080b7016c0c0816300e302340de90fb1882075c60b405b98a601c4094867d0aea01c40948171149e016c073800704722e5a038c0c107be03040aa805b013a293c059800700e2238c928808d00ae00d495a91511b1a063cab682648183027403880cb0186023423140b3813a01c406580c3011a118c0aa806500b501c60388c85049a0944939821102e20234094809d03723e3c0838f531dfe035c0aa81bd188243ec0eb89ce80e3293c003823900e204a40b88b9680e301c41ef92d720be0a54a104073811a06f2038c071013a1922038ca4f1b4601bc04e808d07b2043a037c00700de01d202bca4f1b32116c66881990c92015c02d8c85000e01c41ec83df00ea314c037c06f0b0e4c2a01bc45b0332366498f800b000a3f441b9858707c600dc24c8c1e80e3366422d819919a2293c02b805b190a001c3248129032e368cad9867f02e203a41138049046602cc0d8800501ba33f41f38d5480b708bc06b811a80b3307c0fb84bd139d00de0de8199013a4c7c6688f4f0c923e0401b8007151a00c47bf80d907be36fa01bcf811e9e321493981690c2a041c7848b45007e087402c4031951a161c7bf815107be1e2c6df8f6d0dd6096c03940058016016c0de8199013a00dc060931f19a23dec0028ddb108a3f4414f80cf01d203b471581311b7e038c01880710dc21d040b5818903a23d9474f836706d20c547a08335117e001a002cf811ef620dc00240e39dc2249c76f40c19e9a249c7a74037801606f40cc809d0932307c0128f4d19a210a4324897b1ea63b6429d8d050c463422012c1bd0332002c24c8c1f013a3ff40cc809d19a21924642800701ba329414d858707be370c03a8f7101b2292c52780c10e99002e0de8199013a3d2c98f8cd11eea19247bc8fd1053e002c7b988451bb638a406780e901da3f546de8edd006207540b780710dca0582005c09d033233443248f79263e3dd4071853b1dba523c0058f77004a2a34088400b813a4c7c7ba819901c633443248f79053e3f441ef80371faa36f47b480d90016146428b8cae81c702745fc83e319a219247bc829f006e04a47bb867d0c9e18446644037883e0f7c7ea8dbd1ed203642068e2901c6002c0ea81db1dba050c766400b806e05ac00586e1291e056c03841bd813a116c04e81bd25ae03a467241bd813a014c07241b9863a0ad410880048057093c128802b1a9d043e2159203021d06de80b9206836b3de435d8f6283673d9c0668c948363334498f8ddb028906960cb81a5192a12f474141af85d62c9a05ac3651dd20dac05a41ada1f638fc1e041a989aa003a0d3c09d1bc10006a68800080af) (q (ReplayFast.packedGroup 6 0x1c98f809d00360114002838100323d3a013c01f005e009424c849d025205c4022825101a2405c74f4025825205c4340809d008a00140178039004a00640138251049e1d4c01595630d9e405c1d381b51f0e025c7bb4027804a001400380271eee09741ab40278036011400282271b460d5a012c12902e219f404e801b008a00bc0128038803f04a40b8867d013a006c0228005005e00e460f8ffd1ea2007c012cf4b2aee00ac113809b0c22368c01f8f52803f006c02285850b02001cab18f52803700140a940198102291a005c005045e0b4401780551ffa3bfa002c005085e001402d843d001602740028ffb005e023402180070032009401b8f52803310ac002400b800a10ac002800b085a3e02005c05b000a10f404e802f011a010c01b8006800b001402d819902e20274017808d0252010c003801b00320f64005938524e20abc01a80bd15b6007c98a80591f01007e0028171013a002c0179385055e04a402d83d9003200e401481b4801700140b8812900b6007c1ec80190036066404e8043000e02340178039004e00c47bc8f4b001636f435d825b08963d8c7348870806300bc0028043000e016c0cc81710252007c1ec8019013a006c01380298932013a013cf751f0236fc7b68f4f06de3f4406c8030803f001402d81710091006602d8199013a55ac00c401b811a00bc29a4019800a05c4094805b02aa066404e804322464d3c1444005808600bc003805b013a001400c921f003e006c20d8ffb02ae45640ac815b02060cfc0138a2f1b723b247a48e5105360364019818503b610b47b2402791c6368c0aa9250803700bc00c8157003e0064002809d0086001c022827b005e012c032956b02b200a41e0801b004e28bc0458f3d2abe18143f34027800e3c1403195ba803700bc022801900b60274032815900520f0400d8027000a48447e4958b2ad6012c00f921f008608cc01e815500750196025815b003e0064002805b0086001c022827b005e01944718da302aa49440ac4065813a28bc6dc8f491e7a0a6c06c820500ee1b843a082750c0a1904045404b803e00bc00c921f11ee0cfa00fc02f0032487c188834306c90066002805b013a01140218019256244bc89182d7003e01c4025818b00ca07ec0e1829080cb07bc736404b80e202340fe401f800e00bc03283c100de02b460f825b1ad50066002809d0086001c022802f003255ac04681b7003e401c038822529e6099429d894a803f00bc022801900b6027404681b70c82026cab5861b000a010c003803903160634086804b016a007c6d188e301ea1ab40aa821505d623fc64a835f102622da025d0930522070c6c6401f831a062c0ad919d145e36e474d8f491d923d8c7b2829b01b2207200cc08d003200bc022804b0782007c01481ad2aee001404e803900e614d47b0807524222024aa7927080eb00e40998e57090e003a039c02f0032011402583c1035a001402d804301d601966d188e302aa213a025c42b0033001402d809d0086001c022802f00ca01ccaa8801900ea012c05640758122031400c8043008a016c0398005005e10cc0469077022a001c01781fb242201c403a82648123023400c8043008a016c0399551000e0194002809d005e02b429a804a80eb01bc0f2404b8072012c03a825b015d0066021804500b601ccaa88007000a027401780391ff60cf4340808d0a6a02b4025812904ae055407e828b0031012e0178039007e03340274019813a3fec0218007008a00bc01c87d3067a1a1c34082e7011a329c13b85350466566c72b82d501d60d4405b400580b602740228043000a55aca71801900960244039833d0d020b9c0948ca702aa354a048c045044d01ce04e8007005e00e40328c952b7628bc06e80c90472055428780b111fd01960178e9b2abe02ac7b1404b80320014a71802f1ab2487c8418159038a1f4c9a14019800a016c04e8ffb29c641cc022956b008600bc01e80192b16487c0ac834100520f041ef803b805e00e406e8c1f2b764db401d401980b60014145819d003201261ef812880330014145809d008a55aca71803920e600f407e802f0d0219f419e86130366022c00c8221168900f6017808d202d001602d83df000a010c0178129011a56cc33f848b01d5001602d809d008a010c017804900ca04a4046867f0d0219f411380e90916560c8238291000a4ad4422843d0c2e00f429a864106ca06940a2804b1ec900f619e803d01220512002c02f011a00141f181290cfa1a0404e8045008600e430b89b10c82037460f807306860cf40c8943701a501ce0c3812880cb0f7c02dc02f00e50116046818102c600bc0de40438086016c02281a300c90116021804500b64c6c147408b807200fc05f406584d60a3a02dc2ad034d0116021809d008a3fec54c404582e204a4046802f00ca05540de4043813a0a447fd8630805f02740218045005e039c0d1805780ca3fec54c8262805f010c0228197011a0274168805726b2075c02d80a1011600bc56040a18b3e043a045d2d701c9016e09f81f501c9015e02280430332093c3a98b5f10ed0116021809d011a43ec0cb816d0072015c022805b011603040cc819f03720d74939824d0d061a1c0638f8f01424ffc53e91ef1f1a040428994a101fa345c4d08e528183015c0cb808d013a5604072408b80b6) (ReplayFast.packedGroup 6 0x476c99485770c824d2402e8a750d0a187c2e48f830405006e00b8051003200ac00d8e7306ca476c99485770c82399c74981190c3e172408f8f8b1e26399417881ae8037014400d805b0b92023461c9329186d016e0288019002e00ac0468c371716476c9948577187630e434281648037102c29c806108b6005c00c805100b614e4015801b00ae00e462180b30086018e79b8cd10c91006e004801a80c3002400b805100b6003c01581490b92310c02b8039007d016e004800f097a004c0274051803239b41ab887100a229148ed8123011a292451d8a4315aa034c0444051801200640078051148e08c402d838d1475014600480170aca39b41ab802b011a01840a3805700a2021407540618012285400788711cda0d5c00c805b14760e344c687eb0dd201fc524405b86ae2ac4736403d8c36187c6f64039802e02141d98e388063331454d80611e05004e00981d68053005c0158007101236340188b3880332c9c004800f18ba023401c801905ba293c01e8c53000e016c03185d1005231049bf8bc300d63b4455880090ba202640348c0480d700240468a4f00c62f0c9bf8c4100721744014803d18a6001c00c82dd00ca02646028eeb00d304bc7ce810d0fd604ac03f853b22163162032c017109e00ac05489d9008e0b5c14840638072312a02dca4f0072016a01ec0390032293c2e48029007a016e1108c4a807b293c11c85c9007a1cec3b1826901720aec1a9863b178500f63e19341189500a60838028807302340048c410072004c00784bd184d00e6a0f80a508b5006600b802b172d005e00b805b006a00f44a9893d12ae24dc48082e10356254430f808d129600640278d73002600e44a786410292020c79b820304b6374a00cc0090031016e01a8eae807b00d4757800900b600f4046820e80b7002401a805b007a2494480800f12ae25344a185d1131a1fac49e8eaf277201fc4a8405b806a254a01ec035124a0d3c4768035801200d4046803d001d014e004800e806b002401a808d03522c6a01fc4bd009d00d6046803480774d0c12f8bbd04fe2ee201ac009001e135469f8009001e00fc5c58347176e290c61e803502b64d6c01d8c3701e617445fc80bb015230ec1488327043e3fe201dc00926b6003c09184c3009e004c22d40358012023400784d5188100a606b85f0804f11ac0a0401785ea009a004c00900f2009a004d0fb009e00ec0158035011a43ec0478493005600ec01a8a73001a482c04690fb0916002400b9077045e3314006809d0a3602540358d9e802f0274046803b006a38fc0158a73001a482c01490fb0d0611d400b805328b216bc0cd95cd0e4639ac016403b80b600ec04e90fb1845016e02d809d007602342648c3c80b700ec17a809d009500ee031817b011a00ec2648a428077016c2e8817b00761a5c031808d09922c6c11091af187601b428d81bb2006271c61c403b80c605ec046803a80c700ac4ab805b005624042e881d302f6023434b894b022e14548018afd0c36064c4a8405b80b643ec60e802b129a02342648c3680b7023403d4059813a016414b8af880b3186c5c9861f155a2e44024ccfd0092554202ac5130225012e5c9802b12a5010e31180430056023404e8953187a012c87d84c9009d012e0468c3d005606a44a940438086188c04e8b928087010c311809d1645012616b8e3c8087189c311861b0096010c2c1834d0092189c311861b00b21d8c409869505ba0bec09c82f52022143c02d804f02da015423384b480ab1a5402a906e80b70b740ef405980921f0c0218583069a189c311861b05ea484c02ac215013a315456480451ce9010e024854905ba189c311861b0086012c34a82f90ec61d9c3fb87d108ce162c1cd8055092e013a02ac1950a1e4162021c0490c46170c021404b813a0d4c62a955101a901261a686270c46186c2bf8049013a31545648375279d012617a8c47188a2b0c73995510c264ac4341867d1a8e0a22022c28f29c65542021c09d149500fe17a815b004d00f626a80868077132462040058242001201cc173000900de89d8004806705e4002403183060012015c17d000900a60bb8004801b04b40024007800a04b40469019000a00ac0b3809d214605fc0bc802928aa00c47fd82d71f92432c00682b10d0a156c2d9833d011a29f404e801b0766001a018c02b013a00a401880f100ad00c600290a302fe00ac0b3809d02f200c40df80a312de02a404685b10b6a10e44bd4031852200aa017c1670ab235d2015c08d00562014a47402b98fa00ac01784d51d5d00be0468d3e80570234076802b1b1a21dc4f783bc805700140c1802b07c20ec478c402b8052059c046809d27460954217842b021216ca014c005011a05f4a47402786560012012c9b5001e274c4ee899f003e009200ec01d269100964ee838d133e29d400e89e124ae1f0c3f5809d270217449dc401f85ba1a642e1831f0a9208e403487c1009e05b40af401d800a4d0c9fe817d013a064c4d193810c3605742e882bb1f2d006e0278019897a003a005c0d30039001e39780ce800b023402d809d00360114002802f000e05541ec83df045e00640dc8357001603e400f80251e0e126498f8f08804b1bec111401f808a001401c86231ced0066002805b000e055411783df00360de2003c02f003e00941cd8499004e))) (q (ReplayFast.packedGroup 6 0x3c5158a2d14521a5400a400f80121a6400780151485004600080051cda000c00895370456547c00f4011800a0d5a003c0050006001c1ba8356800f000c0008017005608bc9288012800b000c0008017005600141179251000e0044009c0492ad60a440ae804d067a248c30740118012004400b802b0002001c98d8005109e000c046801d0032002c320801314ea003c5c78c390d320052009c0090056172434a8f370472003c5c5801526dd00460038001002e0014117800300160064015861b0086187c0248c4c800f00240018001002e0014117884f011a002c10a80190056001c00780110c36187c0c98c3b188a4d242e8802100ca034c0c88027008a3e82008c009011a007400082150032002c009800f05ba1a640038003000a08bc427801b186e17449ae802100ca034c0c88bf908d603bc1c6903518763e542a380110c2d006e004801d0002085400c800b0026003c34c8017000a213c001801502ea17441a780250036143c28a8513009e042c8d79348803700240098001000a00640058003109e1a64007801502ea174480140158042034c0c88513276a3e82009c01700560064002805900060004427808d003a002c10a8b8d171617449b78021002a034a002c0f10012000c046801d0032002c0028013069a20cc0078ac518720dd4626834f13be006c0918bfd15aa0222009c023000a006400585c90e99001600b802b06a6001455680170056000c00e800104560d3c00989c28047005c0158b8e800b0d4c001801d00020d340028ac504560d3c4ef8013aa3e011a002c009001e005c01580012636000c046801d0032002c2e4804304723cdc320956b06ea3c6ca128013097a3ff2001c08d003a00640058001002e00ac1b28347139258244388a7d16fa008c001812301e24c6cadd85c9008608e40314003802e0064000800b003a00ac1b2808d042a29f4011834716fa21c447f8003042e56ea001c009002e21c40058019000200740158365011a29f401188ff0ba20d1c5be8359193a0d3401a800700060a8406f80f30082207c7754003800e005c000884f24a200741a38871030e58244e48019001602a44ec803b16d6000c6ef95cd0522001430b402380120d1c0158b7d10e232740c39609139220cc5dd800701e22ee42e88023005237a2011cbb9175e0e347c2401d824e002c00c80170056008c7368af90d3200740178a75007a03c40ba85d10db5007601683530032005c015802315f21a64736800b000208540ba85d1003a4d0c8d7934913ce26ec02a9002803b002400b80231cda002c0ba85d100324d4c0008215127e0e348d7801d029500b601183530002547c9fe822b165a4d0a011c5390002008c117917518e1008e29c800b0002006400b802b004621c41b281af005e3a4c003802d1bd236646689337038e00dc133402f90662be2016c00701e2005c0158023035e061c1b288710016000473985d1005304747c484ff0125008e00c800b002e00ac02980230322034c7d085130f6220649c58b1f007a1af434c8af8804700040f58021a0020fb400fc1050059002e0058b228037064409d400b8012304c0618017000251c40058565109e00ac29c803f02da006c00f8ffb05ae4e0473a8047067a05047048687026e00cc25a401fa8e24e0400f92b51801007e73a93810032005c5259471001600ac2b2803f00ae05b4000884f24a2007c62780071c12011c8718e0a803700d40254013802608ba005c0350096002c9c08c470012005c015800101e24c6c1158a4b003239d48448c01189e190462a804304723cdc485801b00be304a00dc0670111002e00d938080030004a3893810046002c00dc123188d002e004802300024e04a388e750036006462393290aee023462a8c01189e1a0c2aa80430042002a011c00900024e04a388e750036005c5258c13003200ac01182211726315434c82dd0a962ac4600801f01e644b4627810d0f82001c5ea812a80470004591401b802e00ac14782d701fd000600480510032005c015800f003615942e8802905a221dc9fe8031069a0004017808d1a7e12f40eb804f00fa1d0c5628023048a00e2017c0090aca33141a6800f15720e34787402980522ac400480290036003c0288019002e00ac017802700b640f4733405b8036005c015801900a200a4017802700b60b5c147405b8012003c1c685d102820d042358191207e02345908c3b0442144c27a8045a90a324a013c0090ba2003c589823517062ffc11093890d320b742a587c7155619ec1a98026805f005c015802f046a011414782b11bc500be004802900a2006c2e8800f071a00bc14740418ba206bc1108414805f0a4c00b802b05ae03fc7fd8019013e2a646f0802f05623a4c0218f948053002400d800f00a2006400b802b268600a449f805b26920a4c14782d70081016e2e8861f12721f0c3f5897080534d0c028801b0ba2006400b802b011a03840149349152e205c02d805d044246ba02ec6412692006400b802b15f22c6ca398e6f009e143c28980c7281229e202dc61f00563bcc7898e9915f22c6c29d94728037016c00d806100ba15f40ba40619ce6097c11a405d80b6006c0288019002e00ac02e8ab117f501768ed9329024615dc5ff8bfd17061a14151405ba81621dc9fe91db0001006e0288019002e00ac00d81752686) (q (ReplayFast.packedGroup 1 0xc04680190016000400480f1109e003c30d861f03262922004c017000a00ac513400780120014001808d0032000400b802b000e029c7368011109e) (ReplayFast.packedGroup 0 0x9d001a00147368007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37046 : (runProg 6 (evenMask 217) (s37046,get4 s37046 0) p37046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h69 h79 h84 h85 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s37046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),(R (R Z5605 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2717 u84 84),Z6930,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4430 u32 32) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z5177 u84 84) u127 127),Z1079,Z1079⟩,⟨Z2136,Z5680,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R (R Z5326 u90 90) u127 127),Z1370,Z1370⟩,⟨Z2336,Z5797,Z2336,Z2336⟩,⟨Z3390,Z7519,Z3390,Z3390⟩⟩,⟨⟨Z586,Z4874,Z586,Z586⟩,⟨Z1714,(R (R Z5431 u32 32) u96 96),Z1714,Z1714⟩,⟨Z2619,Z6757,Z2619,Z2619⟩,⟨Z3642,(R Z7767 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3998 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R (R Z5085 u84 84) u90 90),Z879,Z879⟩,⟨(R u7 Z1993 7),(R (R Z5621 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,(R Z6981 u85 85),Z2828,Z2828⟩⟩,⟨⟨Z289,(R (R (R Z4467 u32 32) u96 96) u127 127),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5201 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5704 u127 127),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z7255 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z470,(R Z4783 u127 127),Z470,Z470⟩,⟨Z1390,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1390,Z1390⟩,⟨Z2423,Z5817,Z2423,Z2423⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z632,(R Z4915 u84 84),Z632,Z632⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨Z2651,Z6804,Z2651,Z2651⟩,⟨Z3725,Z7841,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4150 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R (R Z5119 u32 32) u84 84) u96 96),Z943,Z943⟩,⟨(R u104 Z2059 104),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2872 u127 127),Z7052,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4595,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1201,(R (R Z5240 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u44 Z2245 44),Z5755,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7292,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4826 u32 32) u96 96),Z515,Z515⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z5374 u90 90),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u104 Z2489 104),(R Z5852 u127 127),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3517,(R (R Z7649 u28 28) u85 85),Z3517,Z3517⟩⟩,⟨⟨Z683,(R Z4949 u90 90),Z683,Z683⟩,⟨Z1817,(R (R Z5519 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2669,(R Z6846 u28 28),Z2669,Z2669⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4282 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5149 u84 84),Z982,Z982⟩,⟨(R u104 Z2080 104),Z5663,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u128 (R u104 Z2912 104) 128),Z7162,(R u128 (R u104 Z2912 104) 128),(R u128 (R u104 Z2912 104) 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4666,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5278,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2261 44),Z5777,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3351,(R Z7450 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z550 44),Z4845,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1590,(R Z5400 u90 90),Z1590,Z1590⟩,⟨(R u121 Z2551 121),Z6713,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,(R (R Z7733 u28 28) u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4987 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5589 u32 32) u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2689,Z6890,Z2689,Z2689⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u69 69),(R (R Z5609 u32 32) u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6939,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4439 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5182 u84 84) u127 127),Z1088,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),Z5688,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7231 u85 85),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4762 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5334 u90 90),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5801 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3417,(R Z7528 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z595 u108 108),(R Z4882 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1724,(R (R Z5435 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2635,Z6772,Z2635,Z2635⟩,⟨Z3649,Z7794,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5092 u84 84),Z897,Z897⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5625 u32 32) u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2839,(R Z6994 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z293,Z4506,Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5205 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,Z5711,Z2232,Z2232⟩,⟨(R u121 Z3059 121),Z7262,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z481,(R Z4789 u90 90),Z481,Z481⟩,⟨Z1430,(R Z5352 u90 90),Z1430,Z1430⟩,⟨Z2429,Z5838,Z2429,Z2429⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4924 u32 32) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1791,(R Z5502 u127 127),Z1791,Z1791⟩,⟨Z2657,(R Z6810 u98 98),Z2657,Z2657⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,(R (R (R Z5123 u32 32) u84 84) u96 96),Z961,Z961⟩,⟨(R u104 Z2068 104),(R (R Z5641 u32 32) u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2876 u127 127),(R (R Z7108 u28 28) u85 85),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4619 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u32 32),(R (R Z5244 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u44 Z2249 44),Z5759,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7353 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z522,(R (R Z4830 u32 32) u96 96),Z522,Z522⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5380 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2509 57),(R Z5856 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7688 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4966 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨Z2673,(R Z6856 u98 98),Z2673,Z2673⟩,Z3782⟩⟩,⟨⟨⟨Z157,(R Z4306 u90 90),Z157,Z157⟩,⟨(R Z992 u28 28),(R Z5153 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2086 57),Z5668,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2922 128),Z7179,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4734,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1280 121),Z5289,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2267 44),Z5781,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3357,(R Z7461 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z557,Z4859,Z557,Z557⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5405 u90 90),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨Z3606,(R (R Z7741 u28 28) u98 98),Z3606,Z3606⟩⟩,⟨⟨Z780,Z4992,Z780,Z780⟩,⟨Z1893,(R (R Z5593 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2695,Z6894,Z2695,Z2695⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5613 u32 32) u96 96),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z267,(R (R Z4450 u32 32) u96 96),Z267,Z267⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5186 u84 84) u127 127),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5692 u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u57 Z3021 57),(R Z7238 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,(R (R Z4771 u32 32) u96 96),Z452,Z452⟩,⟨Z1379,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1379,Z1379⟩,⟨Z2402,(R Z5806 u127 127),Z2402,Z2402⟩,⟨Z3424,Z7564,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4888 u127 127),Z599,Z599⟩,⟨Z1734,(R (R Z5439 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2642,(R Z6783 u28 28),Z2642,Z2642⟩,⟨Z3665,(R Z7802 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4058 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z5106 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5629 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,Z7007,Z2851,Z2851⟩⟩,⟨⟨(R Z297 u69 69),(R Z4551 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1165 71),Z5225,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2236 u108 108),Z5735,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7270 u98 98),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4793 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5358 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5843,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3500,Z7616,Z3500,Z3500⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨Z1797,(R (R Z5511 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2661,(R Z6829 u28 28),Z2661,Z2661⟩,Z3739⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4203 u32 32) u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z968 u84 84),(R Z5129 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z2072 104),(R (R Z5645 u32 32) u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7128 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4639,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5249,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u44 Z2253 44),Z5769,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3319,Z7409,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4834 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2535 121),(R Z5861 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,(R Z7695 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4979 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z1832 44),Z5563,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2679,Z6867,Z2679,Z2679⟩,Z3789⟩⟩,⟨⟨⟨Z163,Z4322,Z163,Z163⟩,⟨Z1032,(R Z5158 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z5672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z7193,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4742,Z387,Z387⟩,⟨(R u30 Z1305 30),Z5303,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2310,(R Z5785 u127 127),Z2310,Z2310⟩,⟨Z3375,Z7473,Z3375,Z3375⟩⟩,⟨⟨Z573,Z4865,Z573,Z573⟩,⟨(R u1 Z1666 1),(R Z5410 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,(R (R Z7747 u28 28) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z799,Z5017,Z799,Z799⟩,⟨Z1899,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1899,Z1899⟩,⟨Z2703,Z6900,Z2703,Z2703⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z868,(R (R Z5079 u84 84) u90 90),Z868,Z868⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5617 u32 32) u96 96),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z6973 u85 85),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩⟩,⟨⟨Z272,(R (R Z4459 u32 32) u96 96),Z272,Z272⟩,⟨(R u7 Z1132 7),(R (R Z5191 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2194 44),Z5699,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3031 57),Z7247,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z461,Z4776,Z461,Z461⟩,⟨Z1386,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1386,Z1386⟩,⟨Z2411,(R Z5813 u127 127),Z2411,Z2411⟩,⟨Z3430,Z7579,Z3430,Z3430⟩⟩,⟨⟨Z621,Z4901,Z621,Z621⟩,⟨Z1738,(R Z5463 u127 127),Z1738,Z1738⟩,⟨Z2646,Z6793,Z2646,Z2646⟩,⟨Z3675,Z7830,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R (R (R Z5115 u32 32) u84 84) u96 96),Z926,Z926⟩,⟨(R u71 Z2022 71),(R (R Z5633 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2857,Z7042,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),(R Z4586 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1177 u85 85),(R (R Z5236 u32 32) u96 96),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R Z2240 u108 108),Z5750,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7277,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z493,Z4803,Z493,Z493⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨Z2454,Z5847,Z2454,Z2454⟩,⟨Z3506,(R (R Z7633 u28 28) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u30 Z666 30),(R Z4944 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1813,(R (R Z5515 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2665,(R Z6839 u28 28),Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R Z5135 u84 84),Z974,Z974⟩,⟨(R u104 Z2076 104),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7145 u98 98),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4650,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5268,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u44 Z2257 44),(R Z5773 u127 127),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3325,(R Z7434 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z545 u79 79),Z4839,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1572,(R Z5395 u90 90),Z1572,Z1572⟩,⟨(R u121 Z2544 121),(R Z5868 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z7711 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4983 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1850 104),Z5581,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2683,Z6886,Z2683,Z2683⟩,Z3803⟩⟩,⟨⟨⟨Z182,Z4386,Z182,Z182⟩,⟨Z1049,(R Z5167 u84 84),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z5676,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7200,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4748,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5790,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7499,Z3384,Z3384⟩⟩,⟨⟨Z578,Z4869,Z578,Z578⟩,⟨(R u65 Z1701 65),(R (R Z5416 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6747,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3635,(R Z7753 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5044,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1905,(R (R Z5601 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2713,Z6915,Z2713,Z2713⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5061 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u69 69),(R (R Z5606 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2718 u84 84),(R Z6934 u85 85),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4431 u32 32) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1081 30),(R Z5178 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u44 Z2138 44),Z5682,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z2961 121),Z7224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4756 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1372,Z1372⟩,⟨Z2339,Z5798,Z2339,Z2339⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩,⟨⟨Z589,(R Z4875 u127 127),Z589,Z589⟩,⟨Z1715,(R (R Z5432 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2620,Z6761,Z2620,Z2620⟩,⟨Z3644,(R Z7768 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3999 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z5086 u84 84) u90 90),Z882,Z882⟩,⟨(R u7 Z1995 7),(R (R Z5622 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,(R Z6982 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z290,Z4473,Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5202 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2226,Z5705,Z2226,Z2226⟩,⟨(R u121 Z3047 121),(R Z7256 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z4784 u90 90),Z473,Z473⟩,⟨Z1391,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1391,Z1391⟩,⟨Z2426,Z5821,Z2426,Z2426⟩,⟨Z3447,(R Z7591 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z635,(R Z4918 u84 84),Z635,Z635⟩,⟨Z1788,(R Z5480 u127 127),Z1788,Z1788⟩,⟨Z2652,Z6807,Z2652,Z2652⟩,⟨Z3727,Z7852,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4154 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R (R Z5120 u32 32) u84 84) u96 96),Z954,Z954⟩,⟨(R u104 Z2061 104),(R (R Z5638 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2873 u127 127),(R Z7072 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4607,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u32 32),(R (R Z5241 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 Z2246 44),Z5756,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7298,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4827 u32 32) u96 96),Z517,Z517⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R Z5375 u90 90),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u128 Z2490 128),Z5853,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3519,(R (R Z7650 u28 28) u85 85),Z3519,Z3519⟩⟩,⟨⟨Z689,(R (R Z4953 u32 32) u96 96),Z689,Z689⟩,⟨Z1818,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1818,Z1818⟩,⟨Z2670,(R Z6847 u28 28),Z2670,Z2670⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z5150 u84 84),Z983,Z983⟩,⟨(R u104 Z2081 104),Z5665,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u128 Z2913 128),Z7171,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4670 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1276 121),Z5279,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2262 44),(R Z5778 u127 127),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3352,(R Z7451 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z551,Z4846,Z551,Z551⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5401 u90 90),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2556,Z6714,Z2556,Z2556⟩,⟨Z3574,(R Z7734 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z4988 u32 32) u96 96),Z758,Z758⟩,⟨Z1871,(R (R Z5590 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2692,(R Z6891 u28 28),Z2692,Z2692⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5068 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5610 u32 32) u96 96),Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6949 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4442 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5183 u84 84),Z1114,Z1114⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z5689,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨Z3018,(R Z7232 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z436,(R Z4765 u84 84),Z436,Z436⟩,⟨Z1376,(R Z5335 u90 90),Z1376,Z1376⟩,⟨(R (R Z2346 u110 110) u125 125),Z5802,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3418,(R Z7529 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R Z596 u108 108),Z4884,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1726,(R (R Z5436 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2637,Z6777,Z2637,Z2637⟩,⟨Z3651,Z7796,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z5095 u84 84),Z909,Z909⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5626 u32 32) u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2848,(R Z6998 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R Z294 u69 69),(R Z4510 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5207 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z5715,Z2233,Z2233⟩,⟨(R u121 Z3060 121),(R Z7265 u98 98),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z484,(R Z4790 u90 90),Z484,Z484⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5353 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2432,Z5840,Z2432,Z2432⟩,⟨Z3472,Z7603,Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4927,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1793,(R Z5508 u127 127),Z1793,Z1793⟩,⟨Z2658,Z6816,Z2658,Z2658⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4186 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2069 104),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2877 u127 127),(R Z7118 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R (R Z5245 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u44 Z2250 44),(R Z5760 u127 127),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R Z7354 u28 28) u98 98),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z523,(R (R Z4831 u32 32) u96 96),Z523,Z523⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5381 u90 90) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2512 57),Z5857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7690 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4969,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u44 Z1826 44),Z5547,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2675,(R Z6860 u98 98),Z2675,Z2675⟩,Z3783⟩⟩,⟨⟨⟨Z158,(R (R Z4310 u90 90) u127 127),Z158,Z158⟩,⟨(R Z994 u28 28),(R Z5154 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2089 57),Z5669,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2923 104),Z7188,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z368 71),Z4736,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),Z5296,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2268 44),(R Z5782 u127 127),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3359,(R Z7466 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z559 44),Z4860,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5406 u90 90),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6731,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,(R (R Z7742 u28 28) u98 98),Z3609,Z3609⟩⟩,⟨⟨(R Z783 u32 32),Z5013,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1894,(R (R Z5594 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2697,Z6895,Z2697,Z2697⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z859 u85 85),(R (R Z5072 u84 84) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5614 u32 32) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z6962,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4451 u32 32) u96 96),Z268,Z268⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5187 u84 84),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z5695,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7240 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,Z4772,Z453,Z453⟩,⟨Z1381,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1381,Z1381⟩,⟨Z2404,Z5809,Z2404,Z2404⟩,⟨Z3425,Z7566,Z3425,Z3425⟩⟩,⟨⟨Z609,Z4889,Z609,Z609⟩,⟨Z1735,(R (R Z5440 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2643,Z6784,Z2643,Z2643⟩,⟨Z3670,(R Z7806 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4070 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5110 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z5630 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R Z7009 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z302 7),Z4554,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5229,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u108 108),Z5744,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 Z3102 128),(R Z7271 u98 98),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4794 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5361 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5844,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3501,Z7630,Z3501,Z3501⟩⟩,⟨⟨Z654,(R Z4937 u90 90),Z654,Z654⟩,⟨Z1799,(R (R Z5512 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2662,Z6830,Z2662,Z2662⟩,Z3750⟩⟩,⟨⟨⟨Z88,Z4238,Z88,Z88⟩,⟨Z969,(R Z5131 u84 84),Z969,Z969⟩,⟨(R u104 Z2073 104),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7134 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4642,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1231 u84 84),Z5253,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2254 44),Z5770,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3321,(R Z7413 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4835 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1553,(R Z5388 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z5864,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3548,(R Z7696 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4980 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1833 44),(R Z5576 u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2680,Z6883,Z2680,Z2680⟩,Z3799⟩⟩,⟨⟨⟨Z164,(R (R Z4369 u32 32) u96 96),Z164,Z164⟩,⟨Z1044,(R Z5159 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z5673,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7195,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4743,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5304,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5786,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z7488,Z3376,Z3376⟩⟩,⟨⟨Z574,Z4866,Z574,Z574⟩,⟨(R u1 Z1672 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,Z6741,Z2590,Z2590⟩,⟨Z3620,(R Z7748 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z802,Z5018,Z802,Z802⟩,⟨Z1900,(R (R Z5598 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2704,Z6904,Z2704,Z2704⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3974,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5080 u84 84) u90 90),Z873,Z873⟩,⟨Z1977,(R (R Z5618 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2825,(R Z6976 u85 85),Z2825,Z2825⟩⟩,⟨⟨Z284,(R (R Z4462 u32 32) u96 96),Z284,Z284⟩,⟨(R u7 Z1135 7),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2196 44),(R Z5701 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3032 57),(R Z7248 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z462,Z4777,Z462,Z462⟩,⟨Z1387,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1387,Z1387⟩,⟨Z2413,Z5814,Z2413,Z2413⟩,⟨Z3441,Z7586,Z3441,Z3441⟩⟩,⟨⟨Z624,(R Z4904 u84 84),Z624,Z624⟩,⟨Z1765,(R Z5472 u127 127),Z1765,Z1765⟩,⟨Z2647,Z6795,Z2647,Z2647⟩,⟨Z3677,Z7831,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R (R (R Z5116 u32 32) u84 84) u96 96),Z938,Z938⟩,⟨(R u71 Z2023 71),(R (R Z5634 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2858,(R Z7043 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),(R Z4587 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5237 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2241,(R Z5752 u127 127),Z2241,Z2241⟩,⟨Z3231,Z7281,Z3231,Z3231⟩⟩,⟨⟨Z499,Z4807,Z499,Z499⟩,⟨Z1485,(R Z5371 u90 90),Z1485,Z1485⟩,⟨(R u44 Z2461 44),Z5848,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3509,(R Z7641 u85 85),Z3509,Z3509⟩⟩,⟨⟨(R u30 Z669 30),(R Z4946 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1814,(R (R Z5516 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2666,(R (R Z6840 u28 28) u98 98),Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4270 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5136 u84 84),Z976,Z976⟩,⟨(R u104 Z2077 104),(R (R Z5650 u32 32) u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u128 Z2909 128),Z7155,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4654,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u44 Z2258 44),Z5774,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3326,Z7437,Z3326,Z3326⟩⟩,⟨⟨Z546,Z4840,Z546,Z546⟩,⟨(R Z1574 u32 32),(R (R Z5396 u90 90) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2547 121),Z5869,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7715,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4984 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1851 104),(R Z5585 u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2684,Z6887,Z2684,Z2684⟩,Z3805⟩⟩,⟨⟨⟨Z185,Z4414,Z185,Z185⟩,⟨Z1076,(R Z5172 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z5677,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7201,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4751 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5317 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2321 u61 61),Z5791,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R (R Z7502 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z580,Z4870,Z580,Z580⟩,⟨(R u65 Z1703 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6750,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3637,(R Z7756 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5045,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1909,(R (R Z5602 u32 32) u96 96),Z1909,Z1909⟩,⟨(R Z2714 u84 84),Z6919,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u69 69),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2719,(R Z6936 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4434 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,(R Z5180 u84 84),Z1082,Z1082⟩,⟨Z2145,(R Z5686 u127 127),Z2145,Z2145⟩,⟨(R u121 Z2962 121),(R Z7227 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4758 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5330 u90 90),Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u125 125),Z5799,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,(R Z7522 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z593,Z4876,Z593,Z593⟩,⟨Z1718,(R (R Z5433 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2623,Z6766,Z2623,Z2623⟩,⟨Z3645,(R Z7774 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R (R (R Z5087 u84 84) u90 90) u127 127),Z885,Z885⟩,⟨(R u7 Z1996 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z6990,Z2831,Z2831⟩⟩,⟨⟨Z291,Z4478,Z291,Z291⟩,⟨(R u7 Z1145 7),(R Z5203 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,(R Z5706 u127 127),Z2228,Z2228⟩,⟨(R u121 Z3048 121),(R Z7257 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z477,(R (R (R Z4786 u32 32) u90 90) u96 96),Z477,Z477⟩,⟨Z1392,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1392,Z1392⟩,⟨Z2427,(R Z5827 u127 127),Z2427,Z2427⟩,⟨Z3469,(R Z7594 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z644,(R (R Z4920 u84 84) u127 127),Z644,Z644⟩,⟨Z1789,Z5488,Z1789,Z1789⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,(R (R (R Z5121 u32 32) u84 84) u96 96),Z956,Z956⟩,⟨(R u104 Z2062 104),(R (R Z5639 u32 32) u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2874,Z7075,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,(R (R Z5242 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u44 Z2247 44),Z5757,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7300,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z518,(R (R Z4828 u32 32) u96 96),Z518,Z518⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z5377 u90 90),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u128 (R u104 Z2500 104) 128),Z5854,(R u128 (R u104 Z2500 104) 128),(R u128 (R u104 Z2500 104) 128)⟩,⟨Z3521,(R (R Z7651 u28 28) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R Z699 u94 94),Z4956,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u44 Z1820 44),Z5527,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2671,(R Z6848 u98 98),Z2671,Z2671⟩,Z3778⟩⟩,⟨⟨⟨Z141,(R Z4294 u90 90),Z141,Z141⟩,⟨Z986,(R Z5151 u84 84),Z986,Z986⟩,⟨(R u104 Z2082 104),Z5666,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2914 104),Z7172,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4671 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5282,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2264 44),Z5779,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3353,Z7454,Z3353,Z3353⟩⟩,⟨⟨(R u44 Z553 44),Z4847,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5402 u90 90) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2560,(R Z6721 u28 28),Z2560,Z2560⟩,⟨Z3575,(R Z7738 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z771,(R (R Z4989 u32 32) u96 96),Z771,Z771⟩,⟨Z1874,(R (R Z5591 u32 32) u96 96),Z1874,Z1874⟩,⟨Z2693,Z6892,Z2693,Z2693⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5069 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5611 u32 32) u96 96),Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),Z6957,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4443 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5184 u84 84),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5690,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),(R Z7235 u85 85),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,(R Z4766 u84 84),Z440,Z440⟩,⟨Z1377,(R Z5336 u90 90),Z1377,Z1377⟩,⟨(R Z2347 u125 125),Z5803,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3420,(R Z7530 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z597 u108 108),Z4886,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1729,(R (R Z5437 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2638,Z6779,Z2638,Z2638⟩,⟨Z3661,(R Z7797 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5097 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5627 u32 32) u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2849,(R Z6999 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R Z295 u69 69),Z4523,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1161 71),(R (R Z5209 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2234,Z5719,Z2234,Z2234⟩,⟨(R Z3069 u127 127),(R Z7266 u98 98),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4791 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5354 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2438,Z5841,Z2438,Z2438⟩,⟨Z3489,(R Z7605 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4930,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1794,(R (R Z5509 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2659,(R (R Z6819 u28 28) u85 85),Z2659,Z2659⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4201 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2070 104),(R (R Z5643 u32 32) u96 96),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2878,Z7121,Z2878,Z2878⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4630,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1224,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1224,Z1224⟩,⟨(R u44 Z2251 44),Z5761,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3317,(R Z7355 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z529,(R (R Z4832 u32 32) u96 96),Z529,Z529⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2516 57),(R Z5859 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,(R Z7691 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4970,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u44 Z1827 44),Z5555,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2677,(R Z6861 u98 98),Z2677,Z2677⟩,Z3784⟩⟩,⟨⟨⟨Z160,(R (R Z4311 u90 90) u127 127),Z160,Z160⟩,⟨(R Z996 u28 28),(R Z5155 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u104 Z2924 104) 128),(R Z7190 u85 85),(R u128 (R u104 Z2924 104) 128),(R u128 (R u104 Z2924 104) 128)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4738 u32 32) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u30 Z1293 30),Z5300,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨Z3372,(R Z7467 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u44 Z561 44),Z4861,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1659,(R (R Z5407 u90 90) u127 127),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),Z6733,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,(R (R Z7745 u28 28) u98 98),Z3610,Z3610⟩⟩,⟨⟨Z795,Z5015,Z795,Z795⟩,⟨Z1895,(R (R Z5595 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2698,Z6898,Z2698,Z2698⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z864,Z864⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5615 u32 32) u96 96),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z6969,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4455 u32 32) u96 96),Z269,Z269⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5189 u84 84) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R u57 Z3029 57),Z7242,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z456,Z4774,Z456,Z456⟩,⟨Z1384,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1384,Z1384⟩,⟨Z2407,(R Z5810 u127 127),Z2407,Z2407⟩,⟨Z3427,(R (R Z7568 u28 28) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z615,Z4891,Z615,Z615⟩,⟨Z1736,(R (R Z5441 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2644,Z6786,Z2644,Z2644⟩,⟨Z3671,(R Z7817 u98 98),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4071 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5111 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,Z7020,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z304 7),Z4562,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5230,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),Z5745,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 Z3104 128),Z7275,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4796 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1447,(R (R Z5362 u90 90) u127 127),Z1447,Z1447⟩,⟨(R (R Z2452 u79 79) u127 127),Z5845,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3503,Z7631,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R (R Z4939 u32 32) u90 90) u96 96),Z657,Z657⟩,⟨Z1805,(R (R Z5513 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2663,Z6832,Z2663,Z2663⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4250 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5132 u84 84),Z971,Z971⟩,⟨(R u104 Z2074 104),(R (R Z5647 u32 32) u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7135 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4646 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u96 96),Z5254,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2255 44),Z5771,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3322,Z7416,Z3322,Z3322⟩⟩,⟨⟨Z543,(R (R Z4836 u32 32) u96 96),Z543,Z543⟩,⟨Z1566,(R (R Z5389 u90 90) u127 127),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z5865 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z7703,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4981 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1834,Z5578,Z1834,Z1834⟩,⟨Z2681,Z6884,Z2681,Z2681⟩,Z3800⟩⟩,⟨⟨⟨Z165,(R (R Z4371 u32 32) u96 96),Z165,Z165⟩,⟨Z1046,(R Z5160 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z5674,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z7196,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4744,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5787 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩,⟨⟨Z575,(R Z4867 u127 127),Z575,Z575⟩,⟨(R u65 Z1698 65),(R Z5412 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6745,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3632,(R Z7751 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5019,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1902,(R (R Z5599 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2706,(R Z6905 u85 85),Z2706,Z2706⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3978 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R (R Z5082 u84 84) u90 90),Z875,Z875⟩,⟨(R u7 Z1990 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,(R Z6979 u85 85),Z2826,Z2826⟩⟩,⟨⟨Z285,(R (R Z4463 u32 32) u96 96),Z285,Z285⟩,⟨(R u7 Z1137 7),(R Z5198 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2198 44),Z5702,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3033 57),(R Z7250 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z464,Z4778,Z464,Z464⟩,⟨Z1388,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2415,(R Z5815 u127 127),Z2415,Z2415⟩,⟨Z3443,(R Z7588 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4905 u84 84) u90 90),Z625,Z625⟩,⟨Z1771,Z5474,Z1771,Z1771⟩,⟨Z2648,(R Z6796 u28 28),Z2648,Z2648⟩,⟨Z3708,Z7832,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R (R Z5117 u32 32) u84 84) u96 96),Z940,Z940⟩,⟨(R u104 Z2057 104),(R (R Z5635 u32 32) u96 96),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2863,Z7044,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),Z4590,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1189,(R (R Z5238 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u44 Z2243 44),Z5753,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7290,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4813 u32 32) u96 96),Z503,Z503⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z5372 u90 90) u127 127),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5849 u127 127),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3512,(R (R Z7643 u28 28) u85 85),Z3512,Z3512⟩⟩,⟨⟨Z679,(R Z4947 u90 90),Z679,Z679⟩,⟨Z1815,(R (R Z5517 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2667,(R Z6841 u28 28),Z2667,Z2667⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R Z5140 u84 84),Z977,Z977⟩,⟨(R u104 Z2078 104),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u104 Z2910 104),Z7157,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z361 71),Z4659,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2259 44),Z5775,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3328,(R Z7446 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z547,Z4842,Z547,Z547⟩,⟨(R Z1577 u32 32),(R Z5398 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2548 121),(R Z5871 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7716,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4985 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1854,(R (R Z5587 u32 32) u96 96),Z1854,Z1854⟩,⟨Z2685,Z6888,Z2685,Z2685⟩,Z3806⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4422 u32 32) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1077,(R Z5173 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z5678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z7212,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4752 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5318 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,Z5794,Z2332,Z2332⟩,⟨Z3386,(R Z7510 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z583,Z4871,Z583,Z583⟩,⟨(R u65 Z1704 65),(R (R Z5418 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z6754 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3639,(R Z7757 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5046 u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1911,(R (R Z5603 u32 32) u96 96),Z1911,Z1911⟩,⟨(R Z2715 u84 84),(R Z6920 u85 85),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R Z5064 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1922 u69 69),(R (R Z5608 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2735,Z6937,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4435 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5181 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u44 Z2151 44),Z5687,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2963 121),(R Z7229 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4761 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,(R Z5331 u90 90),Z1374,Z1374⟩,⟨(R (R Z2344 u110 110) u125 125),Z5800,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3415,(R Z7524 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z594 u108 108),Z4877,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1723,(R (R Z5434 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2632,Z6770,Z2632,Z2632⟩,⟨Z3647,Z7779,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R (R Z5089 u32 32) u84 84) u96 96),Z887,Z887⟩,⟨(R u7 Z1997 7),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,(R (R Z6993 u28 28) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z292,Z4486,Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5204 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,(R Z5707 u127 127),Z2230,Z2230⟩,⟨(R u121 Z3058 121),Z7258,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z479,(R Z4787 u90 90),Z479,Z479⟩,⟨Z1393,(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),Z1393,Z1393⟩,⟨Z2428,(R Z5837 u127 127),Z2428,Z2428⟩,⟨Z3470,(R Z7595 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4921 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1790,(R Z5493 u127 127),Z1790,Z1790⟩,⟨Z2656,Z6809,Z2656,Z2656⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R (R Z5122 u32 32) u84 84) u96 96),Z958,Z958⟩,⟨(R u104 Z2067 104),(R (R Z5640 u32 32) u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2875 u127 127),(R Z7097 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4618 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u32 32),(R (R Z5243 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u44 Z2248 44),Z5758,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7322 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z519,(R (R Z4829 u32 32) u96 96),Z519,Z519⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3522,(R Z7685 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4962,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1821,(R Z5541 u127 127),Z1821,Z1821⟩,⟨Z2672,Z6854,Z2672,Z2672⟩,Z3780⟩⟩,⟨⟨⟨Z153,(R Z4298 u90 90),Z153,Z153⟩,⟨Z989,(R Z5152 u84 84),Z989,Z989⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u128 (R u104 Z2921 104) 128),Z7173,(R u128 (R u104 Z2921 104) 128),(R u128 (R u104 Z2921 104) 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4730 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5288,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2266 44),Z5780,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3355,Z7459,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z555 44),(R Z4848 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5403 u90 90),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2570,Z6722,Z2570,Z2570⟩,⟨Z3577,(R Z7740 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1879,(R (R Z5592 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2694,(R Z6893 u98 98),Z2694,Z2694⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5070 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5612 u32 32) u96 96),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2757,(R Z6959 u85 85),Z2757,Z2757⟩⟩,⟨⟨Z247,(R (R Z4447 u32 32) u96 96),Z247,Z247⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5185 u84 84),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5691,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7236 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z443,(R Z4768 u90 90),Z443,Z443⟩,⟨Z1378,(R Z5337 u90 90),Z1378,Z1378⟩,⟨Z2401,Z5805,Z2401,Z2401⟩,⟨Z3422,(R Z7544 u98 98),Z3422,Z3422⟩⟩,⟨⟨(R Z598 u108 108),Z4887,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1733,(R (R Z5438 u32 32) u96 96),Z1733,Z1733⟩,⟨Z2640,Z6780,Z2640,Z2640⟩,⟨Z3663,(R Z7801 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4046 u127 127),Z35,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5102 u32 32) u84 84) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5628 u32 32) u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2850,(R Z7000 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z296 u69 69),Z4539,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1163 71),(R (R Z5222 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2235,(R Z5724 u127 127),Z2235,Z2235⟩,⟨Z3071,(R Z7269 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z488,(R Z4792 u90 90),Z488,Z488⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5356 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2449 u79 79),(R Z5842 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3498,Z7615,Z3498,Z3498⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1796,(R (R Z5510 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2660,(R Z6822 u85 85),Z2660,Z2660⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4202 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2071 104),(R (R Z5644 u32 32) u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2885,Z7127,Z2885,Z2885⟩⟩,⟨⟨Z334,Z4635,Z334,Z334⟩,⟨(R (R Z1229 u84 84) u96 96),Z5248,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2252 44),Z5768,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3318,(R Z7360 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z535,(R (R Z4833 u32 32) u96 96),Z535,Z535⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2518 57),Z5860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R Z7694 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),Z4975,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1828,Z5556,Z1828,Z1828⟩,⟨Z2678,Z6866,Z2678,Z2678⟩,Z3787⟩⟩,⟨⟨⟨Z162,(R (R Z4319 u32 32) u96 96),Z162,Z162⟩,⟨Z1028,(R (R Z5156 u84 84) u127 127),Z1028,Z1028⟩,⟨(R u121 Z2112 121),(R Z5671 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R Z7192 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4741,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u30 Z1294 30),(R Z5302 u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2306,Z5784,Z2306,Z2306⟩,⟨Z3373,Z7472,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z564 44),Z4863,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u1 Z1663 1),(R Z5409 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6735,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,(R (R Z7746 u28 28) u98 98),Z3611,Z3611⟩⟩,⟨⟨Z797,Z5016,Z797,Z797⟩,⟨Z1897,(R (R Z5596 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2700,Z6899,Z2700,Z2700⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z866,(R (R Z5078 u84 84) u90 90),Z866,Z866⟩,⟨(R u104 Z1954 104),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R Z6972 u28 28) u85 85),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R Z4458 u32 32) u96 96),Z270,Z270⟩,⟨Z1129,(R Z5190 u84 84),Z1129,Z1129⟩,⟨(R u44 Z2191 44),Z5698,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u57 Z3030 57),Z7245,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,Z4775,Z459,Z459⟩,⟨Z1385,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1385,Z1385⟩,⟨Z2408,Z5812,Z2408,Z2408⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z4893 u127 127),Z620,Z620⟩,⟨Z1737,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1737,Z1737⟩,⟨Z2645,Z6791,Z2645,Z2645⟩,⟨Z3672,Z7821,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5112 u84 84),Z917,Z917⟩,⟨(R u71 Z2021 71),(R (R Z5632 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2855,Z7034,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z5235 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u108 108),(R Z5746 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 Z3115 128),Z7276,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4800 u32 32) u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1458,(R Z5363 u90 90),Z1458,Z1458⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5846 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3505,Z7632,Z3505,Z3505⟩⟩,⟨⟨Z663,(R Z4943 u90 90),Z663,Z663⟩,⟨Z1808,(R (R Z5514 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2664,Z6837,Z2664,Z2664⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5133 u84 84),Z973,Z973⟩,⟨(R u104 Z2075 104),(R (R Z5648 u32 32) u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2903 u40 40) u64 64),(R Z7136 u28 28),(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4647 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5255,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2256 44),Z5772,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3323,(R Z7427 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4837 u32 32) u96 96) u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1569,(R Z5390 u90 90),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z5866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z7705 u98 98),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4982 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1838 44),(R Z5580 u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2682,Z6885,Z2682,Z2682⟩,Z3801⟩⟩,⟨⟨⟨Z166,Z4374,Z166,Z166⟩,⟨Z1047,(R Z5163 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z5675,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z7199,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5310,Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5788 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z577,Z4868,Z577,Z577⟩,⟨(R u65 Z1700 65),(R Z5415 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6746,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3633,(R Z7752 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z806 u79 79),Z5022,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1903,(R (R Z5600 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2709,Z6908,Z2709,Z2709⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3986 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨(R u7 Z1992 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2827,(R Z6980 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z287,(R (R (R Z4466 u32 32) u96 96) u127 127),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5199 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,Z5703,Z2204,Z2204⟩,⟨(R u57 Z3034 57),(R Z7254 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z467,Z4782,Z467,Z467⟩,⟨Z1389,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1389,Z1389⟩,⟨Z2417,(R Z5816 u127 127),Z2417,Z2417⟩,⟨Z3445,(R (R Z7589 u28 28) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z631,(R (R (R Z4908 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨Z2649,Z6803,Z2649,Z2649⟩,⟨Z3713,Z7840,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4130 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R (R (R Z5118 u32 32) u84 84) u96 96),Z942,Z942⟩,⟨(R u104 Z2058 104),(R (R Z5636 u32 32) u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2864,Z7051,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),Z4594,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,(R (R Z5239 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u44 Z2244 44),Z5754,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7291,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4821,Z514,Z514⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5373 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u128 (R u104 Z2488 104) 128),(R Z5851 u127 127),(R u128 (R u104 Z2488 104) 128),(R u128 (R u104 Z2488 104) 128)⟩,⟨Z3515,(R (R Z7645 u28 28) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z680,(R Z4948 u90 90),Z680,Z680⟩,⟨Z1816,(R (R Z5518 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2668,(R Z6845 u28 28),Z2668,Z2668⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4278 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z5148 u84 84),Z980,Z980⟩,⟨(R u104 Z2079 104),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2911,Z7160,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z362 71),Z4663,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5277,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2260 44),Z5776,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3335,(R Z7447 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z548,Z4844,Z548,Z548⟩,⟨Z1579,(R Z5399 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2550 121),(R Z5872 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7717,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4986 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1863 104),(R (R Z5588 u32 32) u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2686,(R Z6889 u85 85),Z2686,Z2686⟩,Z3808⟩⟩,⟨⟨⟨Z189,(R (R Z4427 u32 32) u96 96),Z189,Z189⟩,⟨(R u30 Z1078 30),(R Z5176 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2128 121),(R Z5679 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7217 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4754 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5324 u90 90),Z1369,Z1369⟩,⟨Z2334,Z5796,Z2334,Z2334⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z584,Z4873,Z584,Z584⟩,⟨(R Z1706 u98 98),Z5428,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2613,(R Z6756 u98 98),Z2613,Z2613⟩,⟨Z3641,(R Z7766 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z811,(R Z5059 u84 84),Z811,Z811⟩,⟨Z1914,(R (R Z5604 u32 32) u96 96),Z1914,Z1914⟩,⟨(R Z2716 u84 84),Z6925,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37046 ok37046)
