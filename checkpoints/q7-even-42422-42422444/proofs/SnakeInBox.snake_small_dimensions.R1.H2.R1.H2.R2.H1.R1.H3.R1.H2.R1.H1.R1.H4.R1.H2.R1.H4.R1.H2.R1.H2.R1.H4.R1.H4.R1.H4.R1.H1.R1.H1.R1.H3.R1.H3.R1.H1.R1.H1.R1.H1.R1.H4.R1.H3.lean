import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s20368 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 5637767196) (lf 548869) (lf 548869)) (node (lf 1080969475564863632) (lf 1080973869248512072) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123710025162959) (lf 5534689831825006821388) (lf 123710025162959) (lf 123710025162959)) (lf 3391829)) (node (node (lf 14026940557) (lf 1026915279752036396) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 1080992560946430028) (lf 35738356244535) (lf 35738356244535)) (node (lf 13282160193960349040712) (lf 7010483408616565243930) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 9329164316)) (node (node (lf 88520954929289) (lf 9150620987438333214772) (lf 88520954929289) (lf 88520954929289)) (node (lf 48933166948361) (lf 9150666049822886068324) (lf 48933166948361) (lf 48933166948361)) (lf 2023651) (lf 7379517368183718068248)) (node (node (lf 8412526040113556504708) (lf 963872580610654266) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973385285) (lf 1130496976098770982) (lf 5973385285) (lf 5973385285)) (lf 3547567) (lf 9150620972045170425880))) (node (node (node (lf 1409392645) (lf 131948912214044) (lf 1409392645) (lf 1409392645)) (node (lf 29140480991253) (lf 9150548940839411433544) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709957996704) (lf 6272568601973985820684) (lf 123709957996704) (lf 123709957996704)) (lf 3539301)) (node (node (lf 14161191059) (lf 8486322028001467220020) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 1080983764853276756) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906726061) (lf 7010555471708161441828) (lf 15906726061) (lf 15906726061)) (lf 981894679258415176)) (node (node (lf 119859250946186) (lf 8412580088802280210486) (lf 119859250946186) (lf 119859250946186)) (node (lf 981897982089117834) (lf 1103486371437723656) (lf 981897982089117834) (lf 981897982089117834)) (lf 8523800679) (lf 837753102030815256)) (node (node (lf 1400875) (lf 8855464078357723643962) (lf 1400875) (lf 1400875)) (node (lf 53332287348821) (lf 1103496269726875696) (lf 53332287348821) (lf 53332287348821)) (lf 3277079) (lf 864790088797028380))) (node (node (node (lf 145137145552900) (lf 1053967664244621340) (lf 145137145552900) (lf 145137145552900)) (node (lf 12282290327) (lf 1117002667207360584) (lf 12282290327) (lf 12282290327)) (node (lf 1876069) (lf 76972793987084) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 98966248267922) (lf 8412616116499787612212) (lf 98966248267922) (lf 98966248267922)) (node (lf 55530236715075) (lf 1080992560946430036) (lf 55530236715075) (lf 55530236715075)) (node (lf 1080995317913796814) (lf 96764003287088) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 837753097467166744)) (node (node (lf 1297089473536073752) (lf 1026920777310175286) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1958095) (lf 1103469879568367636) (lf 1958095) (lf 1958095)) (lf 206716307046488) (lf 83568521478168)) (node (node (lf 97318390292621) (lf 1035933474257207360) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287234073) (lf 134704133767248) (lf 53332287234073) (lf 53332287234073)) (lf 3375413) (lf 1008906378532012060))) (node (node (node (lf 42334217805837) (lf 9150404810258172526636) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576050203) (lf 1008926169741606988) (lf 34638576050203) (lf 34638576050203)) (node (lf 16040911075) (lf 1071938082557329428) (lf 16040911075) (lf 16040911075)) (lf 83572212531224)) (node (node (lf 117659959222418) (lf 1035926877187506228) (lf 117659959222418) (lf 117659959222418)) (node (lf 14430052547) (lf 1035947769519194202) (lf 14430052547) (lf 14430052547)) (node (lf 1153054011731837104) (lf 114356189331536) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 774702704428941336)) (node (node (lf 15235113123) (lf 9150620988537844842550) (lf 15235113123) (lf 15235113123)) (node (lf 8855446076609906933904) (lf 1103489671180615706) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1720444884563640414) (lf 8486466127796380549144)) (node (node (lf 516139) (lf 8412724209487914467392) (lf 516139) (lf 516139)) (node (lf 745549) (lf 720650713075810312) (lf 745549) (lf 745549)) (lf 3375425) (lf 963875879145439260)))) (node (node (node (node (lf 1335429) (lf 125351037075484) (lf 1335429) (lf 1335429)) (node (lf 3557187603) (lf 981894675970031688) (lf 3557187603) (lf 3557187603)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (lf 3408215)) (node (node (lf 11879587985) (lf 9150593961442522431532) (lf 11879587985) (lf 11879587985)) (node (lf 8523358271) (lf 136347898544204) (lf 8523358271) (lf 8523358271)) (node (lf 1630363545429098570) (lf 7231979445490303877146) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035926879670681652)) (node (node (lf 10805780629) (lf 7084387493895012302902) (lf 10805780629) (lf 10805780629)) (node (lf 57729796874249) (lf 9150666050922397696102) (lf 57729796874249) (lf 57729796874249)) (lf 1859795) (lf 8264961083723387158552)) (node (node (lf 15503515811) (lf 1080966172667117626) (lf 15503515811) (lf 15503515811)) (node (lf 12544182333624451366932) (lf 1103512761730449446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3227913) (lf 1080947481909264408))) (node (node (node (lf 4630814725) (lf 1008923970718318620) (lf 4630814725) (lf 4630814725)) (node (lf 12148170901) (lf 8486529204579442917448) (lf 12148170901) (lf 12148170901)) (node (lf 1859683) (lf 693631314334793740) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 14161240211) (lf 837768492375031860) (lf 14161240211) (lf 14161240211)) (node (lf 12953460897) (lf 1035951066443415636) (lf 12953460897) (lf 12953460897)) (node (lf 1957999) (lf 765703202024013862) (lf 1957999) (lf 1957999)) (lf 136348770959436)) (node (node (lf 15944730714125) (lf 8265042165009354391606) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921869) (lf 134699302060040) (lf 44535388921869) (lf 44535388921869)) (lf 7986798647) (lf 8412580072309605793816)) (node (node (lf 129205167038635) (lf 1035930177333149754) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526963769431) (lf 1103512762401538096) (lf 66526963769431) (lf 66526963769431)) (lf 3195163) (lf 963869282075574300))) (node (node (node (lf 145140366901257) (lf 1080990361923141660) (lf 145140366901257) (lf 145140366901257)) (node (lf 1581239) (lf 125351037141068) (lf 1581239) (lf 1581239)) (node (lf 13134550210374361710628) (lf 693635712381304852) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539321)) (node (node (lf 1237015) (lf 900818889976905780) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 131949851967572) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856913489) (lf 909831584239665214) (lf 62129856913489) (lf 62129856913489)) (lf 83568521084952)) (node (node (lf 105563922038928) (lf 1116992771199762486) (lf 105563922038928) (lf 105563922038928)) (node (lf 1513262256791060552) (lf 1103489670777962516) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2056379) (lf 963853888913047576)) (node (node (lf 103915460010125) (lf 981890277923520576) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 134706147213400) (lf 1794139) (lf 1794139)) (lf 3506485) (lf 100064014286876))) (node (node (node (lf 774698310208405636) (lf 837764097147093036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9224227824150620029098) (lf 1026943867054456908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 6272631657866327261206) (lf 16577781927) (lf 16577781927)) (lf 102263909990428)) (node (node (lf 48929945346069) (lf 98964502904884) (lf 48929945346069) (lf 48929945346069)) (node (lf 15503909065) (lf 9150612004428334268512) (lf 15503909065) (lf 15503909065)) (lf 1153054011597390000) (lf 6715425574329711493144)) (node (node (lf 55528894275589) (lf 1116992771602710582) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107619411) (lf 1103478676466827296) (lf 6107619411) (lf 6107619411)) (lf 17249018081) (lf 963853891597418520)) (node (node (lf 909375) (lf 8855464081656258527296) (lf 909375) (lf 909375)) (node (lf 794653) (lf 738665111585325064) (lf 794653) (lf 794653)) (lf 3522881) (lf 1035933474257109020)))) (node (node (node (node (lf 1335443) (lf 136347495530524) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 1053952271081701448) (lf 12148170899) (lf 12148170899)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (lf 3162463)) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 12886466746) (lf 1035945568885194836) (lf 12886466746) (lf 12886466746)) (node (lf 131407411962027) (lf 792721501253402656) (lf 131407411962027) (lf 131407411962027)) (lf 981884783653765174)) (node (node (lf 1269787) (lf 8043618185729653817398) (lf 1269787) (lf 1269787)) (node (lf 13490495625) (lf 1117021358905032810) (lf 13490495625) (lf 13490495625)) (lf 2040053) (lf 8855256894083166552088)) (node (node (lf 1368229) (lf 1026922976333430842) (lf 1368229) (lf 1368229)) (node (lf 12618104419557713788950) (lf 1103489672254357546) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195149) (lf 94563100622876))) (node (node (node (lf 10000375941) (lf 1117012562409111580) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 1026930674659786824) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 738667310608580620) (lf 15504023779) (lf 15504023779)) (lf 3441009)) (node (node (lf 29139004497941) (lf 8043645206227906461748) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624713411) (lf 1035953265466703956) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 91266445148198) (lf 69826438324327) (lf 69826438324327)) (lf 126453166162004)) (node (node (lf 2214830101) (lf 1035927976699068470) (lf 2214830101) (lf 2214830101)) (node (lf 14027448523) (lf 1103466580496564236) (lf 14027448523) (lf 14027448523)) (lf 16577781975) (lf 900803493458673688)) (node (node (lf 8633913990596238000266) (lf 7896107289032050409536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66526426882073) (lf 134702925938750) (lf 66526426882073) (lf 66526426882073)) (lf 3211553) (lf 1035926877187244060))) (node (node (node (lf 13490069641) (lf 1117024657037197340) (lf 13490069641) (lf 13490069641)) (node (lf 1482905) (lf 136347495596108) (lf 1482905) (lf 1482905)) (node (lf 1099008066820260004) (lf 738671708655091732) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359103)) (node (node (lf 1252047979033067543) (lf 1026919677798481972) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 125907571875973) (lf 9150593984532266614870) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657386792662138960) (lf 104460584681534) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1026904284635299864)) (node (node (lf 1008911880453030032) (lf 9150566945342316298294) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 132506252353743) (lf 137998642249748) (lf 132506252353743) (lf 132506252353743)) (lf 2105589) (lf 1035911484024717336)) (node (node (lf 8707709976289488486540) (lf 1080969471202066496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (lf 3424567) (lf 981886979388424220))) (node (node (node (lf 94567463469188) (lf 864785694911365164) (lf 94567463469188) (lf 94567463469188)) (node (lf 9224227823600260169882) (lf 123153758814284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273498697) (lf 6494019608349008805910) (lf 57731273498697) (lf 57731273498697)) (lf 9328820252)) (node (node (lf 18143619751945) (lf 963869284760207412) (lf 18143619751945) (lf 18143619751945)) (node (lf 126457663258818) (lf 9150666047623862812768) (lf 126457663258818) (lf 126457663258818)) (lf 679987) (lf 7896017195049270280216)) (node (node (lf 15369281699) (lf 8412580091001303466042) (lf 15369281699) (lf 15369281699)) (node (lf 14698602707) (lf 1103475378200330276) (lf 14698602707) (lf 14698602707)) (lf 3162371) (lf 9150593950447406153752)) (node (node (lf 12953460909) (lf 9150639008433912496192) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 855758701897170952) (lf 1826911) (lf 1826911)) (lf 3342661) (lf 109956263641116)))) (node (node (node (node (lf 872488965) (lf 123151745450012) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 8265105225299742343240) (lf 12550824099) (lf 12550824099)) (node (lf 141302345490641) (lf 8191020978444014092300) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 1812127763) (lf 7084369478396991160372) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 117656200593492) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224435015574619766954) (lf 999887084515426336) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1116994971498381370)) (node (node (lf 1270064576834265106) (lf 9150422830154240180278) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1663051) (lf 1103466580228128776) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 837753098675372056)) (node (node (lf 1450149) (lf 102263037788218) (lf 1450149) (lf 1450149)) (node (lf 14967038103) (lf 1103512761998884906) (lf 14967038103) (lf 14967038103)) (lf 3277077) (lf 1116987273641295900))) (node (node (node (lf 13221666949) (lf 1080987063388209180) (lf 13221666949) (lf 13221666949)) (node (lf 12282388631) (lf 9150639012831959007304) (lf 12282388631) (lf 12282388631)) (node (lf 15772475619) (lf 7010555458514021908492) (lf 15772475619) (lf 15772475619)) (lf 3391859)) (node (node (lf 46732801187861) (lf 900818886621462580) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 1053968763756265556) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 855780692129726512) (lf 132507192090831) (lf 132507192090831)) (lf 1117018061242564708)) (node (node (lf 53328528777241) (lf 100064014467126) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695947) (lf 1103478675124649996) (lf 1695947) (lf 1695947)) (lf 66528440295513) (lf 8412616101106624823320)) (node (node (lf 26941055131661) (lf 900825487046672448) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 134703328591940) (lf 66526426865737) (lf 66526426865737)) (lf 3162407) (lf 837769590141796380))) (node (node (node (lf 1269899) (lf 9150395803058917769260) (lf 1269899) (lf 1269899)) (node (lf 16711688345) (lf 1026938369496236108) (lf 16711688345) (lf 16711688345)) (node (lf 1892455) (lf 855765300040679444) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 100065759912082) (lf 963869282075836468) (lf 100065759912082) (lf 100065759912082)) (node (lf 1026930679425286276) (lf 1035945570495938646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507191877809) (lf 999906875724726340) (lf 132507191877809) (lf 132507191877809)) (lf 1116976278524887064)) (node (node (lf 11476983971) (lf 8634103147273783115830) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353681) (lf 1103478675795738646) (lf 132506252353681) (lf 132506252353681)) (lf 2007229) (lf 83571340115992)) (node (node (lf 401447) (lf 9150548936441364922432) (lf 401447) (lf 401447)) (node (lf 1126021967331803290) (lf 666607517547266056) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440955) (lf 1116994970222805020))) (node (node (node (lf 13825605770) (lf 981879282807177260) (lf 13825605770) (lf 13825605770)) (node (lf 12953559213) (lf 1053968763756265548) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642341) (lf 909809594007109654) (lf 66528037642341) (lf 66528037642341)) (lf 125353654517788)) (node (node (lf 10330573015638421454868) (lf 8855464075059188760628) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933703852101) (lf 1035953267077333092) (lf 48933703852101) (lf 48933703852101)) (lf 2007267) (lf 9150395792063801491480)) (node (node (lf 15369347237) (lf 864793391492759610) (lf 15369347237) (lf 15369347237)) (node (lf 14698569875) (lf 134701180977188) (lf 14698569875) (lf 14698569875)) (lf 3326211) (lf 8855464059666025971736)) (node (node (lf 132503030833297) (lf 981894675969966152) (lf 132503030833297) (lf 132503030833297)) (node (lf 1576312652513886294) (lf 909801897425715208) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3244369) (lf 1035937872303685660))))) (node (node (node (node (node (lf 1161964990027153412) (lf 117653516156956) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1466419) (lf 1117002666804346952) (lf 1466419) (lf 1466419)) (node (lf 123160269373646) (lf 5682263784414951669772) (lf 123160269373646) (lf 123160269373646)) (lf 3490133)) (node (node (lf 10805715081) (lf 1116987273641623596) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956091) (lf 128651317035084) (lf 69823350956091) (lf 69823350956091)) (node (lf 13282196222757368004680) (lf 720660608680460314) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 837768496066019380)) (node (node (lf 10805780631) (lf 1035926878798266420) (lf 10805780631) (lf 10805780631)) (node (lf 57729259970569) (lf 1080989263351119972) (lf 57729259970569) (lf 57729259970569)) (lf 2023635) (lf 819738700165857304)) (node (node (lf 1368103) (lf 981886979388571706) (lf 1368103) (lf 1368103)) (node (lf 5973385237) (lf 1130500274633703462) (lf 5973385237) (lf 5973385237)) (lf 3383707) (lf 1035911485635477528))) (node (node (node (lf 2483134469) (lf 136347495596060) (lf 2483134469) (lf 2483134469)) (node (lf 169328347856932) (lf 963880279876485192) (lf 169328347856932) (lf 169328347856932)) (node (lf 140752589668512) (lf 6493929530858903093260) (lf 140752589668512) (lf 140752589668512)) (lf 3457383)) (node (node (lf 10403111059) (lf 9150404814656219037748) (lf 10403111059) (lf 10403111059)) (node (lf 12953575601) (lf 1117012562409111636) (lf 12953575601) (lf 12953575601)) (node (lf 16175177957) (lf 792723700276658212) (lf 16175177957) (lf 16175177957)) (lf 9328820300)) (node (node (lf 18143888236565) (lf 9150449851752004452406) (lf 18143888236565) (lf 18143888236565)) (node (lf 1053955576127045770) (lf 1103489669972656136) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8523800663) (lf 7379562404179991855128)) (node (node (lf 7181017131) (lf 1026922978078392378) (lf 7181017131) (lf 7181017131)) (node (lf 48934106603593) (lf 134701986283568) (lf 48934106603593) (lf 48934106603593)) (lf 3326231) (lf 900818886352863260))) (node (node (node (lf 1188989885655097348) (lf 1080989262411497500) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16577388695) (lf 117653516222540) (lf 16577388695) (lf 16577388695)) (node (lf 57731139018789) (lf 675621313871790100) (lf 57731139018789) (lf 57731139018789)) (lf 3449251)) (node (node (lf 810731505810817156) (lf 8486403092794760036404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 46734412161093) (lf 1117021358502264916) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957436268750) (lf 1071953475720118320) (lf 131957436268750) (lf 131957436268750)) (lf 864774695634042904)) (node (node (lf 123705863905425) (lf 1035927976699134006) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040845519) (lf 1103472078591655956) (lf 16040845519) (lf 16040845519)) (lf 140754200477940) (lf 963853888912982040)) (node (node (lf 103915460059301) (lf 1053947873035124800) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769369) (lf 134704133898320) (lf 66526963769369) (lf 66526963769369)) (lf 3391797) (lf 1026920777309929500))) (node (node (node (lf 1206988891270258692) (lf 819749698637578284) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1414164371814629418) (lf 1035947767908483148) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007335) (lf 1071938082557460500) (lf 15504007335) (lf 15504007335)) (lf 94567328481308)) (node (node (lf 1253401) (lf 1053941275965423668) (lf 1253401) (lf 1253401)) (node (lf 15503794371) (lf 1117012562812010586) (lf 15503794371) (lf 15503794371)) (node (lf 1085498367919390896) (lf 1071971067906162768) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 7895981166252251250712)) (node (node (lf 1351717) (lf 1035927978309894198) (lf 1351717) (lf 1351717)) (node (lf 1080987069898621072) (lf 134700509888538) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1720444884563640382) (lf 8634040080386325397528)) (node (node (lf 909355) (lf 9150593972437638709312) (lf 909355) (lf 909355)) (node (lf 745501) (lf 720650714149552136) (lf 745501) (lf 745501)) (lf 3408193) (lf 981890277923356700)))) (node (node (node (node (lf 1597573) (lf 126450682920988) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 1008916274136907848) (lf 3959873587) (lf 3959873587)) (node (lf 6510338081) (lf 6272559594774731063308) (lf 6510338081) (lf 6510338081)) (lf 3424599)) (node (node (lf 14027071633) (lf 8855464070661142249516) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705591) (lf 981902372551442516) (lf 69823216705591) (lf 69823216705591)) (node (lf 1630363545429098538) (lf 855768597501820954) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116991672963498036)) (node (node (lf 10268876937) (lf 837769591349788726) (lf 10268876937) (lf 10268876937)) (node (lf 57730333745161) (lf 1080990362862747750) (lf 57730333745161) (lf 57730333745161)) (lf 1859763) (lf 8412535036313332006936)) (node (node (lf 15503646887) (lf 102263037722682) (lf 15503646887) (lf 15503646887)) (node (lf 1761367) (lf 1130534359494672422) (lf 1761367) (lf 1761367)) (lf 3260681) (lf 810742494416699420))) (node (node (node (lf 9463472261) (lf 1026938369496236060) (lf 9463472261) (lf 9463472261)) (node (lf 12685058197) (lf 8634103157169387765832) (lf 12685058197) (lf 12685058197)) (node (lf 6913040483) (lf 7010483400919983849484) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 7748434236364146507923) (lf 8412553066105004310580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 1080987063388209236) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 7231979452087373643814) (lf 62129856929895) (lf 62129856929895)) (lf 117657073008724)) (node (node (lf 1946378261) (lf 9150485880549023481910) (lf 1946378261) (lf 1946378261)) (node (lf 5167996997) (lf 1103512759717183496) (lf 5167996997) (lf 5167996997)) (lf 7986667575) (lf 8855301930079440338968)) (node (node (lf 837764100167843978) (lf 9150639005135377612858) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53332287348761) (lf 1130534360165761072) (lf 53332287348761) (lf 53332287348761)) (lf 3244315) (lf 981883680853491740))) (node (node (node (lf 10268778629) (lf 1117019159478976540) (lf 10268778629) (lf 10268778629)) (node (lf 1499289) (lf 126450682986572) (lf 1499289) (lf 1499289)) (node (lf 1603336999258325028) (lf 7010483405318030360596) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075)) (node (node (lf 47832447000599) (lf 98961684267060) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926090784102505085681668) (lf 136347898544212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856913457) (lf 936853182003937342) (lf 62129856913457) (lf 62129856913457)) (lf 963853888912588824)) (node (node (lf 123156108083344) (lf 100064014532662) (lf 123156108083344) (lf 123156108083344)) (node (lf 1513271052884082760) (lf 1103496267847827476) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2105595) (lf 981868287690965016)) (node (node (lf 6936768500368374268044) (lf 1008911876090396736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376087627) (lf 134705073422430) (lf 6376087627) (lf 6376087627)) (lf 3522869) (lf 864793387331960860))) (node (node (node (lf 79174300680324) (lf 864785691555921964) (lf 79174300680324) (lf 79174300680324)) (node (lf 9224227824150620029082) (lf 1035951066443415628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846502) (lf 6493992586751244533782) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 105562444922908)) (node (node (lf 18143619768329) (lf 8412679166894570913844) (lf 18143619768329) (lf 18143619768329)) (node (lf 15503909059) (lf 1026943868799320160) (lf 15503909059) (lf 15503909059)) (lf 974947) (lf 6862999526919656341528)) (node (node (lf 10773132750418740527108) (lf 864793388137316410) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839151171) (lf 1103489671583268896) (lf 5839151171) (lf 5839151171)) (lf 17248952545) (lf 981868290106933272)) (node (node (lf 1450033) (lf 9150611986836148224064) (lf 1450033) (lf 1450033)) (node (lf 696397) (lf 6494019600652427411464) (lf 696397) (lf 696397)) (lf 3547567) (lf 1080969471201902620)))) (node (node (node (node (lf 1597587) (lf 8456339484) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 1080973869248577608) (lf 12550856883) (lf 12550856883)) (node (lf 6510288977) (lf 7453151215494289850380) (lf 6510288977) (lf 6510288977)) (lf 3211615)) (node (node (lf 1543675923) (lf 9150666019036560490540) (lf 1543675923) (lf 1543675923)) (node (lf 12886466742) (lf 1053959967663112276) (lf 12886466742) (lf 12886466742)) (node (lf 131407411765419) (lf 855771896036704288) (lf 131407411765419) (lf 131407411765419)) (lf 864793392365174842)) (node (node (lf 50031738724379) (lf 8264979114614571089974) (lf 50031738724379) (lf 50031738724379)) (node (lf 14027399305) (lf 1117024657439916144) (lf 14027399305) (lf 14027399305)) (lf 2007269) (lf 9150404799263056248856)) (node (node (lf 1450151) (lf 1035930175722389562) (lf 1450151) (lf 1450151)) (node (lf 12618104422856315822102) (lf 1103496269324222506) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3244301) (lf 94563637493788))) (node (node (node (lf 11074117765) (lf 119855223881756) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578662) (lf 8855473093253559795784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 747674509863337996) (lf 15772459235) (lf 15772459235)) (lf 3457393)) (node (node (lf 46731190542357) (lf 8412580087702768582708) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161584323) (lf 1080989262411497556) (lf 14161584323) (lf 14161584323)) (node (lf 8523735147) (lf 792726998811541546) (lf 8523735147) (lf 8523735147)) (lf 136348770959444)) (node (node (lf 1946329101) (lf 1053942375476985910) (lf 1946329101) (lf 1946329101)) (node (lf 1712335) (lf 1103469879031496716) (lf 1712335) (lf 1712335)) (lf 16577781943) (lf 900803493995544600)) (node (node (lf 1053944578863022218) (lf 8043681241621995257920) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287332425) (lf 1130534361105285182) (lf 53332287332425) (lf 53332287332425)) (lf 3244321) (lf 1080962874132037660))) (node (node (node (lf 13490135177) (lf 131949851967516) (lf 13490135177) (lf 13490135177)) (node (lf 2039989) (lf 8456405068) (lf 2039989) (lf 2039989)) (node (lf 1099004218327990436) (lf 765693306419363860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 118207768879251) (lf 1035926877187440692) (lf 118207768879251) (lf 118207768879251)) (node (lf 125357748953282) (lf 8855464093750886432854) (lf 125357748953282) (lf 125357748953282)) (node (lf 1657386792662138928) (lf 1071961172301512766) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1035911484024258584)) (node (node (lf 2617548835) (lf 981884782781349942) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353737) (lf 1103512760522489876) (lf 132506252353737) (lf 132506252353737)) (lf 2105581) (lf 1053925882802634776)) (node (node (lf 8707709974640019669132) (lf 1116998268757901376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245001371) (lf 6272523563778688778248) (lf 122610245001371) (lf 122610245001371)) (lf 3522871) (lf 1008908577555300380))) (node (node (node (lf 1187979) (lf 900814489111822380) (lf 1187979) (lf 1187979)) (node (lf 12953559227) (lf 1035953265466703948) (lf 12953559227) (lf 12953559227)) (node (lf 66528037642343) (lf 855766398478565398) (lf 66528037642343) (lf 66528037642343)) (lf 117657073008668)) (node (node (lf 48930482233365) (lf 9150566944242804670516) (lf 48930482233365) (lf 48930482233365)) (node (lf 126458200178888) (lf 1117015861346893920) (lf 126458200178888) (lf 126458200178888)) (lf 1666396739890462770) (lf 8412526029114077249560)) (node (node (lf 125905692565667) (lf 8633941019886220738618) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134467) (lf 1103478676735262756) (lf 14430134467) (lf 14430134467)) (lf 3195139) (lf 1008889887871205400)) (node (node (lf 11879686289) (lf 9150666030031676768320) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701915) (lf 7674728314962298044424) (lf 69825498701915) (lf 69825498701915)) (lf 3539273) (lf 109956800512028)))) (node (node (node (node (lf 1409359877) (lf 125351037141020) (lf 1409359877) (lf 1409359877)) (node (lf 12550824083) (lf 8412679177889687191624) (lf 12550824083) (lf 12550824083)) (node (lf 123710025113761) (lf 666609717644263436) (lf 123710025113761) (lf 123710025113761)) (lf 3375461)) (node (node (lf 10134659219) (lf 819754093328646196) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 1008926169741606996) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224444022773874507946) (lf 87967910264864) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 102263910547514)) (node (node (lf 120409073868947) (lf 864791189114060854) (lf 120409073868947) (lf 120409073868947)) (node (lf 1486237360156401730) (lf 1103469878763061256) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8121147495) (lf 837753099212242968)) (node (node (lf 1351817) (lf 9150548933142830039098) (lf 1351817) (lf 1351817)) (node (lf 135804653068439) (lf 1130534359763107882) (lf 135804653068439) (lf 135804653068439)) (lf 3162391) (lf 94566456066076))) (node (node (node (lf 13221798021) (lf 1117015860944044060) (lf 13221798021) (lf 13221798021)) (node (lf 12819292327) (lf 1053952272424058952) (lf 12819292327) (lf 12819292327)) (node (lf 15504007363) (lf 792710506137124876) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 900818887158333492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1859779) (lf 1080990361923141716) (lf 1859779) (lf 1859779)) (node (lf 132507192058063) (lf 855780693203468336) (lf 132507192058063) (lf 132507192058063)) (lf 774702701744455704)) (node (node (lf 53330676293661) (lf 963870381587464246) (lf 53330676293661) (lf 53330676293661)) (node (lf 14966972619) (lf 134699570364428) (lf 14966972619) (lf 14966972619)) (lf 1693419988264484952) (lf 8633977029991542095896)) (node (node (lf 24741897609229) (lf 105558754033728) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972287513) (lf 1103512763743715396) (lf 48933972287513) (lf 48933972287513)) (lf 3211559) (lf 864791188308672540))) (node (node (node (lf 1400971) (lf 6863008545114027376684) (lf 1400971) (lf 1400971)) (node (lf 2039961) (lf 1035945568885194828) (lf 2039961) (lf 2039961)) (node (lf 61029942616103) (lf 882786896731209748) (lf 61029942616103) (lf 61029942616103)) (lf 3539327)) (node (node (lf 117657945956498) (lf 981883680853753908) (lf 117657945956498) (lf 117657945956498)) (node (lf 125357547602052) (lf 9150666042126304673878) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507057660081) (lf 107759119564868) (lf 132507057660081) (lf 132507057660081)) (lf 83571339657240)) (node (node (lf 12013854883) (lf 8855464076158700388406) (lf 12013854883) (lf 12013854883)) (node (lf 1080987069898670280) (lf 1103489670912180246) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1941693) (lf 8043744270026546003992)) (node (node (lf 516145) (lf 963875881829974080) (lf 516145) (lf 516145)) (node (lf 1126020317460381850) (lf 666607518621007880) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473723) (lf 102263037575196))) (node (node (node (lf 9731940489) (lf 94566456328236) (lf 9731940489) (lf 9731940489)) (node (lf 12685058221) (lf 1080990361923141708) (lf 12685058221) (lf 12685058221)) (node (lf 62129454227529) (lf 82470352125974) (lf 62129454227529) (lf 62129454227529)) (lf 126453166161948)) (node (node (lf 10330573015638421454856) (lf 9150611980239078457396) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 57729796874309) (lf 8855491123045232099428) (lf 57729796874309) (lf 57729796874309)) (lf 2007251) (lf 810731504266543128)) (node (node (lf 12148056197) (lf 900822185156345914) (lf 12148056197) (lf 12148056197)) (node (lf 48933972369429) (lf 134701181108260) (lf 48933972369429) (lf 48933972369429)) (lf 3449251) (lf 9150611964845915668504)) (node (node (lf 12953460881) (lf 1008916274136842312) (lf 12953460881) (lf 12953460881)) (node (lf 1576329145255452758) (lf 936823495189987336) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3342673) (lf 1080973869248479260))))) (node (node (node (node (node (lf 1138821) (lf 119852807847964) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 109959619117128) (lf 3691421747) (lf 3691421747)) (node (lf 123160269340878) (lf 5903624713299868942348) (lf 123160269340878) (lf 123160269340878)) (lf 3539285)) (node (node (lf 11879456905) (lf 94566456393772) (lf 11879456905) (lf 11879456905)) (node (lf 4362592311) (lf 1117024657037197388) (lf 4362592311) (lf 4362592311)) (node (lf 13282196226605860044872) (lf 747682206444732442) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 98965375320116)) (node (node (lf 10268893321) (lf 9150666023434607001652) (lf 10268893321) (lf 10268893321)) (node (lf 57730333810761) (lf 1117018060370149476) (lf 57730333810761) (lf 57730333810761)) (lf 2023603) (lf 819738700702728216)) (node (node (lf 6912663591) (lf 1008908577555447866) (lf 6912663591) (lf 6912663591)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (lf 3178761) (lf 8855491081263790243864))) (node (node (node (lf 2483200005) (lf 8456405020) (lf 2483200005) (lf 2483200005)) (node (lf 169328347856916) (lf 9150593976835685220424) (lf 169328347856916) (lf 169328347856916)) (node (lf 1153045214564843680) (lf 675616915825278988) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309929)) (node (node (lf 12013723795) (lf 7084387492795500675124) (lf 12013723795) (lf 12013723795)) (node (lf 12953575585) (lf 119855223881812) (lf 12953575585) (lf 12953575585)) (node (lf 16175177901) (lf 855774095059959844) (lf 16175177901) (lf 16175177901)) (lf 117657073008716)) (node (node (lf 18143888236557) (lf 864791192469504054) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 864774696976515096)) (node (node (lf 58827831877675) (lf 8634112156672061128762) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 1103503966308384816) (lf 66526426882133) (lf 66526426882133)) (lf 3408153) (lf 98961147199516))) (node (node (node (lf 145140366778372) (lf 1117018059967332380) (lf 145140366778372) (lf 145140366778372)) (node (lf 9076653868811560468630) (lf 119852807913548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339076) (lf 675621314945531924) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473785)) (node (node (lf 98966046916740) (lf 8855337974269622157364) (lf 98966046916740) (lf 98966046916740)) (node (lf 55530505183301) (lf 128651317035092) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436235982) (lf 882809986475393086) (lf 131957436235982) (lf 131957436235982)) (lf 900803493189877784)) (node (node (lf 123708011454617) (lf 1053942375477051446) (lf 123708011454617) (lf 123708011454617)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (lf 2056427) (lf 1035911484024651800)) (node (node (lf 103915460059277) (lf 105561572606016) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526426767385) (lf 1103512764549021776) (lf 66526426767385) (lf 66526426767385)) (lf 3424565) (lf 1080963973643681820))) (node (node (node (lf 1207006483456303108) (lf 7084387488397454164012) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1414164371814629402) (lf 1080983764853276748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577847527) (lf 720658409657204758) (lf 16577847527) (lf 16577847527)) (lf 98965375057948)) (node (node (lf 18143619768341) (lf 1080962874132299828) (lf 18143619768341) (lf 18143619768341)) (node (lf 14430101705) (lf 8486529217773582450784) (lf 14430101705) (lf 14430101705)) (node (lf 9445818464107209818288) (lf 130849266532440) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 8264916047727113371672)) (node (node (lf 55528894275619) (lf 9150639002936354357302) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728595) (lf 134700510019610) (lf 1728595) (lf 1728595)) (lf 1720444884563509310) (lf 8855401009271242670104)) (node (node (lf 516135) (lf 1008911878103760960) (lf 516135) (lf 516135)) (node (lf 794709) (lf 6272631650169745866760) (lf 794709) (lf 794709)) (lf 3440961) (lf 1008911876090232860)))) (node (node (node (node (lf 1204363) (lf 128649974611996) (lf 1204363) (lf 1204363)) (node (lf 12550840499) (lf 1026930672914825288) (lf 12550840499) (lf 12550840499)) (node (lf 53332690018385) (lf 6493920523659648335884) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 14027202705) (lf 9150611975841031946284) (lf 14027202705) (lf 14027202705)) (node (lf 105565935583414) (lf 1008923970718318676) (lf 105565935583414) (lf 105565935583414)) (node (lf 1630361895557480490) (lf 738678305724858400) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 837769595577647158)) (node (node (lf 10805780617) (lf 837769591886659638) (lf 10805780617) (lf 10805780617)) (node (lf 12101532535098593320968) (lf 1117019159881777254) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1728691) (lf 8486322012608304431128)) (node (node (lf 126456052375714) (lf 963872580610719802) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775720983) (lf 1103478677137915946) (lf 52232775720983) (lf 52232775720983)) (lf 3293449) (lf 819749693805658140))) (node (node (node (lf 10000343173) (lf 1080981565829988380) (lf 10000343173) (lf 10000343173)) (node (lf 12148056213) (lf 8855464086054305038408) (lf 12148056213) (lf 12148056213)) (node (lf 7181475939) (lf 720652912099065868) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 1220629) (lf 837768495193604148) (lf 1220629) (lf 1220629)) (node (lf 5570601027) (lf 1117015860944044116) (lf 5570601027) (lf 5570601027)) (node (lf 69826572574827) (lf 855775194571587622) (lf 69826572574827) (lf 69826572574827)) (lf 119856096297044)) (node (node (lf 1946378253) (lf 900819989488533558) (lf 1946378253) (lf 1946378253)) (node (lf 42336231399437) (lf 1103463281961631756) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 9150449835259330035736)) (node (node (lf 1053936882281627786) (lf 1116994970625966138) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66526426882121) (lf 1103489673596534846) (lf 66526426882121) (lf 66526426882121)) (lf 3326235) (lf 1008905279020367900))) (node (node (node (lf 13490004101) (lf 126452293746716) (lf 13490004101) (lf 13490004101)) (node (lf 2039991) (lf 128649974677580) (lf 2039991) (lf 2039991)) (node (lf 1603338648727093284) (lf 720657310145576980) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3219847)) (node (node (lf 1252030384833749010) (lf 981883680853688372) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 97926681079912863791333380) (lf 8412724221582542372950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856716849) (lf 936853183077679166) (lf 62129856716849) (lf 62129856716849)) (lf 981868287690506264)) (node (node (lf 123158188531864) (lf 9150548930943806783542) (lf 123158188531864) (lf 123158188531864)) (node (lf 1513271053890756680) (lf 134700107235348) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2056429) (lf 1008889885857841176)) (node (node (lf 8707709976289488486564) (lf 1026926274868314176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376087579) (lf 134706147213416) (lf 6376087579) (lf 6376087579)) (lf 3359031) (lf 102259682131996))) (node (node (node (lf 774698310208405636) (lf 864785692092792876) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9224227824150619963546) (lf 1080987063388209228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129454243941) (lf 738672808166719510) (lf 62129454243941) (lf 62129454243941)) (lf 109960491499548)) (node (node (lf 48930482233367) (lf 8855401024664405458996) (lf 48930482233367) (lf 48930482233367)) (node (lf 15503909071) (lf 8855473106447699329120) (lf 15503909071) (lf 15503909071)) (lf 974899) (lf 7379508360984463310872)) (node (node (lf 11611185315) (lf 864793388674187322) (lf 11611185315) (lf 11611185315)) (node (lf 5839151123) (lf 134700912541728) (lf 5839151123) (lf 5839151123)) (lf 17248952513) (lf 8412724187497681911832)) (node (node (lf 7583703085) (lf 1026926276613275712) (lf 7583703085) (lf 7583703085)) (node (lf 696349) (lf 765686709349597192) (lf 696349) (lf 696349)) (lf 3195205) (lf 1116998268757737500)))) (node (node (node (node (lf 1597603) (lf 117653516222492) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 1117002666804412488) (lf 12282388643) (lf 12282388643)) (node (lf 6510288929) (lf 7674512144379207122956) (lf 6510288929) (lf 6510288929)) (lf 3318163)) (node (node (lf 1812111379) (lf 1116987274044571692) (lf 1812111379) (lf 1812111379)) (node (lf 12819316918) (lf 1080981565829988436) (lf 12819316918) (lf 12819316918)) (node (lf 9224444023324234498250) (lf 882793493800976416) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 900822189384204346)) (node (node (lf 1270046982634954770) (lf 8412553067204515938358) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 114912455598217) (lf 1103463281693196296) (lf 114912455598217) (lf 114912455598217)) (lf 2007221) (lf 819738703521300504)) (node (node (lf 11879637129) (lf 1080966172667183162) (lf 11879637129) (lf 11879637129)) (node (lf 14967038163) (lf 134701583630378) (lf 14967038163) (lf 14967038163)) (lf 3178773) (lf 981879282806915100))) (node (node (node (lf 13221601413) (lf 1026943867054456860) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 9150620998433449492552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 7010528436916257636364) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 46732801155093) (lf 8486367063997741006900) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235326147) (lf 1117018059967332436) (lf 15235326147) (lf 15235326147)) (node (lf 8523735143) (lf 7231979454286396899370) (lf 8523735143) (lf 8523735143)) (lf 1008926172627337306)) (node (node (lf 1318945) (lf 1080963973643862070) (lf 1318945) (lf 1318945)) (node (lf 14966989007) (lf 1103472078054785036) (lf 14966989007) (lf 14966989007)) (lf 16577650871) (lf 7896107267041817853976)) (node (node (lf 1417261) (lf 8265042170506912530496) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 1103496271069052996) (lf 66526963769429) (lf 66526963769429)) (lf 3277089) (lf 1116991671687872540))) (node (node (node (lf 900803498022609028) (lf 136347898544156) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1581209) (lf 981902372551442508) (lf 1581209) (lf 1581209)) (node (lf 9003074083391570215076) (lf 792714904183635988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408255)) (node (node (lf 118209782161559) (lf 1053941275965358132) (lf 118209782161559) (lf 118209782161559)) (node (lf 109964384813188) (lf 9150611998930776129622) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657386792259289136) (lf 936856480538820676) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1053925882802176024)) (node (node (lf 2885984291) (lf 9150593966940080570422) (lf 2885984291) (lf 2885984291)) (node (lf 123709085524113) (lf 1103472078725873686) (lf 123709085524113) (lf 123709085524113)) (lf 2105533) (lf 1080947480969510936)) (node (node (lf 8707709976289488437388) (lf 105561572671552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1126021967331868874) (lf 6493884492663606050824) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359035) (lf 1026922976333217820))) (node (node (node (lf 1695889) (lf 900814491930394668) (lf 1695889) (lf 1695889)) (node (lf 12685107381) (lf 1080989262411497548) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243913) (lf 855766399552307222) (lf 62129454243913) (lf 62129454243913)) (lf 119856096296988)) (node (node (lf 48929945329673) (lf 981883683269722164) (lf 48929945329673) (lf 48929945329673)) (node (lf 126458200178882) (lf 8855473108646722584676) (lf 126458200178882) (lf 126458200178882)) (lf 2023669) (lf 8486313005409049673752)) (node (node (lf 12148121765) (lf 8855301948771138011194) (lf 12148121765) (lf 12148121765)) (node (lf 14430134419) (lf 1103489671851704356) (lf 14430134419) (lf 14430134419)) (lf 3227907) (lf 8486529178191163850776)) (node (node (lf 16174686381) (lf 1116998269160849472) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701911) (lf 882780299661443080) (lf 69825498701911) (lf 69825498701911)) (lf 3244363) (lf 963880277192015900)))) (node (node (node (node (lf 2483101701) (lf 126450682986524) (lf 2483101701) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 8634040106774604464200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 141302345375905) (lf 8781316788803793485836) (lf 141302345375905) (lf 141302345375905)) (lf 3391845)) (node (node (lf 10403094675) (lf 819754093865517108) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 1026940568519524436) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175177963) (lf 1071944679627096096) (lf 16175177963) (lf 16175177963)) (lf 981890281211904064)) (node (node (lf 102264984453258) (lf 864791189650931766) (lf 102264984453258) (lf 102264984453258)) (node (lf 1486246157188948034) (lf 1103472077786349576) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 8121147479) (lf 7896044216647034552344)) (node (node (lf 1450121) (lf 963872583295090746) (lf 1450121) (lf 1450121)) (node (lf 16577650839) (lf 1130507971886301232) (lf 16577650839) (lf 16577650839)) (lf 3211543) (lf 819754091852234780))) (node (node (node (lf 7231862348606289805445) (lf 123153758814236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819292311) (lf 9150666034429723279432) (lf 12819292311) (lf 12819292311)) (node (lf 15504007331) (lf 855760900920426508) (lf 15504007331) (lf 15504007331)) (lf 3375481)) (node (node (lf 810731505810817156) (lf 7896107282434980642868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15235375299) (lf 1117019159478976596) (lf 15235375299) (lf 15235375299)) (node (lf 131407411994831) (lf 936845485422542896) (lf 131407411994831) (lf 131407411994831)) (lf 810731499300290584)) (node (node (lf 53330676293657) (lf 981884780365381686) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040714443) (lf 134699570495500) (lf 16040714443) (lf 16040714443)) (lf 206716307161192) (lf 9150485864056349065240)) (node (node (lf 26941055082509) (lf 981890277923455040) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426865689) (lf 134703731114058) (lf 66526426865689) (lf 66526426865689)) (lf 3391789) (lf 100060658843676))) (node (node (node (lf 1663115) (lf 7084369473998944649260) (lf 1663115) (lf 1663115)) (node (lf 1116998272919437464) (lf 1080981565829988428) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 13208400242012188368994) (lf 909808494495481876) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 83572212072472)) (node (node (lf 963870386017198226) (lf 1008905279020630068) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 125357748953220) (lf 1080981566769725526) (lf 125357748953220) (lf 125357748953220)) (node (lf 141303419117745) (lf 1071964470836396100) (lf 141303419117745) (lf 141303419117745)) (lf 6641602569237720039448)) (node (node (lf 15235080355) (lf 1026920779055136822) (lf 15235080355) (lf 15235080355)) (node (lf 1080978823360086160) (lf 134700241584150) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1153058959936815292) (lf 8265105198911463276568)) (node (node (lf 909361) (lf 8412697187890150195264) (lf 909361) (lf 909361)) (node (lf 794715) (lf 675614716802023432) (lf 794715) (lf 794715)) (lf 3522875) (lf 105558217064476))) (node (node (node (lf 10805715085) (lf 963864884029325356) (lf 10805715085) (lf 10805715085)) (node (lf 864795044787683500) (lf 1117019159478976588) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 66527500738633) (lf 1071939182068957206) (lf 66527500738633) (lf 66527500738633)) (lf 131950724382748)) (node (node (lf 84122774184073) (lf 1026919679543509044) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535120437257) (lf 9150639028225121796196) (lf 44535120437257) (lf 44535120437257)) (lf 2007219) (lf 6863008534118911098904)) (node (node (lf 15369412773) (lf 900822185693216826) (lf 15369412773) (lf 15369412773)) (node (lf 5704933445) (lf 1103512761596231716) (lf 5704933445) (lf 5704933445)) (lf 3482023) (lf 1026904286380720152)) (node (node (lf 16174817457) (lf 1026930672914759752) (lf 16174817457) (lf 16174817457)) (node (lf 123710025195735) (lf 936823496263729160) (lf 123710025195735) (lf 123710025195735)) (lf 3277139) (lf 1117002666804314140))))) (node (node (node (node (node (lf 1204357) (lf 123151745384476) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 963880277192114248) (lf 3959857203) (lf 3959857203)) (node (lf 122610177982670) (lf 6051198665889813790732) (lf 122610177982670) (lf 122610177982670)) (lf 3359063)) (node (node (lf 14026940553) (lf 9150548925446248644652) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956087) (lf 131949851967564) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925227) (lf 792718202718519322) (lf 1925227) (lf 1925227)) (lf 1026919680415924276)) (node (node (lf 88520954912905) (lf 1080962875072053300) (lf 88520954912905) (lf 88520954912905)) (node (lf 48933703852041) (lf 9150639029324633423974) (lf 48933703852041) (lf 48933703852041)) (lf 2056419) (lf 7896026202248525037592)) (node (node (lf 1324114369164140578) (lf 1026922976333365306) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5704818709) (lf 134701315325990) (lf 5704818709) (lf 5704818709)) (lf 3211529) (lf 9150666008041444212760))) (node (node (node (lf 4630683653) (lf 981902372551442460) (lf 4630683653) (lf 4630683653)) (node (lf 169328347742228) (lf 1008916276150272072) (lf 169328347742228) (lf 169328347742228)) (node (lf 140752589553824) (lf 7010456379322219577356) (lf 140752589553824) (lf 140752589553824)) (lf 3342697)) (node (node (lf 14161207443) (lf 7379535397975390371892) (lf 14161207443) (lf 14161207443)) (node (lf 106115557105825) (lf 1026943867054456916) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676909) (lf 855774096133701668) (lf 15906676909) (lf 15906676909)) (lf 119856096297036)) (node (node (lf 2214830107) (lf 900819986669961270) (lf 2214830107) (lf 2214830107)) (node (lf 5436448843) (lf 134699301928968) (lf 5436448843) (lf 5436448843)) (lf 7986798679) (lf 7896071238244798824472)) (node (node (lf 129204227498147) (lf 9150620990736868098106) (lf 129204227498147) (lf 129204227498147)) (node (lf 48934106603545) (lf 134701986414640) (lf 48934106603545) (lf 48934106603545)) (lf 3490073) (lf 98961684070428))) (node (node (node (lf 1188989885655097348) (lf 125352782102556) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1499317) (lf 123151745450060) (lf 1499317) (lf 1499317)) (node (lf 1603338648727339044) (lf 7010456383720266088468) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506553)) (node (node (lf 98966248267908) (lf 9150485879449511854132) (lf 98966248267908) (lf 98966248267908)) (node (lf 55531042054213) (lf 1117024657037197396) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407344877774) (lf 882809987549134910) (lf 131407344877774) (lf 131407344877774)) (lf 83567984214040)) (node (node (lf 123708011454609) (lf 1080963973643927606) (lf 123708011454609) (lf 123708011454609)) (node (lf 62127843418185) (lf 1103478675661520916) (lf 62127843418185) (lf 62127843418185)) (lf 2056411) (lf 83571340050456)) (node (node (lf 103915728511117) (lf 963875879145603136) (lf 103915728511117) (lf 103915728511117)) (node (lf 103971162662587912732344344) (lf 16442523736) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3473717) (lf 1116992771199516700))) (node (node (node (lf 1207006484530044932) (lf 837764093791649836) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015911211163) (lf 119855223881804) (lf 105015911211163) (lf 105015911211163)) (node (lf 16040911015) (lf 720658410730946582) (lf 16040911015) (lf 16040911015)) (lf 100064886702108)) (node (node (lf 13745439023113) (lf 1116991671688134708) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843529) (lf 8855464099248444571744) (lf 15503843529) (lf 15503843529)) (lf 1153054011731607728) (lf 9150359763266782461976)) (node (node (lf 55528894341157) (lf 1080963974583681078) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 1103472079396962336) (lf 5839167571) (lf 5839167571)) (lf 17249018097) (lf 9150548914451132366872)) (node (node (lf 909351) (lf 8634103152771341254720) (lf 909351) (lf 909351)) (node (lf 794701) (lf 6493992579054663139336) (lf 794701) (lf 794701)) (lf 3473729) (lf 1026926274868150300)))) (node (node (node (node (lf 1597579) (lf 131948912148508) (lf 1597579) (lf 1597579)) (node (lf 12148170915) (lf 1035937872303784008) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 7674638256168252833928) (lf 1026915281496997932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105565935583414) (lf 1026938369496236116) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407411962059) (lf 747685504979615776) (lf 131407411962059) (lf 131407411962059)) (lf 100064886947894)) (node (node (lf 720660063086346376) (lf 7896044233139708969014) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14027399365) (lf 9150666053121420951658) (lf 14027399365) (lf 14027399365)) (lf 9224480056518695862450) (lf 8633895965198249279512)) (node (node (lf 11879637157) (lf 981886979388637242) (lf 11879637157) (lf 11879637157)) (node (lf 103367511432038939215151126) (lf 1130507971483648042) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217) (lf 900814488306286620))) (node (node (node (lf 13221568645) (lf 1117010363385823260) (lf 13221568645) (lf 13221568645)) (node (lf 9002857884217955877012) (lf 9150611991234194735176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7181492323) (lf 7010501415318493364236) (lf 7181492323) (lf 7181492323)) (lf 3375473)) (node (node (lf 29139004465171) (lf 7379562419573154644020) (lf 29139004465171) (lf 29139004465171)) (node (lf 1614019) (lf 123153758814292) (lf 1614019) (lf 1614019)) (node (lf 69826572574823) (lf 855775195645329446) (lf 69826572574823) (lf 69826572574823)) (lf 125353654517844)) (node (node (lf 18143888187405) (lf 100061195894838) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436448837) (lf 1130484879725854732) (lf 5436448837) (lf 5436448837)) (lf 16712130775) (lf 864774699795087384)) (node (node (lf 1053944578930204810) (lf 900825484228100160) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 48934106505241) (lf 134702925807678) (lf 48934106505241) (lf 48934106505241)) (lf 3178785) (lf 1026919677798285340))) (node (node (node (lf 10268844169) (lf 1117021358502264860) (lf 10268844169) (lf 10268844169)) (node (lf 1581237) (lf 131948912214092) (lf 1581237) (lf 1581237)) (node (lf 1099008066820260036) (lf 720657311219318804) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3416479)) (node (node (lf 1252047977019793426) (lf 1008905279020564532) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 125907571876035) (lf 8855446079352376918102) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454063665) (lf 999903577189843006) (lf 62129454063665) (lf 62129454063665)) (lf 1008889885857382424)) (node (node (lf 123158188531856) (lf 963870384271835190) (lf 123158188531856) (lf 123158188531856)) (node (lf 123709085573321) (lf 134700107366420) (lf 123709085573321) (lf 123709085573321)) (lf 2056381) (lf 1026904284635758616)) (node (node (lf 8707655931444491223180) (lf 1053947873035190336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586635) (lf 5460866824533992112136) (lf 6107586635) (lf 6107586635)) (lf 3408183) (lf 102260219002908))) (node (node (node (lf 94567664820362) (lf 9150449846254446313516) (lf 94567664820362) (lf 94567664820362)) (node (lf 9224218816401005428890) (lf 1117015860944044108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66527500755045) (lf 747680007421476886) (lf 66527500755045) (lf 66527500755045)) (lf 9328754716)) (node (node (lf 48929945346057) (lf 9150548929844295155764) (lf 48929945346057) (lf 48929945346057)) (node (lf 117661570236610) (lf 1035951068054077536) (lf 117661570236610) (lf 117661570236610)) (lf 811059) (lf 810731501447970840)) (node (node (lf 12148056227) (lf 7896071256936496496698) (lf 12148056227) (lf 12148056227)) (node (lf 102157552558725185994768402) (lf 134700912672800) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17248821441) (lf 8486511163792654336024)) (node (node (lf 62126769446957) (lf 9150620994035402981440) (lf 62126769446957) (lf 62126769446957)) (node (lf 630813) (lf 7231979435594699227144) (lf 630813) (lf 630813)) (lf 3227973) (lf 105561572507676)))) (node (node (node (node (lf 873787397950750852) (lf 119852807913500) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12282388627) (lf 109959619182664) (lf 12282388627) (lf 12282388627)) (node (lf 53332287299617) (lf 666609716570521612) (lf 53332287299617) (lf 53332287299617)) (lf 3342687)) (node (node (lf 5570207763) (lf 6863008549512073887796) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 1117010363385823316) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234498218) (lf 909815091565248544) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 102263910203450)) (node (node (lf 1270064574820999186) (lf 8486340043499488362550) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 114362699776136) (lf 1103464381204840456) (lf 114362699776136) (lf 114362699776136)) (lf 2023543) (lf 7084387477402337886232)) (node (node (lf 1368201) (lf 1116994970223018042) (lf 1368201) (lf 1368201)) (node (lf 14430134423) (lf 134701583761450) (lf 14430134423) (lf 14430134423)) (lf 3195157) (lf 1035922479140667420))) (node (node (node (lf 11074183301) (lf 1035951066443415580) (lf 11074183301) (lf 11074183301)) (node (lf 12819292339) (lf 8855491107652069310536) (lf 12819292339) (lf 12819292339)) (node (lf 15369789603) (lf 765688908372852748) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 29139004465157) (lf 9150449850652492824628) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 125352782102612) (lf 1663171) (lf 1663171)) (node (lf 132507192090855) (lf 855777393594843178) (lf 132507192090855) (lf 132507192090855)) (lf 119856096591962)) (node (node (lf 35736342732825) (lf 1116992771199696950) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040730831) (lf 1103475376589717516) (lf 16040730831) (lf 16040730831)) (lf 2039929) (lf 8265042148516679974936)) (node (node (lf 26941055131685) (lf 9150485886046581620800) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332377) (lf 134703328460868) (lf 53332287332377) (lf 53332287332377)) (lf 3227941) (lf 98964502642716))) (node (node (node (lf 1155211) (lf 810742496564248620) (lf 1155211) (lf 1155211)) (node (lf 2040001) (lf 1008923970718318668) (lf 2040001) (lf 2040001)) (node (lf 1099008066820014244) (lf 855765298966937620) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3441023)) (node (node (lf 118209782145171) (lf 98964502839348) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026930679425286276) (lf 1026938371241181270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192107217) (lf 936856481612562500) (lf 132507192107217) (lf 132507192107217)) (lf 1080947480969052184)) (node (node (lf 11476967587) (lf 8486529194683838267446) (lf 11476967587) (lf 11476967587)) (node (lf 132505178546321) (lf 1103473178237517846) (lf 132505178546321) (lf 132505178546321)) (lf 2007277) (lf 1116976278525345816)) (node (node (lf 401451) (lf 8412679173491640680512) (lf 401451) (lf 401451)) (node (lf 1126021967331868826) (lf 630578720528236552) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3391803) (lf 1035930175722176540))) (node (node (node (lf 1695883) (lf 94563637755948) (lf 1695883) (lf 1695883)) (node (lf 12685107373) (lf 1117018059967332428) (lf 12685107373) (lf 12685107373)) (node (lf 66527500755017) (lf 882787996242837526) (lf 66527500755017) (lf 66527500755017)) (lf 123154631229468)) (node (node (lf 48930482233353) (lf 8486529193584326639668) (lf 48930482233353) (lf 48930482233353)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (lf 2056437) (lf 8855247886883911794712)) (node (node (lf 11611185285) (lf 9150449853951027707962) (lf 11611185285) (lf 11611185285)) (node (lf 14698569923) (lf 1103496268921569316) (lf 14698569923) (lf 14698569923)) (lf 3260675) (lf 8634103130781108699160)) (node (node (lf 106114751766673) (lf 109956800544840) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451415) (lf 882780300735184904) (lf 69825364451415) (lf 69825364451415)) (lf 3342667) (lf 1026930672914726940)))) (node (node (node (node (lf 4630585349) (lf 128649974677532) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 140752589668560) (lf 6051207673089068548108) (lf 140752589668560) (lf 140752589668560)) (lf 3457381)) (node (node (lf 12013707411) (lf 8043600170231632674868) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047604256) (lf 1035947767908483156) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906726117) (lf 765702102512386084) (lf 15906726117) (lf 15906726117)) (lf 109960491597896)) (node (node (lf 119857170497674) (lf 7896071254737473241142) (lf 119857170497674) (lf 119857170497674)) (node (lf 129207314800843) (lf 1103478674856214536) (lf 129207314800843) (lf 129207314800843)) (lf 8121147447) (lf 9150422813661565763608)) (node (node (lf 96768164659336) (lf 981886981804605498) (lf 96768164659336) (lf 96768164659336)) (node (lf 1108007568553951382) (lf 1103489672657010736) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227927) (lf 837768490630152220))) (node (node (node (lf 1122313) (lf 1035953265466703900) (lf 1122313) (lf 1122313)) (node (lf 16577454263) (lf 1080973870188331080) (lf 16577454263) (lf 16577454263)) (node (lf 15772442819) (lf 855760901994168332) (lf 15772442819) (lf 15772442819)) (lf 3408249)) (node (node (lf 83572884127876) (lf 8043681235024925491252) (lf 83572884127876) (lf 83572884127876)) (node (lf 1613893) (lf 126452293746772) (lf 1613893) (lf 1613893)) (node (lf 131957436268774) (lf 999895880608448560) (lf 131957436268774) (lf 131957436268774)) (lf 819738698689249304)) (node (node (lf 1297089471455658008) (lf 1008906378532257846) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1827023) (lf 1103464382010146836) (lf 1827023) (lf 1827023)) (lf 206716307161176) (lf 900803496814116888)) (node (node (lf 1351106279510458404) (lf 1008911876090331200) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 66526963769417) (lf 134703731245130) (lf 66526963769417) (lf 66526963769417)) (lf 3440941) (lf 100061195714588))) (node (node (node (lf 1155085) (lf 819749695819005996) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 117656200593484) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 936830092259754004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 810731505138958360)) (node (node (lf 117659959230615) (lf 1026919677798547508) (lf 117659959230615) (lf 117659959230615)) (node (lf 13893181635) (lf 1117010363788755030) (lf 13893181635) (lf 13893181635)) (node (lf 1153054011731837136) (lf 111057654448202) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 774702703892070424)) (node (node (lf 12013887651) (lf 8855473083357955145782) (lf 12013887651) (lf 12013887651)) (node (lf 1080987069898670224) (lf 1103469879971020826) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 69826438225983) (lf 8412679151501408124952)) (node (node (lf 352295) (lf 981890280339488832) (lf 352295) (lf 352295)) (node (lf 745557) (lf 675614717875765256) (lf 745557) (lf 745557)) (lf 3350935) (lf 105558753935388))) (node (node (node (lf 11879456909) (lf 1008900880974118956) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 126452293746764) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 1071939182069088278) (lf 66528037642313) (lf 66528037642313)) (lf 136348770959388)) (node (node (lf 10268893333) (lf 8855473082258443518004) (lf 10268893333) (lf 10268893333)) (node (lf 57730333745221) (lf 1053967665586847844) (lf 57730333745221) (lf 57730333745221)) (lf 2056439) (lf 7084369463003828371480)) (node (node (lf 15369281669) (lf 102260219150394) (lf 15369281669) (lf 15369281669)) (node (lf 5704933397) (lf 1103475378334548006) (lf 5704933397) (lf 5704933397)) (lf 3514795) (lf 8855473066865280729112)) (node (node (lf 16174686353) (lf 1035937872303718472) (lf 16174686353) (lf 16174686353)) (node (lf 123710025195727) (lf 74773770731528) (lf 123710025195727) (lf 123710025195727)) (lf 3342675) (lf 109959619084316))))))
set_option maxRecDepth 524288 in
private def p20368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45a321c0bb0b3316642bb463b855e0bd231bc589008918d61a08d028c5b1454288825c839f0ccc17a41cb839e156c0e5462b870602ea313c2af05b118962f4829c856b0ad4159850e8c4708b401b80c280d700c403546198a3e359a305c0590d2d150e28885428bd7190c30545d18c8617422dec64f0b7915d631d85748b6f18ec2db45718c9615c22f4c5eb0bd117762f585dc8b9717ac2e546038c32180a30fc6350c55185e31a86228bbf18d430f44f38ca613ca1b7c5df06dd18562ef86268c1f177c30b45fb8bbe17ea2f8c5df0be117fe30a86248af318b42bc45fd8c5a183a2dac62d0b6915ce32685728bdb19342f644f38c6e13ca1b7c5ff06dd15e62fe836e800715e400145778aee000a2bac575000515ce2b980028ae315c4001462f80b618ba190c05d064101c602b807088a3144c228422f8a2a08ba191c05d0645125e2a284968367016c0d941ab80b606aa0d6c05b035933fe02d8cfe8363016c0d8426b8a9209aa1ebc54707ad12662a2849887b3151c1ec43db8a8e0f6a1eac54707a901be02b806e889f144c22744578a26115a229c51308a5115628984548937151424d44958a8a1252138c54904e109b62a4826c84d31524134411f80b2047a08ec0590239344615b8d109b2703fc06c441781ee04fa0a0c417060e05022a1c52f0a853636015807b1aa501ae02b807d00d53556045835c8bef177c2fb4023837a008c0314d51848203626a7c01505b50c5601783149a8b02346a44bab811a366a5cec7b9050e1f2a2ccc62d0b312e6e1a984e8971f07cc03c4b8b83fe01e25c1c34100f1152e0a48422835f35145c181af0a9635646c9454b971606bc6c68341035e2e6c2a58b8e9737076c5c1cd45035e2e745c181e917552e0e0d78b9d068236545c141af9aa2353c5cd81ae9a9f06bc6aa81af1ab20d046cb41af8a92353c0d74b85811a2e0602d8078835f367c5c08b851716151426181af03be2e3a5c0cd9f17022e2a6d0c08900f136760448d9c9703151426181af03ca07845c041af8a8a152402d81af03f307e403c4d9f86822e2a6cec2a90291366e19a8078828301246b181409b330cd42034b8383b607945c1454b8a9615342a284c31b3213a2033c01900cd36662a7854d0a8a152402d81af036601e40ab8bb3810207525cdcb9b03c2078c6ca8bb2973735645c78d951735365e5cd8b8f03c62eca5cdc1e1173536562a28d8a9b2736340ed8b8e97172e2c0f381e917092e2e5c581e5176518e6327863909e5364615782ee9b1f00740204d8d83c2075c5ce4d8b88ce131a5cdc1e9173536262cf85aa8bdf18ec2f74d5980b635626c3cd2f0541361603180431b0716242c94d8185060a6a6bfc6550baf193c2eb4d7d828a109a697c6410bc9196628c853c8bab34bc2ea46418c861902306c60d0c321962300c64f0c0135ee07282249af3081c1124d7780fa05226bac29b1a6734cc2ea4d739a76088a6b8c52307ea15926b7c207044535b61de89449ad711bc67e4d6984160a2c132463380fa18ca328c6530ca235026b3c20704ca1754329863d0a79359619b807880db01ec0364d61840e35826b1c5b30b1318ec2c44d61844605741324d478ca6175269ecd3b0a79041e01681068c3734f429e45918c9a16422c1c5830ca21592034c4f31a8e186a019c057006601a26afc05700d302040344d5d854a05226adc33100f1167e31d859e8c67015c319459b8c96166a6acc5490a8a05640d94d57861e0b5a6aac549054608ec1474d5380ae01aa2dcc64b0b7135462a48d4f85460a422d4c64d0b51353604d80d89a97166c32585848b2f19342cb4d49866601e26a3c6530c6d01b602b802b00d935162a482910a92092414a46298c9e18a2090c059024118ce01880688afb15f43194d278a32158c678853a89ff141c27f818b08d533d628c8cf48ba70cfc20f45818b02174a0aecd270ba9056e0ad815d0a1d350e6988d399a7219426a0c5190ac9348e69185d49a7f14fc69ec2251a7718fc2e1c64f0b8515ee320857b0bca0a6a69cc5830c7a14fa69bc5110ace150a69ac5190a7d34ce2c185e09a6314942b24d2f8b06178414e4d2d853a08d42f085cd8ca61732695c13b053917162e2829d0af61792694c6511a4f194c2e04d25840a08922d3c0cb046915fe2bf85a69a47194c31e4d218a22150a68fc57b0ba208d2303c6530c0d34762a4826b04da08640d64d1b8c861712317c16103590d8e2b084d10ca2194c317435b86b601d41b14d198a4a0a1c1194d05856e3412539ca73150b2a14236847914f92a16542846f14f529ce53b8a7508e629ca137c54904ee09ba68bc54904dd345613c855c9a270bc429882ee820f020c08380548b4318b42d0469780b609bc34b4d1186720bba080c08302020522687c4df1a1b0d0c03c4d0b8a0214241cf46118c961842684c86f04ee25da683c0890401341602e83390641107620e855c883310642ae4d0180ba0ac46804d03855e0bc2201c41b066a100a18ac087062a0152680c331064133fe0ac81aa99fb14f42238cfb8c7e1876327861c99f3119c6734cf7869e0d5403c4cf58a7a33ce2b18cf18c7a33be3298650959f14741d8853e955733bc55583a5159d33be1d483b5152933b628f853e99d714fc276822289ab07bc26a4ce984160a041314ce782b206320dfc1ef037d) (ReplayFast.packedGroup 6 0x12847274a3388de28ca5cdc56b1735361600c8d8480cb00840324ded88da37b272ec2871a61396e0408d529ba3127c6e8462f892218ba72cc19d09c5395e219849f08a1311e106827504d52016040806e89830cf424984c08d730f7c1f683eb10091aa66238c8a8d171a2c35c867f0d5202e41648b48985302e437683b90df11b1636486c507721b6234dcc290d36320a293c5270a3a148c5864e558e960f8c3644a3588f611d423f8af6945b11b423d8479146928a65178a2d1451381600c8e0481fb00b404d80fd017d10f621e80169ca70abc681431b85560c9418d4e5182b206b2702ce050081393e0d481cc87570e9c1d583b11559052e0a58d150291368e28d842b1b4614f271ec42b08de38f429e4d399a7215821e9c3d3023d30a609781231851019609780649ac703ac6b180408b470fe430785a29c9b18041c44e4b834a33a2724c4af08b9391e25782871c31391628e853e9c87194432c4e419a7a349271fcd631b1d38f6279863c9c7710c42284e398b86089a71bc0eb188538d628c85609c670a0c6a04e318b86088a717c42b088911360b3844c9c5b128c2274e2b859a17b42c34697840a1a5a714c27f0489389e14d8e258bd2196a711c5c3044938860fa81ac8c6f09dc1354349869217e631b85f8805700ac03d80548bdf0c9418d82cb0bde17d224dc4390935387e03a84c69c3b0ac4190411987a20462273c3d31a09138e271855309cd192e04c812301ca192a70dcdc30a8126264ca83eb1311378e67b841e9bc30cf424782bd06451bce3798de10da202d440d4de1816202e43a746f38de61ebc05988de9b4718fc30e844484e71524139855c9b27146c29d4d158ade34520e7c1cf062d34b61638ca1885a1112640c535073d30e61b88de507a930be162847d088930ae28c853a984f10c422746b788a2113c01d8de28d6b12ac21784888d470b3c16880168d3b0a1c14e4071806a01c234cc05d00b6368a349c1eb09a518866f086208d231a2c05c867e8d1b017402c83d88cdf19bc34683ef0d451a361f6866f8ce20fac33746858952158a340c4b709c119a61de80b51a7d199e1f783e30d4d177e22385c78bbe171a332c28b19e919860dd81b71871197e61781b91941197621684468c0b181432e865f0172198232ec0b301621a12302c65d0cca02d433842958a56169a12cc5cb0c090586340866902c20a5400680d904b2199c33f468182c219a400680d9051a199c12d867e8ccf040c07f869282c30584346869107c6199a30fc57d09a1176e30f85da8ccf1a04333468d801a1a3407046918d6e0a2c348469380ae016433acc2b1a5919a600680e10d1a058434986990cea1a7414a86688d07147c35a4669801a0384346869101b21a0c02b8c27185605143348c4798ae04a461e4c2b9c36312c0948c2a984f015c02c8c8b188e309c334812f028a320234ec1610cea1a4428f820b0192015c146869d050215c411a8e1b1b0709942eb85ce9a3f347c32b4d2d9c3e3202356c6ad04691ad611a853f0d5b1604324468185161a0234cc3e307be19c2349c00d1b251a3602e805906e20f6a341c28b0d6d019e00c80431b06019a334c6ad076a1ad22b8c51f04160a0469641618cd205842b8869882c33884341868d040a003406c80c900ae016428f8255051a1a4c0b082350b9e17442e185e5044a0a740918e1c9c43003412880d89c3f311c70ec12f184d386e0918125181d1a6e0948c2c82c31a4c0b0868c8ae3003412d80d882c30a1c34d415f82be0584287435f811a0d7a206c1530ae10fee20683fa9c3314842b14e1786820bca70ac33306b9384e0ab81aa99d70a742f185e50b8619046754a3388fa11e45194a2d88e611dc2378a2c8ca3194431e4e1199f614f2707c2e1002d112e216844a9c1b134c705c57d0c8938266e18cec9c0f119c0c64e059b06018a326c0270c99380e01d80169c0314bc6ffc5691a4137f6299850e9bf701d42614df9814603826f2c3391bc937de133828c9beb099c0d54df3891609fc0d082689be3346c2f24d438516350a6f7c343098937b62158446818f0dc41eb40c1818e001c0604deb895a158a6f4c49d0ab9379e040835e9bcb0adc17842dd894613a2169c2d300160b726f1c2b105a937862e582229bbf04d42114ddd841a345a6edc56d03fa13826ecc56f083d36a60448da89baf15ac1a984269bab081414382349ba71424228844f00760acc16a426f835209ba6e8c4330929373e29a80d5073d373602983169b9718fc29f4dc79b8e08926e4c437086a005a6e3c4ed0a7d371613b855c9b8734bc14e4dc18352125a6dfc157035936f6320853e866b0cd46ddc35900f11236216848c9b7302046dbc0351aa5053e045814e9b37022c6cd4db58872125208ec0a30239365e0318d97027d36ce1b883fd07a9365624f8d948153047409080a907a936c600e804488c3004c04f80a105ea0aee23084650a1d0ae615d82b90a1d36be04481489b5b0ad416a4dab86660bc26d4cd0f083d369e0218d8300c91376219844e89b7137426d855c9b4b0064020411584c204526d1c439093112e625c80789b3f00ec16a4d978b2216c26cac4330931358e6b1813e9b130f9c09f4d67840e098a681c33305dd1a5e11185c30bc60a6a329c3db080d053e20d814e8c9f0abc16a464d870a02ea325c0cf1b12)) (q (ReplayFast.packedGroup 6 0xa0c0ae489b850e226a734c51b15b1284629e86591e651d6e7348e348e5b1cb44e9472794220e9450883bd0e4d1d2e3a583a5077a1d6a1b1c4ad06c52a2e09a842694430ec43aa4a11938e0ec4392474b8e960ec4545473d9eea1cf41dd83a7144127665638787074e2b6a396c9d9074e1cb23a9c4ad050e33d239dc75307720ef439d475394220f143a9487d87720f143a446e390fa0e941de86e290fb21f41d886e0943b3dec1dc83a514393dee50883ad15253de64d783ad138d3dde298846a9eeb2a5c3ab83af14291cf639e83a30ecd221e4418887074e1b9a45fc8bf07c222e27b9c42d185d2b7628c851d15b9259e28c851f12cd3dc6237847911fd3dbe21684889edb11c458443698a460da251bc167146d3bc6143829a94070b2450148e387d6238a466c8cd1de13dae449816712093da61f08a429de7299c7794f678a4618342b04f659c4a158a7b1c2870c4a3a126ffc52d1bfd3d8603a840694070b1c501458387e2160a787c3c30e9d39ae1d48a8e9c530f9c49748af88fa22ba6decf0f088d10f6298850f087710ec21e43f782ce3b221b4c60719de0da41fb838f0aca0324714460d8c1a0e3a6b8c5191cd518866b88dbd0cad112e310844a9ebf0f9c5294dcb8a3e372a7aec3a51ae53b267648381070629ba67dc1ff06ae138a32ec53b19f619727adc3bd074a1d727acc3e70e813d5e16482c7140129a61f58a689eab081405a82248bcf10b424544d583de13542f3829a9be337c411245a58b8616927a9c2b905e933ce679853e87830f0450a45e78afa179a7a8c17d08a53d3e2568f189e9b1a8c2274f4b852609aa269c1ef09a53d2616884529e2f0cec1914e0b87ce290a6c9cf171c16364a7a3c1631e8b10c42294f43894638ea7a0c4a308ad3aee2518eba953700bc0cf4a6194c22a6a6fec513086237f279fc9f707ce282a79ec3f11dd928965128f2c9e770ed41dc83bd0e6d3ce62928562944b0edc1dd8a249e6f2abc1df8a1692ab25541d9892a9e6b081428f82329e633cc44e54f338a36240a798c3bf135d3cbe49f83b912513cb63b8873d07661d5a795c5190a3e146c4b14f2986763c82793c42f0956122a136c05900b609b2792c3c307520efc39a4f239e460ec41e28a189e471cdc1d6875c8433086410d80169e430ac41914f1f8a3234fa78ec4ad1c6937ce21784b11be63862713c533031610c4235461f9c4e158a1a3c645068e11fc30f4f1b87ee38d278cce0d0cb13c5e257847309a13c562358f1386820bba788ce85050e389a57dc2bd089d28de28c8f10945728dc23c847f145528de57d847d146d3c4632c8e3199fa18fc2778e309e1f13b43104dc5894a371273ec0b1026e39f2786c1ad1a2d3c2e1028d3e9e1333ec29d42d780720b5a783c43702e21142782c4a3184d3b36298850e94df3b34225481194de20441f3883a94df0fbc1f48a6e9e070f9c1f488089e033c044df83ef0fc93c061f383e90fb93bfe77f8a7107de20f277fc3e71dfb0fa440948d191a2233e46783ef0f5923461f383e90f491ebe46883ef0f5d3bee1f088008af715ec29e4ef987c226ea77bc29304d13bd625481eb09c92a7e54f83e114953bce55283e114a51a5e14386969c2338446504a9b95360f841ee8a46953729141f38a9a9de3236c1f088ca9ddf0fb43f348cd87be2332533c3df07d6299a776c4b10a4215826e5c2050c72372a466c3eb119929861ef83eb07ca2982775c1ad04d11bee05986fa9dd31bcc6924ee787de21da772c8cb07de1e9a771c3eb10213b861f5880c9dbf0fb43c84edd87d60fb43d24edb87d6226a76cc3f50ac13b5e1f588d09d4f154c7534ed587d6234a769c3eb11ad3b461f287c09ad710ac28d8d6a9d9f07fc274445d885e12c422e4ecd8b8e089a69bc52f1a6d3b2e0b38d739ae633b2764c53f0c7e18742e1844b070e089a763c3e50f5934b623e8d2c9d8b0fbc5244ec387d6202274ec51b1d393b060f584e29d7f059c75ec20504453aee0b18e3a9d730e941da8acc9d6f10bc25884889d6b064c2704eb386a6137a758c1351ce13abe7578eb110020f9c40c4eb187d20fbc5234eaf87d60f941f688069d5b208c1f78a509d5726ec1f787de9d5329341f7881e9d4f0d4c20f4ea58662107a73ec2871cf93a8e2588e849d430de408d83d69d3f0cc41914e9d88de14f274dcae907422b5274cc2b706720c8a312c6250cb53a5e49e828715493a561d288289ae708146b94dc58a923712749cd79044a081448a4e91827604dc3b64e399c7214fa730ce610fcd28e623c847b14713a3e2ec8dbd8a3236f2746c2871c113a2e009800b01853a261b980169b0f361c29f4e878ad6107a742c525050e158a6b3c56f083e0d14268415d82ba359a741c2830cb2348c6b34d3b9af234ec32c4e699cd2195a6c9c4731b253a0623f853a9cff028c08f4e7d8b8a349273dc47909a52ae656084af157139e625684b1157539de05c80b50db538e671c863e9ceb005c10d8e7386ea143a738c56b084939be1638cc69cdb12ac55f4e6b8ca214fa734c6410cb1399e42880b9158d39962578e188d9f02d405c86ce8ffb05e422b47fb8ffa11e43fd4e638a3233f2730c1390e51397e0ac81b293e704ec4f94e4987521d226a1c5251a85368e2378da28cc3148472445ef855617ba32fc6610cbd11861a084609c9f) (q (ReplayFast.packedGroup 6 0x582302c5150c091a1e55a8ac708da2af233cc5130a221e0405a878708da1dea0b0c3bd0efd053e28985110a2a058209dc6ab05ca02b42898515029e0ba409d868908de1abc34380b90cf11a2628a86b10cf602e4344413b85d20b9428980791fd21a4457683b502762b9c237868a8277144c288847308f204ea576c51315da366e239847915612bb628986b3956611bc55d46918aa2155c348468b85d2014c17285510aae1a2c03c8de315da1a461ab8ece8d170ba417285510aae0e640878d9b1b4201e42748fe915d9053e28985110a2a053c0b0cab511f602e4422414f8cfe1aac0a782e902c119fe28885150d221aca0b0c51100f233ec7fb414f8d563fbc05684f509fa15642a8855709f60d04170814f073e373c33f8ff50d1613a40ff816100f11a2e2888515061e0d5c03c868b0d6519fe2888ff908da19fc03c8ffd06ae21427fec67f00a63ff418b467f8a2219fa7fec5510a22155c03c8ffd1ffe022427488509fff144404781ff10a13ff62898ffb806a0b6a7fcc5111095053e170834100a602b42a885110aae0e640878255029e0c5c7f98da109d23fde7f88ff58a2214547fa846d158e02e44824ff58a22145455e80b912013fce289800505b5058666c81609fe3212c23688509fdf0ba4355c5110d560e0c54b46ab8706144c547847908fa2a5450386ab1b52382c5464da98aa2155c6d44fed9fb6137a6d4c353173636a46eb4feb877a1d7a3c0c5110a2a1e0405a89009fd315441aa81438286109a378c5150de21b2c05c87489fcf14cc1224fe5894210e424b43d3813a0f4a7f1c15f03593f860b38dbc9fbf3d6c3a64fdd82f2129c2284fdb868636827ecc4a309bd3f5e0cf805304b93f562a3855c87e70fcc71a460d8a4618342b24fd387c2200a7e8cd2d07723c227c7c28b0416098a790c4391f1d38ae25b8db4865b007c155832d1c560112179c33305e535d667482811ae92d7e16284448bd717442f5823509e20e42599ce250d392cc620f808b084504a60948b5f025e2cc2094c12902462cca729cc1718920494626479587c21e52067c099019d2bde0af81aa95cb02341ae49e5861e394a41ec3311e411dce18c83d484cb082c13240a38146036a09dcae515620ed457b41398276279439781390fdd04ee09d883d026e1dca09dc13d02761b6a15ec2bd07b60f5c79484529f7b127c7de431b89a20c6c7b74ea581360372711c0b51c4538c61ff8ea507a936f671884eb1b7938c6718853c9f9f04d46eb4d4f8076353c0c04fcd83fe064c03c84bb08d518861d486209e2f0abc16d4edf84ea08ba444cedf10ed21fe1a983168ac3146c2588560857b14241eb83db057a3c5a372c87f0dca0ed43704887910622241db86e690ff0f0c1de887e8c271b8c443411787f2045c2d486128ccb12bc23986649f9710e42354fc983fa15b47a184e909c2114419b8433098d3f1e01d82b09a3f149468f8d309ab701640458d5a9f8b0aac01485769b4f0c041968da69f87103c20b4fc181460f4a7dfc49309850c8604083311aa6002c1904fbd8866125a7d9cfb30bc53ed67da82449f7734a46bc4fb99cba3ede7128cbe9f6b09fc6b84fb38bae3eba7d8c0b91a493ebe10382649f5b0f0c7cc4fab822235a25f1c0e50539039e07380e517c537062508dc09f5303947c14f8f893a3e3a7d3c4a70ff9393e13b8e4e82e7129c0b9468b8a261a2a614c0b318513e9625b83229f4700b402a4fa18a3a0ec429d4bab975613827cfc27b0ab93e760458d649f37370c29e4f99816234fa6f8cdf1197d3e5e26384de8ca319446154c85991607946424f9580b201741ed4ef988622726299818b1e2926f677c89bd07d62722353c3df07d61a9a7b3c3b9074a288a79fc3f10845255614186fc8c9f128c71d817f0c9d24ae79f83e507d627ea21bc92b12a905ce21b817308a139a61b38f6692d325a44fa45278a4e39a27bccf79074a0ee44d84f9387fa031a77cc3df1df13e460db829a9f1f12dc24b4e738a6239ca68bccff1f19336602c805b1a2d32ce2518450994733646624c9f9c3e138a158c05d056130ee64f8cb3187606ec6514c9f993e06dc0de8c36993f30c40dc8c9e90b70a1c141885a99bb0a0c1324cd999b2157c66e4f8d9eee34427c5c00903553e2601d844e9f0f028c06c42b18562005a7c2c3f11c8538de7978c4d1c6e2f627c1c093019d3cbe7978bdd01e23192797c0e501ce2f82495cf2f077e24aa7bec33f05e13cc666081d9196137567988894999f14946ea4969935a0a044b44cbf85060a7264ccc99199e0a6465f492b924e24a41da892a8d5b14643568d349eeb3df462b415d834a0572792c533042a143a4d5cf7513553c8e7928f229e6f029c2874f31962206944d64f2d8a6a39ca69cc20f0422005a10ac215042e005a679ccf30e660f0c5054cf3877a0ed439b4af38a3233ca512c5191a7126ae4bb828b12450f065128f2d07822ab24d3c9c507ce2792396c9ab0962269a393c7270e59278e29a8375042e143a4dbcaf31f063cda487c283050e243a4aac95512910ece79889b713a60ecc4f14f319e620ee41da89b495e7290456583b315e53e0e1dc83b5144d3cce7428f330ac53e064ea83df13bd3df67be8c729eff0a043904f7d81ce2fc27bdc96d051624727bac2871e670a0c48c409f813e0284287415d9ade) (ReplayFast.packedGroup 6 0x54c0c3404f8a3e34f475e404789de088a007c00f0c0a04ec28985150de6011c02780e90d5e0f141e180b701621fcc40c82e91b522074412882108563a740b0c6450c2e198205bc6af0a2a144c37986051176237417488e111d2284421586450c2e36a433088e4809f003c02385150a261bcc09d851104d2013c377838502c1013e007813b008e09a405c804f07d21d32027c00f0276011c134804f054a02e4174873303161abc05780b70462145428986f31b7a059422c851305d62e1c0c385bb0ae60b045dc82d9006a04cc59e42a5801e04ec023826901721abc05780b70a2a144c37986050ea2146c215853d0c7e187415287551bda368c11081650c720f8c156836f00050a963a08b5f1b521cca146cb5f0e8109a628a85130de6144436486d90d8a1af41c2837b05d21b4c215851b0a7a38f431f82210c3a1122027c00f008e145428986f30a22013c1bd80e904d202e436c86c50d7e147c10282e91c7a1b4a034c069088909a607483850a2a144c37985110d7a05860b08c2884c31544345807882c3145428886f905d2368c37a40e98a2214541de80b501661ed2027c00f0a2a04ec27e85590d5e058402786ef113a0f1407480f301ea22ec134805116ba2dbc6ae8f8704d609845d842698a22145412e889d09fa156458b8b1b1f0e0a941358b2104c323a414588a882c31abc36483c501d203cc07a87f30f7e13f42ac8b2916ba2dbc0288f871aba09ac5d8882505161f3a027c00f0162012e1f78740808f14543788161077a205405888d8801f011c130804b1fde011c0278261001e04ec1348bb905f238545e1426982762ee402382610276144c2888515070a281c50a88bb141a36f47f0816310e6013c27a85590aae13ec0ce8105039a0e7c19f8b80808f0984071813b04d210dc336828d082e011c2c585fd17722f0c1c28413078d105e180830717690a3613084370cda04ec146836186022ee2146c33304c210dc336800f04d2038c09d85130ab214442ab8515008e162c2fe8bb9070a285445d8a0d078e10246de8fe106c2058c439808d176509a6289801b004e373a130c26104d2014c056824b021e003c09d85130aa22dbc146812316ca37e4172839905c2108c6f38ffb062d0a3607182f70276014c594801b008e162c2da80ad021e0a341cc813b16de2ca40b08815076a105a134c05304c20bdc071813b1652006c02384f70b0e16445b78b3d177e01940978da7065209a45e144f780a602b4130810f05ee038c09d801b008e162c2da84f702522d9400d82f7008e161c2cb80950c5513de7e08b6f167a04bc146cbcb1f862dba134c30f1771098627b801b04d20a341cc82f701c613dc023813b04c113de029843782762ca2146c26909ea13ec5d642698a2204ec289851507062a5c54788d91b7a009402982f701c62ca4023810304c316145ae859b1f0505862888515086d050e35386670ce1003e2a8855702c20954007805317360d4c6eb887f083e137c1578ff31fb5003e0b0813b02860a34134800f00f215442008351083d003e28984fd0ab213dc02c805b000a003c16c8bb916ca2e5c5d8838504c2182a33fc83107be208a19dce9907a909a6146867f02c213f42ac826b04d2336409d81430aa20cec20f835117010cee27c85510aae13ec03c83351c620cec1a1811f092a13940088e208cff144428a84370cfe0a341258f790276243c5d846918aa2155c270467f8a222b7c7b38a98851b092c33f84fd0ab23364146467f8276050c2a885570cfe343426f85510aae2eaa33fc1610276050c2a88695083d19b628982d2886f23bc2888a97017220ba0b0c13b02c10ece28f8f9a82c3050c27d81611f2a29820b0cd490d3d050e0a1869102c1050e2a8835902850586288824b086e09541d989b705260a1c5d8413b827619fc0b0866d12551a7e2a885571706137a336c513077211f41df8aa682c31ac4355813b02c20c1418582ff0f023fda0b0c6b10d5604ec0b0866d070a1a7c7fa8a0e8d2b0d4403c466d89fa15642a88781083e283c1fe8059001e3364350866d1fe62d8408986948f03144c27a84fb05a61e0420d8bad82060e7a3c0c24b04aa02b42a884230732043c0ce8b9f0526076c5d646b1827619fc3588cf30d5604ec33f86b10c0a058428a8a0f0f020e1439988bb01621fca507c5510aae107c21384e9080236823c0c13b0cfe1ac430281610a260b4c78783bd01e628345b5846f0f02283a787c13b0cfe1ac428885150dda1ccc05c86c48f0313e427a85510aae3e747e684e08d63144c1dc87808cff0584288867f0d620c1418582ff1fee3c3c1e08ff586a236ea787cff71e1e3fd27fbc513176a2c94313c02f0c4d3fd633f8d489fdf144c3134f0f8a26013c6e7c2d316451ac628883831429058635883830a2614440b046b18a260e0c358847d08fe2aca3c0c3c508fa1d3a358c5130cf3283423c8a1282c32ad4563847b142904ee35585130a22145409d82e90c0a05843588abd0cf21e0255ec5130a221a1a358c2e90c0a05842888da910211a2e2008de282c3144c35883bd0d1636a40b087750edf11cc3bc468b877a0ed4345846f0ed91ac62898aed1b521ac42378f0f154d1ac655483c30ea119e633c88fb08da2412357c5110a2a239c3ab80b110451a2e1da83bd0edd1a2641180b50f690586576847908de)))) (q (q (ReplayFast.packedGroup 6 0x192e68f86550cb6170c2eb85e90c9635e239cc3f10816031c088836e8c9732fc3258cdc8e2f28341de87388dff11ec23c8a408d5b3d5c50982c5149d1a4e05880b50fbd194e2b3862a8c5f320406b8e0e85b300e474582d88c23017c3c58c69037a31c2307c2b905dd17de0048011017d179e3c785e7016602e437a45e78ea202c447045db80fa01ba139c56f04e516e625685e68b5b0284744448b8916176c13145ab8062396a2d2c0b101f2169469243fb8ad60fea2c4c90f123d161624c84d9867a3872248c28119d234cc14f4091812228d4248847d08ee2bd2248ca351602110451a8f6c891f11e467a4463894206a413b81d288ab0a04208c13707650fee2a28de887f33af46948e8487a310c47a443ab826e386a1cec57f0c8d0e6e1f589f8872f0e5c05980b50f650e5e41080b111c90dd61ba88170162236a1bac0b3016a1eaa1a5c3ab06960ef41e18a8c86970eac56883ab076e2a5a18ec31d0ee21d5c1d08766863b3f7c1da8e48854708147cc42678a2a3e7a12fc4a91f7908fe11a838d1a6108de145820b01960ec43564219834a3e3a0fccd35050e07863248af30bd212a4760829a82b712847f281cd09521a4a0a0c4a10352126206cc09d023d034625381791c75033637f8873050e0a2c38b40b789b20802048ca29146628b451e4085897e131419e8498800300046048193019900060f28c0f03b230341518001180202445e780d9180a03ac0428141180e363c2c285b90b3607946078075165e2cb4118823f046e034405b838b08b23d4a0a0c1d90332303206cc0850112033660681db181e075c60581dd183a0764604823b19f1023e1068ede809303346a58d8e800302140488bcf02b60224602800101ee305a000c08502b6023c5978b2d000214d40248c0903f607cc0ef80d91816084c0f38c1d0c5e0e5c28740d9809230240f28291181d01261208001800203640248611010a056c0448c05011a3054047838b01222f3c1cc8c1718320fec12a829302820a2460740498b0a02140ad8089180a023460a8091179e305c183804882b730340fc80011aa230340478b2f165a03541cb839d02b6381c0f0408f80020384042808f182a0234606824103f1023e00080e1011e30340c9823d18120794607408f81220d1400080db010a07ac081808e83f3076460441f7866619bc03c4085810a07ac33781f700f102166068085122619bc5c1409191de076404841f7981a0d040f0c1dd183906562198454823312840ea40ab892606ca048c197181102160c98c088087118c234850e8003010c0008b2f165a024460980ab010a3072055c0130022381c233848f042e02aa042c08500010246000809112d2085c021800100262cbc59681e903c230746058467092202ae796892081230c6402180010026001c00680111c0e30746e88c1b03ba30344438d45031e065460a8c07179e0c2400e834b05b63042021c00100863074042c1dd12a9010e1a08d8b000300340088c0903ce07640ef8c1d181a302c4b88001035a07e426140019812077c60581e5181e07dc1338013001a001c10c897103ce30740088b2f165a12440008c1900860dd473a839b0155010e3298379080d000660481df1816079c60e84931826121c0f28c0f03ee099c601825f03b230340068971010a2f3c6d08c0511f23054048801308220f4408c85ab0b5a16242fb860f063a0fe4000838b1e26305c17b804283ef30240ec8c0d001a25c40f28c0f00f2077c6058011035607dc14849719812079c1a08c1c91f3079c60e833711f1010e07b804282bf057c0d949698476303a4aac193181924861a082f49227079c60e40a5814a3cda151c2a30525012607b80488ca7124c3294085810a01e247cc1d903be30345c28c0a856b0ad470148ef833a30321a6c4cf0699221e33784c9099630546a28c0c87830f0443fccf31e760f141df874c90e30ef41e18aa686f712940fa837a8d9b1b241ef86cc90d32734141899090c725744f682811345217642e8921051625c242ec2870506245242dc85b10ba2194145887090b7216c431828110d121ce37f8f7f0e5d1bfe37f871490af26ac4b4478b8f1606ec0db8c228f17307c0dc8c6a8dcb274c3f680b9116d1b7637288868d771bec3ac45f98bf21aec3c980b50f151aee05880b310ad17e637086bb01721b721a5c5f9064a0d2a3e8c52d0f6312dc7e5478f8da6207405a87b08dff255437f46fb9cee1bec3db478185060a1c4894087810e3e8a378c94b13320a044ea46e9933a253c14089da8d6304dc7b146af90e60fb43c746ab942e0fac50246a78d6e0b4a33bc3ed07de292a339c30f089d19c63388059074a0ed43398f930ced1a866768d2319d11a6e34d8e528d1705f47a1466796663972315c1f509c1182e25086988937017402d849a8bfb081c6f845bb89463f2210ec21d0b762f440db8bd48b7706e40dd8be68b2f049409f457380b6016413a8ddc843b2f4c5f281bd17d5005600a8013043913de7848ca0889311241f183df0f9d11263e883ed131d11161f383ef0fa510de02d805d1b29104e0d482771c9e0f1e0e9807f1aa50dee13d8175039908261418f65197d02be10480af04490dbe1418fb3197d0b062a88426854b0b24650426987fa107a0c3c6e90e0a02e435f413b8aa2155c27440e99ee223dc23988f8816f) (ReplayFast.packedGroup 6 0x30c40e18191186e077c619414b880220e208ac0ff000207140e387ec807f00fc0568399021d02265b0814b0fdd017e010841b00fa038c204838b00be045404485a1019e0a4208ac40900fa106c010805f012a038c08e838b04ee09e42d985b10b5e167c2d480cf02aa048c0e480d5020a0a3c5eb8bf1038a04545f641c997ba309419081c91b7231e46368c7705560094206819718dd0226204807d0836008402f80e301120a460aa8123027d05565f0810518c9022604a80ad0042106c03e80e30812047413b82790192043c0448155064207246dc824b032e0a3c419813f192e32347e28c9482ab04440aa4089815a0444071840901120556616869b027d022605680c9021e038c204827704f207140e4824b032e0a3c4198089027e3232044c15502a632a202fc0e3023a0e2c04480cf0b3e16842d9805f0522042c5eb81c503922fb40aa8be8852300040e281c918a60554628405f8112026407182910216313402f813e85232f5c19081c91b722fe45f48fc517e9017e088869b064207246dc8c5d18a23f1462d402180fa038c204838b036a017c09285971b2e16cc01080190b3e033c044c08901fe042c5ee4089988604145ec405f88360e2c204805f0222038c04480cf18ca041407f8be10d363812044c05f0222038c2ce80890b22042c0ce819b0d3632440118c8c82970a2c3dd40898b3e16842d9858b0b2e36945f0407d84ee09e41488277023a192c090840104f603043b5866504f215642a785550ab6100c213814b00fa022435488a90dd60a0c3d680b115d91eb61f188b08dd71eb457186ea9153076c62a440384ee0474090827b0182100c34d883980ae020403c48338246324c0f28c8e8fdb314c0eb8c548fa7119c178835309891eb605880b311511dae3e98665023a09ec13b827902421fb43d6883307c61daa419c1370162277c08980c118911eb63f687ad04ee047409087d30cca09ec64181130ed602c40608c4c8fdb047413b87ed0cc91eb6332811d04ee156c2a7855904f61f4c0a5807d0f591fb61f1899e8f5b048406087ad000204b462447d38cca047413d86f987c623d2332c11d04f61be413b811d04f209ec3f686cd0cca1f4c700867e8fdb1fb441947ff8ffe11f4423454b9662152a3f6c3df10491f9609a8f3e8fa7112428c853f0c7e170c6bc8b09147a0f341ba47c187c62a923d5c29d0bc617942e186411b8d1e0609b8dc28df31eac1ef87a68d133bec40b46658fc60f7c3ef464b8ab2153c2aa855b1662052c211461993a60fb43f64445904a0fac409441587da23a2205c40b0d1202cc05888e688171d5c36c80b90df104762aa811d1f260ff46d9841f1ab6108a08ecb3304f209dc13d811d1dfe102c1f4881107ca1f3c20a87de88170fa43da840b076a1e9a08ec27b119e09dc222811d0a6a09e459985311dfe18641f6883b0fca20dc3e08665160e20e455e83831af1186608e853504f22ccc13b85311dfe14041e4838b13962ab4554893f0f02192c1f880c71fba0444553846f0c311eb605886ba823b3bfc5c1811d04f23c0208ec11d04f6234208ec277023a0fa45d5411d86e204741eb83f10f5a38cc1418207176628f432a865b0b8617a4112829d0706048c40c47ad84ee11162228984823b044408e83f117063bfc13c827704f61eb41f483ed07de23743e989ca91bb09ec46e47d3976626123d6cbad0f5a1f4c3f28bb39c6635fc5194bad87ce1f741f287a717570f9c20a87cc823b09dc08e8b8586e20e7a5c1cb3310211e861f383ef1071102e3da840b0f6d1e7e140826488170fa43cf840b0f412d8614182810f912cce13b8eaf0a5e2b7e1b88f9307fa2b7a597ccbf0de20a72596c3ed1d8d2c5e1f687509623313c0738c668a431484258820896133a3c519464b955e192c49f4b078a4a0a2c6b8853f07e218fc06385d71f552bb605c872495c72b8c3e780b50d812b8e05c80b10e35192e140820b0c96397256fc11d073d2af614385250aaa156c2e085c319de178c2b1829b095207ac270456593d226842b28b0293e72bc44f98850952f3eec7194a8d824632fa520c3ed0f9528f61418d70946b2adc431c3ed108d217642e886294670a0c7d7499193220fb43ea432983be098a033c32900cd28b61458d30929f147c28c894e84db09b468e41cb8a42072a2b2c13d0ac928a62918ed894230c246d840b7811a02da507caed15790cc61988de693f30cf47df45278a6e149a26ec49f09b926ae24e8e2a933b12ec7d245278a32149a39ec7710e79263e1da8f5a8b47168c7c14971970612524b4c313010f042c0434955855e355a2b2ccbf1a5e1592490c4a91c4d247e14088ee92271744119435786ae23e631d831691df082c14a48e39c1a14f246dc4af19e923562578f628c9f193c782488791c6235243ecb3106ba107a439cae3022621523c7c78f161212c4587478f895a12bc583445f961a2c4c2558b10839710bc258845e836707540e5827703651da654c83bd0ed11e2e26284948ee31dc41d6887c8ee31dc41d883bd140d1dc639983a50e691d9e7f684e88c2318443c58c208e73092c12380c08d0b060c68c4447895e3c620cac49f0329011e0b3861d0b86011c22344eb885213ac342849688170a0c69a8d710c92102c3b34565878634d220ac2830a321ce42b28d710cb610543b3c5e9197d)) (q (ReplayFast.packedGroup 6 0x1be61f687fa8dd71bac37c47018516082c28c8ced0c7e18f42eb85cd1f1e077c11946ff924e0ef4380461194621bfc51f44bd897a01e219cc4bd067236d22d2c1370b49087630880ef04391c4e03a81488ddb231c37683b11179005600a860e89ab11e426a47078bee08ba37dc1fb00f11be63f983ef13ed1bbe50483e113ed0e6e1ef839a85930b243f846eb87da1baa35ec23d01bd02a605483d88c371af45094387840e38441c3861a8ca712943294069885601a2375c3eb0fe11b664968ecb10e91b366e983d48d7b0fac50046bb942a280c517425f8342097a354c737049624a234dc7330496249a1a3c56b1d65036e1a38e80814b029406d466588e6199233fc3fd187119d61028525050e3a1432a86571ec6170c2e88d7b046919ce0be8e568ccf0a047c88ce88ccb146c25588e28c9715ac133c4a504cd134625584d08c4b2bdc24c45d592f611f44c34325864a13422e7c4c9099e330a2d9ce5f039916c65158afd14722c3a02cc05900f116be2a8841e8b5314744a7434b894a2e6a18ec34b0639168e2a3850f0b430de41bb80168387070c1cf414182820cf46e0459f86b213922cdcaab15e22b6c1d08ac68b2f0fb4563433b8a120cea2cac3a5144112263d0880f07d229b2067c05b1a19022606780890fb50c9619284888ae333b46788e848a9f3df4685445f87de0fac3f9441593fa0fbc3fb440381961ea21bac3eb0f2107de0fb8eac86df0e5c36b80b90ded0ca61f78a5284130fbc52141f787da3b8a0e4c1c903ee1c4c1d2870683ef0e9c1de894c83931c1449d83b11291071e67184cb197906ce5868b1308da2c120bbc891112611b44464041803603c402041738f1e117a0b6c6251cc904fe282850b08d50486238842b16bd04760fa81791cae15542ad81790ffa0b740b981b2822b0a042ea879e8043008408e8a6081770f9c40540959a021252010c11d071609ec13b8279081200840e381f71c0205b408a828102ee04fc10481210b62175c13281c9012a0e0c40b4095850216c42eb8265012a170c75e802504160e0c05d83cd0ccd02ee2aa813501e6108c05d83f10b2a347c2cd8fa8824304fc0908383104904861c58555015a082428f8281051e16bc05c85970b9e178c31f8b2f02263cd414d853d024204d46b0818303d6109c33a81631fae36e450b82ff1911082610484150f6d082614084090b62175c13281c907061e9a0e4c11302460dd433385a30ae104fe2aa838b080604fc56580b910a904fe20580e3027e0dbc33385a1079a20c209fc2810416102409a842307e2397468f86551f52175c2cf82650b66168409f417782da071c08a8281041609dc0fb8e01023a09ec0bb8403044a17046778d4719d20994439852503c63cca0bbc16d038e0454140820b023a1554700827b0ab6147c0bb85a9065207243258135197e08242a785710bca0fc406485d1083e342c119835305d219cc22d8f7111ed192e33785fd99ee109a2d8c5550bc6195414e87e51c6516a628f8281076614f409a863f0c7a108c2eb8cef07e2099471987b7022623d2194c1c702da04540bb827b065211fc2398479118603444604329838e05b408a81770b52147c140820b0aaa09ec2d8847d0bfa192c71983f1084604d465f85e306521792325c8fd01a2240a2fec20b0caa195c194c5d70ba20ca411945b1838e05b408a8177023a09ec45f45a984f615542ad846f08ee2314460817903ea3d040b98e5705ba06ce6dc81b282ef0a0410582250b82170c2e685e31e6a076414d416d838e09ec0fb8277023a0084700816d02ee16c41f885a90bfa2a5c3e383e312a117f62d4864b017217f44a48123176516c62aa8423026a16c42d485fd0c970e0c3df45fd817224f4089836e8b6317f42d445af8416170c2eb822504ca044c2cb45a9913e0f8c3ce45a182262a8c05c88f28b3b0a7469786588b2f2a9405c88f48a9f0a0c2fe829d0bc233bc6a0840283ef092c010811d049a07dc2a786db104a0ef442a454f87da1f02148c6fb0d76209405888e883ef09ec08e8021038e045412681f70816192c1f882831a82196c2f48cbf01e604c436641f7822a071c13d8279023a0084126855503ee0fc42a541f78522100c0fb840d8dde0fb435e41f7877a07dc3d3440391e60f8c3da4291952e0a44190c75707da1b62148ca970bfa04dc33f41f7850604dc1f188f31f6e35020e4c6f90f6d0316009800b0189071e13c811d137907164d9847d13b9070e21181030a9505560b98f4c80fb29044b640218042092c03e4115823a09dc224402180fa008413b811d04f609e40da8e010229052e44b87b90172243208ac555051e109c09a841f07e2048408a81550f9624244528d0912f2081428f814b1ae105560aa816d92220f8c3dc41558cce22b44d687db040a382428f816d1a7d045609a811502aa0a047048c8b1f7221ca0aac11502aa05de4a983e30f9105b605c86f082ab28f414187c712a2044c6454115822a249449187bb113214646b88207029734fc05c8f7a822b04247c0828b1a861b9462b40cf81122e72010c07d049609dc08e81210042033c13c828f03263212067c07d049609dc08e81210042321c13c828f03b6322a010c55500422cc40fb405f83ae32da01fc16d02ee005a010c07d0836008402f803f01c60e2c08a814b184a033c2d0858b1b1e) (q (ReplayFast.packedGroup 6 0xa8617585330f6215ac1918db30cde084c7f3807906b213a473f883e816f07ac0fa80b71d620a8215dc99d04db36cc77940fb81f20404299818b057604fc13680fb06cb0fc41cc8fb481f703e40c58f770a1214cc1cf823d0cf219bc07c818b05da3ddc284824b171614cc1cf80d708760884064823119460e3c07d8cad03ce2bca07dcd350c8e15fc1b280fb060624aa1c7c38f07ca1d3c23e869a871f1aa423e876c86cb04d414c8c990abe330a15dc4a904da0a24579427186e20aec2ab855109d23a7c1ea426d82021fb41f2875c844300ec54d410185d203e629b8249020203e412582470e5609b411083ad0dd909b645788b2844319e412480f90202092c123872b1c8a18f43038621073a14641c9856b031608841c7835109c607ac21281351b0d088628c872b0cf214cc3d884a915e609fc14183650442152410986371fce028c13682710ab23f8a110c8a708fa22aa07cc101049203e47bc86790492040407c86f90726062c125839d07ea12a4110838e87eb34d431e860719de0fd428c8af31e3609fc0e283651a220f521cec3f1144a12a419f838e81f3040429b80f906d3092c39e40f9820219e412483930316092c1ce80f909520e3c19f822186a21c4c73840f99a6a191c2bf851915e609fc110836901f21fd423e882a86d31cd423e875e844319e429987b104422bcc13f8d350c8e15fc28c83688443146411083ed115a3b0a1cec74d0ffe20a405881370f5609fc28e8e45073a03e21c7c18b0a6613fc09f846b09f2183a080c101048e078676e8ee482030924125853702021c9c080867904920e4c1a5824b02ba14640f089cd10da1c940b386931c7107861f687e70fc220c4361415d93aa0fb43f741018cf209241c9834b0316092c29987b103c214e4371810104fe05743658749151e20540b380b1026e1714113415d874a0e3a080c67904920e4c125834b03c214cc0c583530dc614e43d888bd0daa0e3c3a48a8f152620540b380b102ba29bc4c682bf04260c5c6eb81011fcd0e3e1de876307ee1d7a0f0c67904920e4c1258353071e09fc45c81e11a690d2e0fa834a8dab092c1d286cb8762012a1c7c8bd0a32062c1258d350c8e15fc1c786cb009603e440a46cb8d9622b407c882a8d971d7c36580b911510e3e125818b117a34d4323857f0a321b541b4c04b01f2206c69a863d0c0e14641b2863f0b8614cc42187cf042618dc7f383690f260324051881702ce0f5c11183f109e20e3a025c04b0d911b5669a863d0c0e18fc28c86790a66062c3d883670442388c10188971fcd08861f683671a6a18fc28c86d50da210b4454863904423b2245ec24b117a1da63b483a507621d6245ec24b117320cc28e8a3511721d6441281370162361c0ed87aa917339dc454483395320fac52f47b385ce2e2a395c8bd08fa23aa367c8bb08fa237a310c8c908fa23f21c9c393048e23421fac9d708fa26c21f3c9e108fa26d21c9c3e70d9e271c1fa83e70d9e272c0c583a907250fd64d383e784961b3c39587b307ea0f9c566847d14310f9e1f3847d140d0fd679186cf03160e4c1fa847d14150fd63678aa6872734d431e860719de14643108a2907ea09fc1c9482995ae11f451147ed95d611f451347b38e561b3c3aeca1708fa2ada3a6c77d08fa1cfa395c24b0a6e0c7412586cf0cf2062c39585191a6a19242f4875d04fe08f4579829d053612a409a81eb09c60c4c0cf81631c723cbc7ac874c8ebb34d4323857f0a321b3c0c5814d0f66382c414875d01f302c47cc813701f2080c41947b39a6a18f43038cef0a321b3c3d988190e721d34058813718991ece0c58a2907ea0e4e254813f1fce03241c9472b8d9e3d7c55746f9937211f44f646cf84921fb41258247165a263c0a6873907ca1b3c4548c4d0a3204e233cc6790df211bc23c8abb08de11e43d946f98e5619e423e847905d2284c23e85370df11b5e1f686d6909321241f68aba91630fac539483f8ab609aa3d9c3ed10911cae39587b30cf211e4123883e8e57092433c84790e56092c3b288b908f222c43b2472b8cf211e412585950cf21ecc23c824b15ba1cac1f68e450eaa192409b85e91b0e076c14e47b38cf211e43d9882c91730ef454a48b195ba2a54456c0b5115314fc71c8d3f0c7e110c2788e4c8f6719e423c824b1152091c3d948a988f21b5c1d888311041210e1d888428e571cac4e8883186ce02d428e8e450c7e180441848439c8a19242f4863d19de14741418d8103ba158a418c8311c7120fe1f688e49063110c1c44679908619e429b88a9107d19e6418883f08fe19e241fc473107e11fc3fb883185d220c4421c84307da2aca418c473106220fc29b88a987de29ca418c249106122961d883a50e9d20c6418889e8c6f084c31b8244913f20ac1f68a8e8c6f028c31b43658a660d942868245112f03241c84831831614cc12582471122237c4e6874f0de6206c55b813707622b3c78f88310c8e080c13f857f048a032407c489187da3b0a439c0a3048920e679e83d4906703247f343e787ce2962418cd350c9217a457987fb89960a6a3e5c7cb15611fb67818a688f970fb441f47c19d0a3bd4778443d8b5a3b321b9c37308791eb604e80be8cf30fb433c47a1896e376a3cfc3fd17091e3e2eb812704c91dae2b584228eaf0fac45c473187d61cc239bc1a109d5) (ReplayFast.packedGroup 6 0x90c1228887116612cc74242459a6a18f42e68cef040a091474281e71a31091669a863f0b8627347d887e68487250411dc3ed0f85027e04f80be81af10c41578f14817708ec0cf40b787de1fe2053ca5d07de20b2052c0d7016e02ec052824501c6029c72b817d06ca239447488d908e60ec412188e086cb02dc0538e5702fa029422984731daa09141de80b7014e395c0be80e3014a02ec7698243816e395c0bf84dd08661514289866f0316389c25482af15e6085413f82431fcd029e05280d7016e115c239847f014e091c47083651175029e12380a508ae11cc76a8457014a11fc05b80d706ca1d5a052c0bb016e087c22b8473048a038c0528e5702c6029c29383f30a7e18fc2e185e7044d029e05b80a51cae05fc0b1849f1e0e10cc26e8545048a115c05d85130cde14cc0c58e27095227941578679042a272479284610b460c44053824903323f9c13f839d07ba38dc579813519d627521eec0e307623da43a5439d816a0ef462f84cf18a9029622b8473014a05461ee839a814b0914071845708fe087c05d80d7016e144c29b85330862389c1b281af1bf6272439e8341014a002c1578e8b00aa113c1248e3706ba154c0a8841f073a1aaa122c24508ae11cc05b86010c4a395c0bf849f1e0e10cc26e85130cde14cc15782150496168c72a4601848a115c23986010c4b092c3a8460188fe035c05b836504961cca122c4570c02091423983dc848b02dc72b817f093e3c1c21984dd0a8a02ec289866f0a66062c71384a9055e19e410a8f250b46092c053824504fe18945798ef28c4b0e943a583e10e85180622b84730c020fac12587448c1f0fac52d460181ae02dc300836583160d92300c47f04961cc2244c0b5077a38e222bc0d7056a114e06b832387d60fb440742b5949e0fbc41042b38b420f5205dc323016e035c34d82b301760ad42398452864702dc15980bb0d521ae215ac0d7056a0c8c12388e4864702dc06b82b301760fac1ef86a914c90ad605b80d70d360acc15a84730176122419183bd08a50c8e24482b508e602ec05b82b301ae1a6c19184538d522a7a191c0b70566035c34d83eb07be29fc05a85191a6a3c7c71c863f09e2058c3008389057e115c22985530a1210d41918a62891302dc06b869b056a11cc125860e856b02ec05b824b01ae1a6c337848902fe05c44248477056a18941de8a13149e0f84550837107fa18ba15ac0d7016e1a6c159824b1092146c2448163043e12fc15a83971c710ad610f82b4891302ec05b82b30496035c34d88490c4a12241de8a4f07c22a84354ce991b65122628d853f0c7e18f43148cef0d522b245608eb71dda0c641e584888d5314fc31f8601016a0fac1ef8d3f09e20e2415f845708a6154c284843506462992312c6d70ea912266d98aa0856b1d543c48785096203041b78c608177035c05b869b056a11cc05d42b581ae1222159c5350a2619bc2a28433093e395c26e863b1fba3c1c34a8fc7056a0acc10986248d37144c2188e2705d606bc17689e30cf2127c261469582fe05c400b46798cde38ec783817f002d12e675b83f10ee50c8e6d98e3106450d96218853308d60b9c2614155894e0552121c2430149035e05b84a31d5e035c5cd81ff06a60d1c33787b3097215ac1b28f968c8f0b9c03c43658686107a06bc0b71d5e15ac251866f01ae13a47ec81ff097202dc2518eaf0ad6035c7ec864f1ba6131c19e864684731bac23b867681af02dc757864f094619e40bf856b0d2a138470b85130cde14d41b280d71b9238b40d782391b591a561a886938cde2e2a33cc0b71d5e193c2b584a31cae19e416e84e106a2131a33cc0b709461144757864f1cae374c2b586791fb23e5c6f0864786860f54323467983fe3abc33786948c8f1bac35c8477153d18ee28985450866278a31bcdb91b6e01fc64f454f9d2a20621b2c54f1c5a0abc31b40bb81760d9231bc4a31c5a367c228460f962e1b4a2a7c4350a9d175602888f88ba72e6c1a385c583fe12e205bc0b70ad915fe4528feb151d15b6448854b9d8a206a27fc6d107da1d3a21dc6f301820004448881b1102018452443f580e201b418b43f387e62a441d8875087e70ef41d2876087cf0d4c2b58dcd0ba618ea05bc46f016e0e6c05b846f07bb0fb41cfc3eb10150e6e33b881c8733234c1f588e0872707d4727438f80720b6a1b2c83707da2aa205dc3e901750cee0a28dd6857714241ea41478ada19bc6ec842707fe051c03c42a1893a12dc26f42719cd62a9a0f4c1e903ba32e2051c0a3188d040650d83a5141903ee1f783e1102d03e62b58a8b053902de124867901f2092c08080fb0a66062c3d882eb05da0c8c6d980b704e20f141de86ee84e339541dc839a838b377c14e40fb816e0404125887e816f19e407c810103160bac29987b1016e03ec17683231b6607141ef826d935e11f44e640fb82021be4299818b01f219e408080fb027e0d947bb83e70f620f7419d81c481f704041f3867901f234d431e8cef095228941f983f1038a0dc425d818b05d606bc29987b10cde0e7c5c5823904e102de07d80b704da14cc0c580f90cf2092c09f83650ad6152a136c67901f2062c17682eb0a661ec4191826c816f19e407d80f90202062c17584a909760aec69a8af3144a192413f828307e217a405b82a10baa0fac434847d12f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4e0658cce8cf3251c1de87108647078419184578d9611cc0a843238cf200847578323014a1b2c1fa839b08ae1b5436b86d30d920ec417488148da70ef436946d787da0fbc3a083b105d2290a36ac51f073635cc29f81630c7a38ec6778553083e0fc478e84448da70fac3634457814a0fd428f80530d0a188422b84448d0b15bc6be43d182fe0f4222bc205095a115c74283f903d6195c0b1819f0ba21a12367c3a510551b2e03782b48b2b165454a83bd0ec903e607c83b507861c1235fc6b90d5719dc1f7868987c629122d8c0a512b611bc4af432380de008415a84730736078419182e902a10e6e1cd8ee1103d0e6e1f683ef14990c8e03782b50042111433c84ad06460c3c23980a507ea0e6c1f5880b1e8e16c21cdc39b102a3d140b18d7307f20ec43ef82550d9119de35c8688864702941fa806f056a11cc01084450cf20fb41f7867714860c3c7a281631ae60fe41d8862104aa1d0215ac32305691a8655983a515a51a6e2568af88d071df438582870e5119e603786698cd2152c23c82b48cd30c8c23c88908ccf02944a38479128118de28f851b12ad16ce18b82e305b50476068811c80df0084037834b1d5d10ee2d9819e84e33ae413840f98e120ef449f406f804203e4757856b06a601bc251834706823e5a037c06f08890cee55f83bd0f0501be037833b01f23abc010863704a20fde0a48dd6855f18840fc83f480df0cec07c80210c6e01bc157843b08de02941fa83f707350abe07c8eaf00420d4c05285370cde37341f38d4f055e0b9416d80091716138c7038fd68677093c01080f91d5e0cec2b5835303fa138c254841f07e238d432a85c3014a0fd41fb839b08de3ba43d746379c3e33ea10dc21b0c6d193e55f83b515dd18de13a817d1e1a02740474105820a2572312c3dd0502189431783eb110a2b1472589988c5f1d1c52f891f1315189649289db12f223bc39742818de20fac49c89c50502262a0a3c85b028e07e4141890b07d624320a3cf7b07d6051c48d4583923a0fac48d414787d60afa07cc147004202941fa8eaf0a3e0d4c2b58621088a0a1c07c841f0b061782222c44506530fb419446219d560fb41f587dc8c231c141f686be848b0fb439240c98192091210cc86d12da08644e742bf92d608644e14147849e051a153c20f0e0d051e01081470a26128c7a1816305d20a9a0a3c0a507ea0fdc77280211d5e0d4c05283f5057e206c3c988011d7e0f842e188171bae051c2f181351d561a7441242bf814a0fd41028eaf00420d4c1f183ef148a22245248a4d02ce112c15f8dd7028e0c5c6e6805102910fde28f83ed07d62224404880d07ee1e92300c35301f10a9e05283f51d5e0d1c2548b9b06a616c415388250f4e20041fc83e11d56051c40b42a79d5e15ac1f183ef148a294c465854707f2157475582a71bad16c61f683eb10063d743d243f587ea16b649783ef0f7d0fd61f683eb0f790e7e40283f480430084375423984f612941bd817503ea339c0ea819f04a200aa010c477004208e41cf881c823b12940fa811d0ffa05e431b81d48977175c2f48666896700ac0cf43dd92720fbc3e440218dd600841ee847f0569115e1438ef11c4a37aa1f9c0c100010f76375802108fe0c8a136c5c10b9a3462104c3ad04122052010c64f00410916714893e848715ac75740c987da3b42010c02101921bac23e823b875a0ee454740c987ba032411d82450a963bbc143857119da19242f481dd0535032612783dd0192008405285a9048614fc31f85c304da1d743108fb1108d09b61f9853f0c9217a431e85cd0c7e170c78584571f6209b40988e8c88af08143f383659de206260ec8d18820b27b457f888f1346069435040c987ba029401085a904aa090c3798f0b07e50086064802107ba1bac12884528043032428a8105004219bc1b2845702ea0f74518847f160612940c444578dd60f7406480a50a6e11fc22b85b112b6093c259445786ca032428a8105004219bc2528175031307d41bd81d50056067c0c48e5f1ab2083404780310b5a010a02cc08b00b10d9612880c986ca03243ae86210e9a115c052841512b9115e052847d125a105628f82050cd10efe1618a7486cb041429b866f06ca1d7431083bf136e0ee430884a503ea115a1dfc863014a11f451d892d085a147c454837f1b950d96082836507ba0efc375847f07722aca1dfc3dd094a07d420a866f07720efc55384578ad6138427484bb1b7508ee0528941014a08ea082c105048b1d741ee8862820b115c08284570c020912259c4b313d1180605283dd049e090c3128601096609b2312c9e70eee3a3409b88408c0302941218eef096712cc2b8453992b212cc579445784a20916064875d0c42091429c83b9146228ec1fb8874848b188443180a508fa1b62064c245019204161ee84530e2d032608283dd07e602941ee8d350c7a173413f8d7107e22bcc254853104863cd410281830d0611ac0648d0a848b09141ee86eb0772152a122c3dd04aa02941f9824504850f7623e86ea820b1bac082847d07ba114e1e283b90e9d0f7623e83dd07e73b5c36743dd814a090c10285190de634fa082c365020a1baa1cec3eb1111041629880a508fa0ee417f830b077e2504553825504da0b4c524828717de04141f0879f15390d9637580a508fa34d431e8cef04aa) (ReplayFast.packedGroup 6 0x184616282c714a113562ca84d50afd17c6308844508921c0438d454f8e4e072414387688367153c0d945eb88da1e1a2c2c443027912ce2c284b2804b009405f459f998a2fc41818cd0850318841408599850e0fd22cbc00303ed161623f847d0ef115e600188108aef3c8421c89ab096e345a2b8c11f1e95153e36b847308f22be22a6c3bd0435122e10581a5834a12c4245446189561a6a037c46100dd152e53e83ef109514e6795853c89b70f0426d43bf877e2aca229c88d08f6224a182cb1101e203ac62243018602114c18582ff060a2fca295c6c507760f1441143738a8a10e41b944db86b60b4c26d44f7893a13a21b9ce7306e6005a271ce1d0f150c0622984e306020be45fe44e397ee0c1c66b44db8dd6114e22984db05f60bf45ff44db97f60c0c67040e781ce2f7a26bc9a116061de44ad823715a512ce3c3847b0ef5113e2188dfd0a9a113a246c085092d028e35e80a288af326c5ff80eb18f5114e66d8cd506122fd2005c013001602fa037c06f19ca33042668ce08797069444143c38b2e21421d6c53501aa1e7a1cbcdaf1bad0e0e344880086db3b9c3c9436b94620f143be4285850a0fbc3ca42858f220f8c43c42098fce044c4ee41f9894a07d40c584b303a9078e5198a8d1af1000e00183f481f7058c6de400380060e6a057c05b00ae074a001c0af04a207e410480af1d5e147c01086a90c4214f431e8cef00061ae40f080fb1d76013a07dc0fb14a63a8c525400381c600842b681e10006078a104c20904a202ba104c20903c108ee4be83ad131908260fc8021015e08ec142836b0a3e14f431f85c31a4a0db41c182090dd50db602781631e860f9a1b5c51f0a7a18fc2e182af07de3ec452383a914850d5e54a83ad14250a160f081f90c420084027816304763d0c1cb423b815e008414281e10a3e14f431f85c301c6000c2a58fb10d9d040611d8100850b188405781e103c70084071856d0a3e14f431f85c31a4a078c09882851c35078e28f865d09ee00a429e863f0c5210b42e18d2502ca372c22981e306d60db4321410580e6080207cc07506ad02be08280f9015e35b438740f9815e18440578105004214dc1e283bd0392247407c86ff12960ba44a186590c7a33bc31f862909623adc7768cf506320f2c6d98e96815f02bc165c449009502be0828021078a188405786eb0a3e008429e86490bd211140fc8fcf0d3902be28f853d0c9217a41de83c3103204dc34e8aae804b02747a540038a3e14f431f85c31a4a013c0128205085a38440b2845707da18e405783ef07c60ab42bb80030af217c41d682ca88af009429e863f085a38440b28639012e0ab42cc864c84bb151c325410587ea0e6c12e81050c420e5e0a8857108890dbe1b783970ea9114e676863d0a3e081436543cf865220920f1c029085a34940b28dcb055a025c2bb8579079e3dbc0f1848c88930fac1f686c6887711244e34425884a0fbc1f18a54884b3f4c413413d827a3a4473089e0883f15ac2cf423f8a4608fa209c585092d0ed602b807886f714ac2f542a38a3e0a8a191c4a10825097629b825c827b1f9c368813d10690afe2b58dc4857b09dc77b42af8a9e0ed41d48814851b0a341de83b90e450a3639283c5135d086610c83a5077a1c7210cc71b07622632082c251020a05d410c808f041a152413d851508ae12940fa81d50062363405f819f0142010a10cc24f051a0ba41468105048e008429b828f04320dec1a58e5f063a32c40f28cd0853f0b1c1628740851b041413d8175043212940fa843b00560752082c24f020a05f47a18219848e07e619182b4828f3e540a14105848e094412784570a2a008429b8eaf0ad604142a48275028e15740fc835309b6135c39e8cc103ba33920fcc56b0042107c1578444828f008417484450cb218fc30e86eb028e15b41cd86211a5a10b40258b5f10020fd414383aa828f008439d845307720f14216828c820b115c75782bf051e16a40108537028e0d4c39e86eb05a614ec66d8cd1020a18fc42e861d057a0b1c49741478b5215ac010841f0a7618fc32485d70bd214e40a38d27095207e432884e307e207ac2128135053e160a0fcc1f9043114e631e85cd0c7e175c312441f8a6e1c9c3b481c9083e0a1c7c242bf85d21bac01082d30db204141ee85190a7230ac31f861d057a24bc7e88932857b00841f582c519422512082c28f0042147c29d863f0bae041415e86ed043308641f582be8ddb0a1c3808cc70dc70b1c162897e857b1c044c84105851e008408282811cde0af236cc28f08a60ee41e280cd0e820b1466342bf857e21aa22bc45705691b2e2168e1106fa13ca361c3b9078a1d522e7c5cf14460e9450b467787720f143ac45cf875a0ee454c453990ba14e2285c3b9078a395222bc247049e0c8a122c2450d8511261f687e0887b1334666432380420fd41cd86210ea611120e3c85f07da1e32037c5cf038d008605283f500de19a40108322857b2b144cc89d51c96221210dc7410762290a010c0210cde142c0be82510a26086c22b843107a238ec2a6855b045e0a9c05f843d0142027415e874b07c619da10dc66f0042142c0be82510d9611cc0a880d107a238ec2ad822f054e02fc050809d04360af4224870108891b5e581846f161515c625885708dab14dc458450b8a16083c10886a31ea1)) (q (ReplayFast.packedGroup 6 0x12dc4d584391f1a064c1fd83c1049e009c0a68139193a0774648402784a6094400582750a2a12dc4d584391f1a064c1fd8191011e19cc106824f0782009c57981db1985009e16b814d07823c04013827f0abe09ac1e98c98804f0f0414980270d35010e0be851504f6129c7d38fdd05a21424280815f078d002e0058253049e165a01ec2530c31002e339800a805b054425782b4804b083412781a90579002e0058253049e11140fb81510cd200b446d82b4803336fc77b400b849e094c2cb804308ce094400c8175001609ec1178211004a0ba406e80430952094c107824f0146182c21c851505c6005c026819f03e6027c14784a10a8a00f44fc81d31b6e0c5c198841d1c6e03342f8864d0ef500f614784a1036a0bdc24c81c1007a0c3c1408f7500cd010e129801902ea002c13d822f0422083c28282030a1a093c051860b094210e42a2802504a21454174846b1b6a0b8c06e81830326065c00b8119006a0c5c6828331083210741eb81110086153c0e481f70b5208646c1823280870a3c71b80cd03d2334a00cc0430952093c037828f00160094128825305d2027c00c81911c260a0465681df196d0066254839f013e0a3c00c819319fe30ec42d805e803312a404f8019033a0c4c05f409f8a9e027a05fc39f051e0c4405f816b10ad02fe6688cb9194a30f4665864d037a133c4454019873e12a4147819f1a0e037c75782810812006404fc48f03ed010e012843905d2126c127806f051e002c1298251073e02fc04f821105c604fc06e8d390326065c67f8eaf007a125c18785530bfa0a0409a805f0c2607243938063043a197c02181ef09221c7a02fc05f197102fe01282e9049e0a3c129825102f6066c0cc82810b660d140c68cd11972334c33484cb0785006661e8c5718e6324c5f88019025e358a04fc025087201bc0058251049e08bc2ad8555092e33fc04f8313011a067a04fc09f00a2109c757409f9f1616ca037c00b011e066c0bd8eaf004a16cc2b98cf68017002c0ce8025009a08ac114822d087215141288253049e145404f80bf0f5a14c46c6811912d236347a5828f00de153c30981c90e4e197c02181f680df05ac03783c2808708642ca8133091e10f46ba400b80161454127825304a200941158153008616ac7528345045a1514173816f0942074c08c81a103d60d7c20e828d03921c9c6ba8219132e266c1d3871e851b07dc33484570be105be0b7854f031b184c39384d503ed05be0fb816b851e19a41ee8cd080870ba4012400b84a2002c1c7804282a7054c01c825105b5054e0128eaf0ae633dc02141338afe11e42ca40638b2a2762021c317004900b622285990c41009e0a68cc519261614652402584a6010c0488251049e087c0168025005606740cd8197011e0b4c1478281194e316461f8cbb195e331c01381bd02a605ac2db85930266018a050cde50c6a1252012c2d30dd6094c0218025049e0c040508275041a37941798dab1b6618ba050c28f012237941798db305020e0c663402d80860944050802d00aa01d400582f08143010c12880a10bee0632050c22d033e094437582d706020ccc57240438086066c127825304a200940ce81970b2e00ac050811984f60462050c5450a2a05bc04780a10a1a141457b86270dd60a3c140829f075632aa050c08f00561454117855b0aaa0a34375828f05021cf46688cb9187a329405081bd08a50a3621c85450a62143c19c839510f905be016805500ea145421c85450016344c04f408d811a080209ecb8f033d03661498eea814715cc21c81751c9e18446e0404384a6010c0fb40a188fe11f426b404385a6010c127800304a61bac12880a1051e0a042cf852b0d8619dc146847f0b3a04c462c40a184a2094c28a8573041a023c180816f02f606640c883730e7a028c1998d551c6e12cc7984043845608a412786eb004a094416b8301008609fc140826b1a9a04f40058d0308d21e7c06c40438a2a094412786eb0006151421c822905ae0c0400583331a06344c287837100860a3c285859e80871454127825105ae1bac114822b027a000c375854505ae0c0400580431a0602841b88570827b15cc116819f1a8a0c02012c24f04a6094426d819b004a0534375828f07820a046498cd1027a159423d402584ea0834047802d0049039e18280e717b51596259847f08fa1594573447b88f627ca26dc25304a2136a317c0130ae118961d1882285931fcc16487f685af002c16b4589872e2e6a18ac02f062a3b3c02a42db80160b6a213c149084d0a7e14f885d058e18921d5c1df19690e0e2b682c5058e0e0a14fc2c30ada0a7c16286e3058e11f41e283ab1376115440043dd81120fbc1ee43ab8f7a24dc38183ab12350f7642b8589019a3e8431e85cd0d5a0f74317815c8d5b1ab4145828712d51ab6485828312351a6e1e08cd08d131b7c1f586e0891f16542bf848f0ed1153e2a78856877f1ab41df465d8e5a26b21e5cac30796265a16fc2df1cf22ae2202c343080901a61b380688b13162437446518a4a158c48986568b131624145890f12dd0b7e5648e6d1589019e61e8ccb1992019c5f842b7856e0b7c3c5461183e612f21e3c3c703990b0e30882c3156919366528cc5088633422bbc49d0aee192e25b83468c871acc56346258de23dec141828712190b0e16182c714ed) (q (ReplayFast.packedGroup 6 0x2243568cf5095218ac32c86490bd218fc2eb85c30016078451b886b0f22078c43340898cb218f4677863f0bae187400c8003093a0fbc1f5808919ea12a41a386eb185e13bc27581a104c61f3a021c0a50085054e24e87a080330064757412d806a15b2090ca3700cd031e32c863f0c3a28dc1f781210f2d025e1f781210f45006612480c7006a19a412a801880cf0e741b64019806a04b400c856d001607846de816502d20fd41cd851f040a10b429e8e410d7e384431f8645079218a431c857d012e0ab42ba85f5063612b42224019806a15b409681271fc2002c03383f50a3e14f4720863f0c8a17e42eb857d04f207c40ad8e4f034200647c78444825b031c15a406782be057412a800b006a04b40f080670a6e14f431f86450c5215f435f83c902a605441cd82f709a21ad42b68dbd02d2368c1c085ee825b057c096825503e2002c01a8e4f03c2058431b86f31a7a3a4a0b0cf2b0a7a0544222842b02c1057e063896702ba0954005836f0cf2390447283bd0ded057612a800b018e3cac29d863f0b86057c0ae80350ada0ad46d184450892364c197874082bf00d42b680c700163cac29d863f0b860ad422281e102a20fd46c98da31eaa0a8c197880082bb179c37a8d250e19011e32c863f050a011c46641538cfe1cf20a6c56f03fa0532063c6bf0ade07f4063814d8cde008409ccff509ed031e2a3812d094a0d2c12a8d1509ea2f1c3b8879f07fa3e1c063412d84aa002c01a84450ada1464096813880c315ac030413f86821f4a03fc07f076904e62fc81c71c820782096ca3703c1047640f8821103a06a40ad4119895a0c9208bcfe110f503762e3844c81b30fbc3db40d787d6221206ac353054101861a98268806b00d40688061006a3d0c0968e5701aa3d140c58e271bf60c44100819e81ab395c03080350a663d0c096818b1e8a389c06b82eb1bf60b54100822081430ac4159409584760e941f58980806b00d408985270a7a191430b8e570736054422e8444806b3abc09680d500c2036409f84a7032a10cc01a80a101ba138c389840108420cdc04a40dd8a6a2b7a06ac0d91cae0472050c63b0866065421b80d50a6a129c3cf80dd0d46028206cc12d0016044c72b813901b20304310839b056a0544255866503de12fc2fc8c6281b33abc0a68139025a14dc08b873d072e036208bc4a3029a04e472b812d0016018408985130736054435f8541023218fc322863d04fa1114314861719de084c25881cb1d6e1584693818306320fc413f811707b2140c439414d9cae3abc09fc6a90d7d04e6125806082670f6c79483d6825b0924030412b843615341d2874280c301842dd8eaf056a395c0308113088a0e6c25686590eb619141f8857d1acd049e00581e0806b0c8c01a8462823315ac7ea4117985618f467786bf073620e40a841158cee285c1de873e8227395c0104111893a192a07cc1ab1f7903760d3841281b3128c5cd40cd9d362ad205fc83b10460e8441740a389ba008204fc315033d02663048390811f0cfc47c407380e6015203ec2c30d7501c6038805107ed01c607c83f680df2ad41db8ae880cf146c0a840619cae000a02fc357074a0ee450f404d895e134a021c95b08e6255a005c2470015006600c803d8f9e0fbc4bf401987da0fac3e6400b809a00f40be800b1966141c72b868b0032010c11c404d849e094c00c800b007a05f472b800310ae32cc21484a31e0e1a2c7a0828f04a206c4038804d00be225442a8dd51512018461a405f8642019c02f87c712ca258409b852080bf01bc105805f109e0694425406f90c2017c3cc406792321f6432e86b0809b000c42b886f13de27c449189f5091625da01ec24f007a0064140403d807a013202fc137053a178c2eb83ed07963e3a01ec00b1d5e15ac12780030a8a099c0058eaf049e000c24e803d003209442bb805f00ce257438a89630f921e0474e406780de019c03e808f0f36213474e8d6b0c7e12ec324408f826e1154704811508de0ec4088811315b23e4c570407d908e04dc704858906d5019e36d877d00ce1e0a037c7211352268c3ed846f0821017e1fa824f04a2002c00c8eaf007a000c2bb805f00de000c24e8701078a1624375406f89fe01bc36383eb0d9101be58b80679d3a11bc31f878f0765017e02f86fd122a1ee448b813708de167202fc003093a15ac033805f00de04dc3eb8e9d0c7e18f4324861d19de17a43e083530f9a0484375406f9c1216741de846f1325017e001849d0faa04dc704805f1ec5019e36083ef0e3100f6033824f0079019e127815d049e002c757806704ba26f2033c24f0b06093c00580191d5e0944001857700fa0914033823704ca0444037808f0fc21fa47c9846f0fc60f34721408f849e094400580191d5e000c03e824500ce09941478515024e04ac09683fb0456312c2ed800080df04444eb8f930411019e28c8003093a17642ee86410cb614fc2b1805f878a12a41a386ea804f03b414e40258132045a00cc01902ea023c13a800b094a07d40ea8031004a009c0338d531c3e107a00cc251049e017c106827501b20064153405f84ea017c005406784a6093c005857904ea017e28a83fb1d5d009e12780270006013612981f6804f002c25b8027093a0d1c7574027804e094c00582750a2a0fec408402784a6094400582750a2a) (ReplayFast.packedGroup 6 0x40428c805d00be0034001856f0d0a05141a280c70845003629b8368800f111400683b11d5e0084053839b0ada0b2c02e82b5095a00440df80070c8a054430b842f0cc1004612a8002800f10c428980210a661d6c1f8868d0266004400382170b450036006889f014f00641cd844502c610b4090400d9d5e008402e80a902360034003801306f2029c00c839b088a058c0058fa703c2019c02783f5042a06fc22780b682373abc02e811b02670e6c22282b50032058c01081a9086a0554033800b03c2013c1fa81bf05c602de31f81510c5202da054ceaf00ba0b3c1cd8445056a12b405481a9023719c41f786a481530de4099811b00421d6c1f88e990151010e2d884790085077e0bd800b00b602d40ef41e39fe221120efc6431b361a1a0bdc17b0efe1dd423c854a83a72e6c1a98dff033a023c74341d1822200d20e5c4ed035f029429e41759a36190475e81750a79005634484a50ad2087c12681f50ca613a47008511057e0cdc0d782f308ca00520e3c28b1e7106c625b81b080e7121c03940a18d1a0282037c87100dd022621f80888383147c34b828702c607020e2c12d1add0706089857a837f029432c41b18ace1f4424e8eb4835714f431f86450b7a15f40d2c1bf04be134a0d1c0a500b6068c0d2854a83531a5401a41a78dce216405a8882834b02d40bd41a3814a1a1a0afc40b00c21bca0a5c47308ee186a08ec163003101de757805d823a375c03b84a31ba601741ea83ff1f2a15ac5c5833505b9050e0a5822682733e24228407780ee04743b540778286128c2b5813900ee101a0a1c56b0802057c16e8359028601e20afc40102862e2a09ccf611b32343a08fc15f11450476251856b023a106c3378766823b04742518e8706a6047c09c81431f3904e62518e8706a215ac270866f1b41047e08f86cc823b04742b584370271047608e84370b8a37420cac6ad1271063e20583f2816302cc058889c817b00c404e80bc80b703a402d418d850e187a0c1c31d178d03e626c80f88303014c18e417d840a09b4692417b82f61dbc3bd417b88de17aa032cd8900c905e65a88b4f0ab905d60b1811282df07bc34b416b897215820b4ce671209059625f816199ce12320afc7c70172252202dc05b11f50576052806082b71a6425e40978cde1bea049c09710b10126049804882a7008467a414d81960a5468f85d107e217940e2414182f200d2096c163006904860108e6280e700847a74005800a01ca08ec05d1d5d02fe15780be80bb047402e84a30ad60b7426f833d17150476251811d023f3a7c41e8afa823b1374219811909461a9a08cc3531d5d045e1888c268223384c6ca4015802a0bba07dc13711a9036619b84c481ab0044003818081930dbc14884af0bcd031e1f88362816f068c7934097910602e43cc405b920a11b4480405780b6015c0e8408985c60ada03fcb271b0a2cea030c441001600640b180b700fe078404480d708de11f40648ebd0b8235cc1028061012e0fa44df89fb14e20ba4143804714ad025e40387f107520ba440140618032058c75e85c30bc62704535880b1a560a1c030407f8112078405b801902c614dc03f847908de11f404b8a8514da24d43758d7307520ba452e40978042054c06a8f2b14d6202c1028fad04aa1d12044c0b7003201fc23c80d9012e11bc0108089018e29fa06cc07f029a19a206ac153126102de757801902c602dc0f08dbd08f235ac15a8297000600640a880c78ad6056c06a89ab096e10e40c78f8c816f0fbc05b80c708f211bc3f78021109a054c42940c7818e035e07d8018818f0fac3d340b78a3200640b180b7004233f421683eb103d02de03f847d0032058c6b5866908be05440888eae80ff00640b18dbd03c1011e67785cd047d0066096800b1d5e111403f80b7008e029400c86590c7e18f43148cef03c218841cd8fe100ce031c10982771be6054406b82b51e9e075c2dc40d784ee0d2c12581f8818f196432485e90c7e175c2e1851901ae1f341c3880080ff02dc02380a5003207843108fe100ce128403f80c7088901fe109807e818f196432485e90c7e175c2e180c701af0fb40f1897e818f196431e8cef0a321f3440082071a76035c1bf84f280ff118c191826f1c9e01fc003811f02820ffc18f82ba816f002c05b83eb07de011c052803503c211147578fe10cb2019c31f86450c3a18a42be80c7073610b46508f7302320b241a582b4818f1964322857d04ee121c1c98e4f056a04740f58446816f078402380a5016e0fbc1f580c681af3a0c1418736818f11143e785191d060a0c0eb857a816f006431040619dfa29c2023ceaf008e018204bc80f07da293a030c0350cd2002c00c83f50c42078428f853d0c7a19242e685e9088a08141b240478032000c023846f08fa01840448a7f02222812044c47d08de000c24e808900162704469893113fe0d2c1a388890952059c1fc406188fa006400180610113044437540618cde0064001849d0ba611f423780b6808f006400180890726011c030800b022e235a030c00b02420782023c0470032000c1c9800b01b23f8406b40478032000c1c9856b008e044421c89ab096e3e340c9815a808f002c023809700c20f9c03840978cb218fc30e8097146e031c3574097812e0e62044c0890889056e24e868081130064001849d0ad6)))) (q (q (ReplayFast.packedGroup 6 0xce0778013002e0fb412582550a221454372811f050e2152009c191002e03bc33780cd006e040c04e807f0496004c1c582e101a6003c01f8b6d008200ca009c1cf0026038203fc10301c613e427a82e908d6092c6fc82f70a261544288851501c2359406a85fd010206d403f8129017d0276081866f0aa2144458d8b21164e08f4007838b1bf22c642fe8123017d00de00b80ef015a19bc0878333011601e200bc0170a2204e428988b1141d005e07781390cde033403e851309f213d42a8851105d20644235810501fe042400b8ba316b22da401b8423174a166c057840f071a11e456840378aa217f4202401781de03341718191020a00dc27c84f508d619bc27e855909f6075c0a28157002e0954125809d052609ac05583db0d7d01fe5b6807f167604945b1414583b22dfa098cd0d08463aba082c07d020a2d1a077c0ef0272145409880c1169904c628985110a2a0402077c139019a144c288851501de03d40808b1481eb145406040ef828a01f407780f50322188c04d8b5903b22d5a07ac14501ea03bc5a48b3f028e04c406f414785d20e0450741458a2614440bd832105d205742bf413980fa2e9c0c881d9170d04c603e8b47048204160ec8b44819b1bac06681051651033606686eb01d30c0c17f8b26819b1bac5918115176d025e01d808d8a26255203ec08d012e1bac066813100fa03a41a08d91033a2c8c6a280f681d304c4074407d833a13e42ab807d0272125404680971a2104e60988021165101f609880970a261444169807d164504c6289809705a61bac082c105022b0c2c1b04105976e007e1818bc6803b007c00e8b7481ef0c0c17d8b2481d3067459440d185a62ed2066c4fb028d025e3378096815f09c406640978a26144428a809701a2067405780e9018204045a08b1501ee2d32074c5590aa2155c28a8b6f020a2ca2057c19d0a2a02342ac85510aae03a409c8b6f165202bc060813102f102be05784091c7d03a628883210326144c27c84f50aae0294010862d03fa07ec0bd815b08d5034604b8d9c815f14440c14097811a014c04b8eaf00ea0d3c323808f0b5d025e7578da91fd209545c78200811b023406882ed012d02360688115015e341c04680e8815f03440cc80af05da2e3a09ec51113a60a1c565411d80c2217208ac2ed0d2503a61608eae81a30514289851101a2045433780e90121034608a80d10ab2154428885570a2a0aa45b7819d04aa2ca4190810581e2041208aceaf028a19bc2898511022a024408e81f304c1047628985110122154468385fc822b064c5c3811504960a4c0f28bb0822b06745948199032603440a2866f0a220c8408a8bc705ca03dc09e8d0716dd0456068838b0ab215442ab811502f2003c5e341158a26144428a82d900fa2ee2074c2e50df503460a280e91092045406886450afa04740c98b8703d6079c73d411d81d2144c3e54115828a144c36a8a0e81d313e40a281150aae123433785130a2204740a6814b014a06cc673815501d212d45c440e988e6146c0a2845b01d105560a285511bde378c75740e98a2a144c28881b300861acc07481eb082a06340bd825513d1053627c8145022a155c246814d03262e1c4fc81e7179905360a284f90aae04543c5834109290476237842b0a36047467e4115828a008425f8bcd05be07ac0a6811507d629e208ac513022a118457a411585be008403081150c7e18741528a7f00e629ea0a6c0210a26053425884ab1606018408a863f0c3a0a94543414d87d62a042578a82828b19bc0ff8d450d3d04e60cc8b7a820b03040bc40af8ab2155c05781048267148c14585a682371f9414e4117850e053206bc0a501ad036e0bf803481433a8405040d1822a14e204ac287040a17a42c081890535006e3078a90800f001c00d85490426144c29982b91df1006e0038127022a18fc2e1801b038a025200dc01b024e045431f85c3006a058c6b7897f000e10c4289853307be088c4c182030a8e143c1bb8ef88037049c08a863f0b8600d40b18d6f000e3abc1f5822300ba25f44ca84ed1242036a003c0d10862001c24f81390a66045c08a863f0b8600d40b181270446080c19c84dd086e089c28980a51d5e102408d83e102e2092c2d1874b0035046e0038eaf081210c424f81390a66045c19c84dd086e045431f85c3006a058c09382230406089c28980a502e2092c2d1812b0037046c00d4007824e045431f85c3006a058c1138441014a001c74c83d103363abc204801b05ee337c5ff8cdb062e0cb46af8c4080370bdc4f28cdf17fe338400d8327069104560528659022a06bc28e8832822b06bc28d80a50a82196408a81330c9d04560528659022a02942a086590a6e0ba44db41159de602942a08659075a0ba408a4133835e146c05285410cb20cec55f83ad14cd04b60b180a5025a16fc31881a504921882096cd1b0c82072c111412182ce177c75e411b9c3a1372032c065037606f45c6406596e206e45b9403380662cea020c0f1025e01042c3858b0b2216d40324101881602940af40dd89e21832063c57f15a902de03e8b48816304b475e40a996962d1c2668b52814f037475f405f8b8e38ba008c18701621efc05a879c801b0d042624007800e109400383a50d55001e0038a1d000e003421685cf023a0482006c0071d5e008429b85cf0e7a) (q (ReplayFast.packedGroup 6 0x110c58040018a2a0024060855700fa156400681d50012001401485130aa214440bc80010dba184c5cd82e902ed0036288802900120c84002807d0a26155c00b801d003e03d45a18443156a01bc1d38b9b018e0ba4006401f802615642a8855702f201ac07e8b6f01da2d7200ec013169201ac07e8b6b01da2d6a00bc01306220012004c01d000b004c00b855700fa156400481d500f6015c00285510261005e0cd80128013004c03680130012042c00286eb0052144400f80410002005c5b38b3516f204bc312800e802f004c004810b000a00a40a7801f0dd6144428a81670496095447387b5116e04a46fb80170061000603e8b43168e06f4000401f8dd6004c28985110a2a22344418093058e189c5a440098dd600a4009807d0a2615642a885110aae14540cd802b03aa102c00f818f16862d1c0de8197006605e404f8452800b00a4009807d09f2156428885570a2a020c086819b020e0154002802b001200bc0ea8033034e01040d6849312e100ce2ab807d0ab2075428985510a2205e45a18b471692000422181bd111900c603e8baf17460a645b640298026066c00c401f8026145408580c0803b014c009c013003a0464014401d803a1bac018830b002600e400f40318dd619b459180e9165100a6009801f80fa04ea00ecb270a2600fc00f86ea802f0e8c007401380fa00740cf8013002e1bac289831700763c5a011c0cf0399005e28982f7002e373c0098017164a0be459340178026008c00b84171781008e18382fd05ee19b45db40178a26005a00ec01d002601f428985110a2a008c5d08bc300b60204019802902ce06dc5808b9303de339c12489ea805301f4009801d0a2614440118bc3032215642ab8515008a0734673824b034603045a5402380fa008c00e84fd0ab215442ab8515032200a40da803119ce33fc11882490176092c120826b006e2e9c5bd8b5d037a2cf405e8d7702f2039c024403780fa144c28885150102068c01b80c1168d00de28985110a2a133c5808f6b01822d0a018c1b50082010c04080590062092c01b40318a26144428a817b03be2d0c319803101862d9c04d80eb16a9016604085150a26144402d807d09f2155c0b38b01099e13240428ba8808701f45d38b7b036e2e5a014c19100fa008c00e85130a2214540218ce70176092c0148a0f0346019402c87391685019603e8739168d0166508858f0bf60c241f2834c808701f400e85590aae06440e68043008b144c288808102ed010e03e84f90aae2e9c0ee8085179900de673807d09f214442ab8165092e00da011c191003a2ca404085110a2601f458f8013164a133c58085150ab2155c58e8f6b039a339c05d81db16410076011801d08ce07745e64023803a01f45d3401d8322008c03e801d163e004c5d0830908b22dcc508858d031617fc021402380fa00740098ba10992119c5d4401d8026007426584cf08ce2f1200ec01d08b2004c0c5802305ee07740c880430c2a163c6d8846716f9010e2428061090100ce0c88b768047144c37580f70612034200ec0130a26007437580f71b9d00760098b25099e2c9c337851105d20b9c031859b1fd201e2009c07d0a261444009802300b2019400e8b1f164e010c0cf803308ce0ba459584cb0d422c02019c01300fa008c032801d163e010c0cf85130a22020458084cb01b22caa00ec02300b20194009807d0a26144400e8ba316e62e7c221819f00660204580804505c23abc28880810a9601f428981b3027e12bc5d4404580fa283c1c28b470666145406282f4806719bc289851105d233dc057401d802601f40cf803300b20bdc0098065003a008c022858d0bfe01fc22c84670112132c5be8bbb08860064241408985d2116417b866f090a33dc555408189f2155c0528161004101fe0118a0f006601941f6807f0702075c5c8407f8a22144c67380a503c500ce02c82f70026019400e8023008a16342ff8b79176e110c03f8bbd0066020404484cb179213040eb8b948113144c2888b0103ae02946738b9481030bdc22c84670902132c5e4407f80262de40118065176e110c02c82f7003a01142c385ed05560cac1664065861e0166011801300fa1444289806504aa067c048818b0dd613e427e85590aa2155c1ad833308ce21f41ae808103aa016424b849519fe139c7a540598aae01f42ac81d50a2614440108e5100b1019601185130a22004c28a82d30032040406080b680b301042294043963a110c591404180fa019459c8b35036e2cda01bc17317522df40db8b988067004c0194023804601041a78eae80472ca402082f70052004c03e830f174e007402285870b2207645c3803716f601f45d385590aae05645c0808b01022dbc0ea8b3d1bea008c0928b6480832ca401c8bc6807f0b4c5db4039866615642a885570dd604546c8808d071600e40078178806f075c5cb403380fa067a014c07d174e076c5d8401d803a2c8c0148b1c8027025c009401785ee0b4a009c51309fa15642ab80cd027203bc00b80ad002609fc12a824b0066008401b80430cce0ba419c803f04d60fac0ca4037827200cc077824b04aa004c13f8017015a03340b1851309fa1564199803705d200fc135811c807f37e402c810e806f00842ab80890a22144c28a805b039e0e2c0078d72806703bc125825500261444019813d1291) (ReplayFast.packedGroup 6 0x4a00ec0e300c20074757803100720184757806b0462004c02480e305223b9401480c901661ea402b83a71cd10076009801d01c60a4200ec06b0042032c757802b003e007402b802280433abc015801311b202cc3d4401f802e003446c401d81c63abc015806b0462037c0128021003a240c478801f0196014463a401d80d63abc01580250042038c00980c9004a04d40338f630039019e071823101be04d4033816d0079019e06580668043241c47f88ed096a032c0108e1880d701ac004889c80d7002476d406987d6226c46b40138016004c0f0406788b212d400f8e1718fd004e009802780120fd2009c03b1a4a17042e185cd0bc6004c013801300ce0e9c75783eb0056297a033c0131a4a170c2f185c10b9a0f3c013cccf050e009a009c0131a4a17042e68eaf0056019c0658ccf0b4a2092033c0431531004e69285c90c063abc015801307120d9c41980439a4a1704677817d03ce3a12009c37d1d5e010469285c10c0e004c021851700ce032c1c840679d5e00ac419403384860d1c1a98ea71cb200ca02fc37f06fa017c1124065801e000c0344063807a01860158eae80bb081432a86570cb6170c2e885e9044a2f8c667405b830a07743284059928602d4450400787da001a008c29100220a1c01d405787e200fe0208422804b00fc02180411d5d0076012801c800306c4000405583a6000200ac0150001014e012868280a30094149404f8a860002026c653000101266ff8000808b34dc00040439a420002020c569000100fe2968000807b009421d403b804a188201cc025029100de0128728806b009444c40338002150c047402d84b60002015ce01000100a620680b308060042003ceaf0652000412d80250002002c0048007071618840158dff005e00a4016889d081a03ec4704031800237fc03a83550ba900be00080251bfe01c2015c009000e00ac016c2cb004a00243108e7d07e900ae012800b0c4222742068287019604dc006869d06f61792014c0250c4200a44724009849a0002003c3ef1d5e0f8c5218001004a14bc2b480070012070a014c7551cfa251a012c2570001008e06e8d1e80430dec32b401d801622d200cc30d0dd5005e1dd86ea801b0ebc375400987fa0022003c3710011001616286ea800300040fb400388e21baa000c00d02823abc0068003006a058c22285190002049c24482550891000e222800d024e001432c863f0b8602c40038445000a00041f680030a32003400b80350f1a00943dd4017824e00041f6800d000600d40968374800f003402e82b4800b00140008127001a044c0b18445014a01741f687eb0f8a0fe40ee81c0800b00342228001024e019c0898163014a0fb41f587bd02de1f72001c021001a049c001803502c6013c1fa4003849200142228001001a01741f58003000e219c4c480210cb219142be804d03de134c03984a91c4e2692003c86512e625d40f680728007111401086590c7e170c001800c800b111401086590c7a33bc31f86290b860004006805d024e1524109801902c605c40bf822701720f7c00480051bfa0e6c0b58150800b1964322857d06e21684003867b0cd6198c026867c800707140934001888a00340018621000a127c000800d00061884124803502c6002c02e812700521704677803d002e00b40e383f4802f00340028035022210cc24f86b7024e003400280030c42002c124803502c600a429b85cb0c9200f41038d350b82351c2e68cef0812095400e83c905d204ac0e482cb07de005a002c0030c420924006803502c6008432c863f0b86049c75e83f48007003402e8005052e000c0068023000e389c17684c280470b7c1448152800b003402e80050b5a003401a81630a32029401183ef00ce06ac410400581b6049c28c805d02ea0a1c2ec85e50cae0a747428e5d026a12a41f88fbd1ba210840d08ce9006a058c0b8804f000a028c4ca80a11a010036006856c80533af46b78142800b146475e8005009d00960b181aa801b002c00681e0800300041394023949e06ac43b401f88ea1baa00ec03503a213740b880f8802f14941458a2d026635a4012823480270a1c2e085c319de178c08d8e5c801f0b1c375400d81ae0182004c6b9148a0fbc40b40058b82170c67785e30ff6158a000c01300120c4c004801300a6145406080130012014c000807d0a2215442ab84e5000a003c1c580630152181418e85af00a20032007c013000a00040078b53032e079c5a24009802e0004009851309f213d4288801f002600240438005000213e427a85590aa2155c0bc800f0716007417940098002004c27c84f5003a002200fc091003b065c2354017800201f4348400d867e01e2004c66d0dd6000403e85510aae1394289851101222f345d38bc3177213341df4005800201f45e481dd17450006009819b00020014014801300fa144c2ac85110aae1454004800d001e0e2c189831116f62ee41c288e7156a059c0c0888300a2008c2d7400d978e002600080050052004c18983110012005c03e85510aae13a42888385001a2b1c5b984cf16ed005e03e85510aae13a401485110a2a2e7c5da84cf02d100362898511070a110c55a400980fa15442ab84e90a2614445d1800916f100060028029002601f428985510a22155c0008ba316f22f1c189831109d200265e08bb7099e))) (q (ReplayFast.packedGroup 4 0x48400a803b0032018454c400f801a007401381e1002e003400e800303c2009c00780a7002200b400ac0151d5d005e05a80170006081400d401f80760064025401d80223abc121804f005a00ba006c0270022090c0098009005a0784006804f003e008c014801d004100a656b80190079008e102877d006e014c25a805b1e21007e1028011003e1d3c3be803700a61d7c1d080470eda1784300401f8076006455b83a715ad00360098023003e005c757800d00562a3a011c1e1004e004c016877d006e12d474286550b863ba200fc0270026078400f80218076006455b401f83c2009c009801d003e018456b401f83c2009c00e801900c50076294820506ce032c711809880373d5412c800f00be0e2200cc4b50ce9004e03b8011805a0b2c00580090026038c148801d002602d40088019128e004c00e80b50076017474284b5004a2aea00cc011003a004c05a803b003e006c07280f101e616b402e8e85199e02542e885f30bca0a6c26584cd0031006e009801d00760044757802b053a05b42f285d1004a00ec02c86d30035007e7578011003a004c05a803b008200ac0248031003e081402e8e47022e006a00fc03b01c61a3c02c84b502da037c09a80e501e600fc6868c7c803b007400f8009006a01a444e401f803a08c4008c0e30022) (q (ReplayFast.packedGroup 2 0xd4c7438055006612741a184c68003002c009802d000e004400181510ada00ec0f080010012001416581e1016a0fac3de8043102500161e7880100963aa42d68005040a19d422584a902ce01341b6400383c2009c1028529001a00740018065005a007c1e74003801a0074001842b004e004401681e1001e) (ReplayFast.packedGroup 0 0x4a00047578011008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20368 : (runProg 6 (evenMask 217) (s20368,get4 s20368 0) p20368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h78 h79 h84 h92 h99 h102 h106 h108 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s20368 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1232 u87 87),(R Z5660 u102 102),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2432,Z6884,Z2432,Z2432⟩,Z3708⟩,⟨⟨(R u71 Z364 71),(R Z5271 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R Z5747 u102 102),Z1554,Z1554⟩,⟨(R Z2689 u20 20),Z7298,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨Z577,Z5410,Z577,Z577⟩,⟨Z1833,Z5860,Z1833,Z1833⟩,(R u121 Z2955 121),Z4801⟩,⟨⟨Z915,(R Z5533 u102 102),Z915,Z915⟩,⟨(R u46 Z2147 46),Z6404,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3339,Z4896⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5018 u78 78) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1296,Z5678,Z1296,Z1296⟩,⟨(R (R Z2502 u108 108) u110 110),Z6905,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3783⟩,⟨⟨(R u65 Z422 65),Z5322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5765 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2807 126),Z7513,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4484⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5437,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1919 u102 102),Z5994,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3029 57),(R Z4825 u127 127)⟩,⟨⟨Z1023,Z5574,Z1023,Z1023⟩,⟨Z2243,Z6514,Z2243,Z2243⟩,Z3427,(R Z4939 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5043 u78 78),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u92 Z1375 92),(R Z5707 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2560,(R (R Z7032 u108 108) u116 116),Z2560,Z2560⟩,Z3860⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5357,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1715,(R Z5783 u106 106),Z1715,Z1715⟩,⟨(R Z2874 u87 87),(R (R Z7728 u108 108) u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R Z4737 u78 78)⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5467 u106 106),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6110,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z1105,(R Z5603 u102 102),Z1105,Z1105⟩,⟨Z2260,(R Z6674 u108 108),Z2260,Z2260⟩,Z3563,(R Z4959 u78 78)⟩⟩,⟨⟨⟨Z267,Z5220,Z267,Z267⟩,⟨Z1461,(R Z5725 u102 102),Z1461,Z1461⟩,⟨(R u99 Z2651 99),(R Z7169 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4012 u106 106)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5377 u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u99 Z1793 99),(R Z5831 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2926 u116 116),(R (R Z7844 u108 108) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4774 u106 106)⟩,⟨⟨(R u65 Z856 65),Z5501,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2081,Z6262,Z2081,Z2081⟩,(R (R Z3232 u61 61) u64 64),Z4871⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),Z5632,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6789 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3614,(R Z4982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5006 u78 78) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1245 57),(R Z5664 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,Z3718⟩,⟨⟨(R u71 Z368 71),Z5296,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u23 Z1562 23),(R (R Z5752 u102 102) u127 127),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7362,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4296⟩,⟨⟨(R u92 Z584 92),Z5418,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1837,Z5866,Z1837,Z1837⟩,(R u121 Z2961 121),Z4806⟩,⟨⟨(R u84 Z947 84),(R Z5539 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2160 u58 58),Z6446,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3353,(R Z4902 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5022 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1317 92),Z5693,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2507,(R Z6928 u108 108),Z2507,Z2507⟩,Z3803⟩,⟨⟨(R u65 Z431 65),(R Z5330 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1649 92),(R Z5769 u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2825,(R Z7574 u108 108),Z2825,Z2825⟩,(R Z4548 u102 102)⟩,⟨⟨Z657,Z5447,Z657,Z657⟩,⟨Z1928,(R Z6022 u116 116),Z1928,Z1928⟩,(R u57 Z3033 57),Z4832⟩,⟨⟨Z1058,(R Z5580 u127 127),Z1058,Z1058⟩,⟨Z2248,Z6530,Z2248,Z2248⟩,Z3443,(R Z4943 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z5048 u78 78),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5711 u102 102) u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2584 u58 58),(R Z7064 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3864⟩,⟨⟨Z493,(R Z5362 u127 127),Z493,Z493⟩,⟨Z1729,(R (R Z5787 u106 106) u127 127),Z1729,Z1729⟩,⟨Z2884,(R Z7783 u108 108),Z2884,Z2884⟩,(R (R Z4741 u78 78) u106 106)⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z5471 u106 106),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6138,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4859 u106 106)⟩,⟨⟨Z1119,(R Z5609 u106 106),Z1119,Z1119⟩,⟨Z2295,(R Z6698 u108 108),Z2295,Z2295⟩,Z3569,(R (R Z4965 u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5234 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1495,(R Z5732 u102 102),Z1495,Z1495⟩,⟨(R u99 Z2659 99),Z7203,(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z4068 u78 78)⟩,⟨⟨Z550,(R (R Z5381 u106 106) u127 127),Z550,Z550⟩,⟨(R u99 Z1799 99),Z5841,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2930 u116 116),Z4784⟩,⟨⟨Z884,(R Z5508 u127 127),Z884,Z884⟩,⟨(R u57 Z2095 57),Z6306,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3302 126),(R Z4875 u127 127)⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),Z5640,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6802 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3619,(R Z4986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5010 u78 78) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1271 121),(R Z5668 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,Z3750⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5756 u106 106),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2758,(R Z7440 u108 108),Z2758,Z2758⟩,Z4340⟩,⟨⟨Z599,Z5423,Z599,Z599⟩,⟨(R u99 Z1848 99),(R Z5871 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u126 (R u121 Z2992 121) 126),Z4810⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5545 u106 106),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z2213 u35 35),Z6462,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3373,(R (R Z4926 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5034 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R Z5697 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R Z6955 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3828⟩,⟨⟨Z452,Z5344,Z452,Z452⟩,⟨(R u65 Z1692 65),(R Z5774 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,(R (R Z7628 u108 108) u116 116),Z2836,Z2836⟩,(R Z4572 u106 106)⟩,⟨⟨(R u46 Z665 46),(R Z5459 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u71 Z2007 71),Z6038,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3058 121),(R Z4838 u102 102)⟩,⟨⟨Z1074,Z5589,Z1074,Z1074⟩,⟨Z2252,(R Z6594 u116 116),Z2252,Z2252⟩,Z3470,(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5054 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5715 u102 102) u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2608 u116 116),(R Z7091 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3880⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z5367 u102 102),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1754,Z5800,Z1754,Z1754⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7792 u108 108) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4745 u78 78)⟩,⟨⟨(R Z809 u79 79),Z5486,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z2064,(R Z6164 u116 116),Z2064,Z2064⟩,(R u126 Z3200 126),(R Z4863 u106 106)⟩,⟨⟨Z1126,(R Z5614 u106 106),Z1126,Z1126⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,Z3575,(R Z4971 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z5246 u127 127),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1499,(R (R Z5737 u102 102) u127 127),Z1499,Z1499⟩,⟨Z2669,Z7227,Z2669,Z2669⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z557,(R Z5389 u127 127),Z557,Z557⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5850,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z2947 57),Z4790⟩,⟨⟨(R u84 Z894 84),Z5515,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2121 121),Z6354,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317,Z4887⟩,⟨⟨(R u84 Z1219 84),Z5648,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2401,(R Z6852 u108 108),Z2401,Z2401⟩,Z3641,(R (R Z4991 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5014 u78 78) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),Z5673,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2488,Z6898,Z2488,Z2488⟩,Z3763⟩,⟨⟨(R u1 Z398 1),Z5314,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,(R (R Z5760 u106 106) u127 127),Z1614,Z1614⟩,⟨Z2770,(R Z7483 u108 108),Z2770,Z2770⟩,Z4416⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5429,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,(R u57 Z3019 57),(R Z4815 u102 102)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5550 u106 106) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u99 Z2233 99),Z6490,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3417,(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5039 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1370 92),Z5703,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u121 Z2544 121),Z6983,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3835⟩,⟨⟨Z459,(R Z5352 u102 102),Z459,Z459⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5779 u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2854,(R Z7701 u108 108),Z2854,Z2854⟩,Z4688⟩,⟨⟨Z771,(R (R Z5463 u102 102) u127 127),Z771,Z771⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6058,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3079,Z4843⟩,⟨⟨Z1079,(R Z5597 u127 127),Z1079,Z1079⟩,⟨Z2256,(R Z6622 u116 116),Z2256,Z2256⟩,Z3498,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5206,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1439 92),(R Z5719 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2613,(R Z7143 u116 116),Z2613,Z2613⟩,Z3885⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5373 u106 106),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1762 u106 106),(R Z5810 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2914,(R Z7812 u108 108),Z2914,Z2914⟩,(R Z4749 u78 78)⟩,⟨⟨(R u65 Z849 65),Z5495,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2076,Z6190,Z2076,Z2076⟩,(R u126 Z3206 126),(R (R Z4867 u106 106) u127 127)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z5623,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R Z2345 u110 110),(R Z6744 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3593,(R Z4977 u78 78)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R Z5260 u102 102),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87)⟩,⟨(R u126 Z1541 126),(R Z5743 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2677,(R Z7279 u108 108),Z2677,Z2677⟩,(R Z4100 u78 78)⟩,⟨⟨(R Z569 u28 28),Z5405,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1829,(R Z5856 u127 127),Z1829,Z1829⟩,(R u121 Z2951 121),Z4797⟩,⟨⟨(R u84 Z903 84),(R Z5520 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 Z2128 121),(R Z6386 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327,Z4891⟩,⟨⟨Z1224,(R Z5655 u102 102),Z1224,Z1224⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6870 u108 108),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3691,(R Z4997 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5003 u78 78) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1235,(R Z5661 u102 102),Z1235,Z1235⟩,⟨(R (R Z2451 u79 79) u127 127),Z6885,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3713⟩,⟨⟨(R u71 Z365 71),(R Z5275 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1557,(R (R Z5749 u102 102) u127 127),Z1557,Z1557⟩,⟨(R Z2690 u20 20),(R Z7303 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4260⟩,⟨⟨(R u92 Z578 92),(R Z5411 u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1834,(R Z5861 u127 127),Z1834,Z1834⟩,(R u121 Z2956 121),(R Z4802 u102 102)⟩,⟨⟨Z917,(R Z5534 u102 102),Z917,Z917⟩,⟨(R u46 Z2149 46),Z6408,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3341,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5019 u78 78) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5679 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6906,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3789⟩,⟨⟨(R u65 Z424 65),Z5325,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1637 92),(R Z5766 u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u126 Z2809 126),(R Z7518 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4516 u102 102) u106 106)⟩,⟨⟨Z653,Z5441,Z653,Z653⟩,⟨(R Z1920 u102 102),Z5998,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z3030 57),Z4826⟩,⟨⟨(R u23 Z1027 23),(R Z5576 u127 127),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z2244,(R Z6518 u108 108),Z2244,Z2244⟩,Z3430,(R Z4940 u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5044 u78 78),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u92 Z1377 92),(R (R Z5708 u102 102) u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2576,(R Z7049 u108 108),Z2576,Z2576⟩,Z3861⟩,⟨⟨(R Z490 u106 106),Z5358,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1723,(R Z5784 u106 106),Z1723,Z1723⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z7729 u108 108),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R Z4738 u78 78)⟩,⟨⟨Z802,(R Z5468 u106 106),Z802,Z802⟩,⟨(R u71 Z2023 71),Z6114,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3118 u108 108) u116 116),(R Z4850 u102 102)⟩,⟨⟨Z1107,(R Z5604 u102 102),Z1107,Z1107⟩,⟨Z2261,(R Z6682 u116 116),Z2261,Z2261⟩,Z3564,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5221 u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5727 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2655 99),(R Z7172 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4056 u78 78)⟩,⟨⟨Z546,(R Z5378 u106 106),Z546,Z546⟩,⟨(R u99 Z1794 99),(R Z5837 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2927 u116 116),(R Z7845 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4775⟩,⟨⟨Z864,(R Z5502 u127 127),Z864,Z864⟩,⟨(R Z2082 u102 102),(R Z6278 u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R (R Z3233 u61 61) u64 64),Z4872⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),Z5636,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6791 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3615,(R Z4983 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5007 u78 78) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R Z5665 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2458 46),Z6889,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3719⟩,⟨⟨(R u71 Z369 71),Z5300,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1566,(R Z5753 u106 106),Z1566,Z1566⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7366 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4308⟩,⟨⟨(R u92 Z586 92),(R Z5420 u102 102),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1838,(R Z5867 u127 127),Z1838,Z1838⟩,(R u121 Z2962 121),Z4807⟩,⟨⟨(R u84 Z952 84),(R (R Z5541 u102 102) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,Z3355,(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5023 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1326 92),Z5694,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u57 Z2509 57),Z6937,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨Z436,Z5334,Z436,Z436⟩,⟨(R u1 Z1666 1),(R Z5771 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,Z7597,Z2826,Z2826⟩,(R Z4556 u106 106)⟩,⟨⟨(R u46 Z659 46),Z5452,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u46 Z1929 46),Z6026,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u57 Z3034 57),Z4835⟩,⟨⟨(R Z1070 u87 87),Z5582,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2249,Z6532,Z2249,Z2249⟩,Z3445,(R Z4944 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5049 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5712 u102 102) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7073,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩,⟨⟨Z503,(R (R Z5363 u102 102) u106 106),Z503,Z503⟩,⟨Z1734,(R (R Z5788 u106 106) u127 127),Z1734,Z1734⟩,⟨Z2885,(R Z7787 u108 108),Z2885,Z2885⟩,(R Z4742 u78 78)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5472 u106 106) u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6150,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u126 Z3195 126),(R Z4860 u106 106)⟩,⟨⟨Z1123,(R Z5610 u106 106),Z1123,Z1123⟩,⟨(R u46 Z2297 46),(R Z6702 u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3570,(R Z4966 u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z5236 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1496,(R Z5733 u102 102),Z1496,Z1496⟩,⟨(R Z2661 u116 116),Z7204,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4072 u78 78)⟩,⟨⟨Z551,Z5384,Z551,Z551⟩,⟨(R u99 Z1805 99),(R Z5842 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u57 Z2939 57),Z4785⟩,⟨⟨(R Z885 u20 20),(R Z5510 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2097 57),Z6318,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3304 126),(R Z4882 u127 127)⟩,⟨⟨Z1182,Z5641,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6818,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3620,(R Z4988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),(R Z5669 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2465 46),Z6895,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3752⟩,⟨⟨(R u1 Z389 1),Z5310,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5757 u106 106),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2761,(R Z7457 u108 108),Z2761,Z2761⟩,Z4372⟩,⟨⟨Z609,Z5424,Z609,Z609⟩,⟨(R u99 Z1851 99),(R Z5872 u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u126 (R u121 Z2996 121) 126),Z4811⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5546 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z2214 u35 35),Z6474,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3375,(R (R Z4927 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5035 u78 78) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1363 u28 28),Z5699,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),(R Z6967 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3829⟩,⟨⟨Z453,Z5346,Z453,Z453⟩,⟨(R u65 Z1694 65),(R Z5776 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u23 Z2840 23),(R Z7639 u108 108),(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R Z4584 u106 106)⟩,⟨⟨(R u46 Z670 46),(R Z5460 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6042,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z3059 121),(R Z4839 u106 106)⟩,⟨⟨(R Z1075 u87 87),Z5590,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2253,Z6600,Z2253,Z2253⟩,Z3471,(R Z4949 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5055 u78 78) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2610 u116 116),(R Z7114 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3881⟩,⟨⟨Z523,(R Z5368 u102 102),Z523,Z523⟩,⟨(R (R Z1759 u102 102) u106 106),Z5804,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7793 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4746 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5487 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2073,Z6166,Z2073,Z2073⟩,(R u126 Z3201 126),(R Z4864 u106 106)⟩,⟨⟨Z1127,(R Z5615 u106 106),Z1127,Z1127⟩,⟨Z2336,Z6719,Z2336,Z2336⟩,Z3579,(R Z4972 u78 78)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5248 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1530 126),(R Z5738 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2671,(R Z7261 u108 108),Z2671,Z2671⟩,(R Z4088 u78 78)⟩,⟨⟨Z559,Z5395,Z559,Z559⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5852 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4793⟩,⟨⟨Z897,Z5517,Z897,Z897⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3319,(R Z4888 u127 127)⟩,⟨⟨(R u84 Z1220 84),Z5650,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2404,Z6858,Z2404,Z2404⟩,Z3660,(R (R Z4992 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5015 u78 78) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1280 121),Z5674,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2489,(R Z6899 u116 116),Z2489,Z2489⟩,Z3775⟩,⟨⟨(R u65 Z415 65),(R Z5316 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5761 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2771,(R (R Z7484 u108 108) u116 116),Z2771,Z2771⟩,(R Z4420 u127 127)⟩,⟨⟨Z644,(R Z5432 u102 102),Z644,Z644⟩,⟨(R (R Z1893 u5 5) u39 39),Z5970,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z3020 57),(R Z4816 u106 106)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z5557,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2234,Z6492,Z2234,Z2234⟩,Z3422,(R (R Z4936 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5040 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1372 92),(R Z5704 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 Z2547 121),(R Z6988 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨Z462,(R Z5353 u106 106),Z462,Z462⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5780 u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2857,(R Z7703 u116 116),Z2857,Z2857⟩,(R Z4734 u78 78)⟩,⟨⟨Z774,(R Z5464 u106 106),Z774,Z774⟩,⟨(R u71 Z2018 71),(R Z6086 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3092 u58 58) u64 64),Z4845⟩,⟨⟨Z1082,(R (R Z5598 u102 102) u106 106),Z1082,Z1082⟩,⟨Z2257,Z6626,Z2257,Z2257⟩,Z3500,(R Z4953 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5208,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5720 u102 102),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2620,(R Z7148 u108 108),Z2620,Z2620⟩,Z3886⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5374 u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5814,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2920,(R (R Z7813 u108 108) u116 116),Z2920,Z2920⟩,(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5496,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2077 u102 102),Z6202,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u126 Z3208 126),Z4868⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R Z5624 u127 127),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R Z2346 u110 110),(R Z6746 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3594,(R (R Z4978 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z5267 u102 102) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1544 126),(R Z5744 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2678,(R (R Z7288 u108 108) u116 116),Z2678,Z2678⟩,(R Z4104 u78 78)⟩,⟨⟨(R Z571 u28 28),Z5406,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1830,Z5857,Z1830,Z1830⟩,(R u121 Z2952 121),(R Z4798 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5521 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2140,(R Z6394 u116 116),Z2140,Z2140⟩,Z3333,Z4892⟩,⟨⟨(R u84 Z1225 84),(R Z5656 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6874 u108 108),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3696,(R Z4999 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5004 u78 78) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R (R Z5662 u102 102) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6886,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3715⟩,⟨⟨(R u71 Z366 71),(R (R Z5276 u106 106) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u23 Z1558 23),(R Z5750 u102 102),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R Z2691 u20 20),(R Z7328 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4276 u106 106)⟩,⟨⟨(R u92 Z580 92),Z5415,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1835,(R Z5862 u127 127),Z1835,Z1835⟩,(R u121 Z2957 121),(R Z4803 u106 106)⟩,⟨⟨(R u23 Z935 23),(R Z5535 u102 102),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,Z3351,Z4898⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5691,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2504 u110 110),(R Z6913 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3799⟩,⟨⟨(R u65 Z427 65),Z5327,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1638 92),(R (R Z5767 u106 106) u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 Z2813 126),(R Z7535 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4520 u102 102)⟩,⟨⟨Z654,(R Z5442 u127 127),Z654,Z654⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,(R u57 Z3031 57),(R Z4828 u106 106)⟩,⟨⟨Z1032,Z5577,Z1032,Z1032⟩,⟨Z2245,Z6522,Z2245,Z2245⟩,Z3433,(R (R Z4941 u78 78) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5045 u78 78),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1393,(R (R Z5709 u102 102) u106 106),Z1393,Z1393⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7051 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5360,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1724,(R (R Z5785 u106 106) u127 127),Z1724,Z1724⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7772 u108 108),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4739 u78 78)⟩,⟨⟨Z803,(R Z5469 u106 106),Z803,Z803⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,(R u126 (R u121 Z3155 121) 126),(R Z4854 u102 102)⟩,⟨⟨Z1110,(R (R Z5607 u102 102) u127 127),Z1110,Z1110⟩,⟨Z2262,Z6686,Z2262,Z2262⟩,Z3566,(R Z4963 u78 78)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5222,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5729 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2656 99),(R Z7198 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R Z4060 u78 78)⟩,⟨⟨Z547,(R Z5379 u106 106),Z547,Z547⟩,⟨(R u99 Z1796 99),Z5838,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2928,(R (R Z7851 u108 108) u116 116),Z2928,Z2928⟩,Z4777⟩,⟨⟨Z873,Z5504,Z873,Z873⟩,⟨Z2083,(R Z6286 u116 116),Z2083,Z2083⟩,(R (R Z3234 u61 61) u64 64),Z4873⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R Z5637 u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6794,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3616,(R Z4984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5008 u78 78) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1268 121),(R Z5666 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2459,Z6890,Z2459,Z2459⟩,Z3722⟩,⟨⟨(R u71 Z370 71),Z5301,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5754 u106 106),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7407 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4316⟩,⟨⟨(R u92 Z589 92),(R Z5421 u106 106),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R Z1843 u35 35),(R Z5868 u127 127),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u121 Z2963 121),Z4808⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5542 u106 106),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,Z3357,(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5026 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1328 92),Z5695,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u57 Z2512 57),(R Z6942 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨Z440,(R Z5339 u127 127),Z440,Z440⟩,⟨(R u1 Z1668 1),(R Z5772 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2827,(R Z7601 u108 108),Z2827,Z2827⟩,(R Z4560 u106 106)⟩,⟨⟨(R u46 Z661 46),(R Z5453 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,(R u121 Z3046 121),Z4836⟩,⟨⟨(R Z1072 u87 87),(R Z5586 u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2250,Z6570,Z2250,Z2250⟩,Z3449,(R Z4945 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5050 u78 78) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5713 u102 102) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7078 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5365 u102 102),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨Z2888,(R Z7789 u116 116),Z2888,Z2888⟩,(R Z4743 u78 78)⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z5479,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6154 u108 108),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u126 Z3197 126),(R Z4861 u106 106)⟩,⟨⟨Z1124,(R Z5611 u106 106),Z1124,Z1124⟩,⟨(R u46 Z2299 46),(R Z6710 u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3572,(R (R Z4968 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5237 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1497,(R Z5735 u102 102),Z1497,Z1497⟩,⟨Z2667,(R Z7211 u108 108),Z2667,Z2667⟩,(R Z4076 u78 78)⟩,⟨⟨Z553,Z5387,Z553,Z553⟩,⟨(R u99 Z1808 99),Z5844,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u57 Z2941 57),Z4787⟩,⟨⟨(R u84 Z891 84),(R Z5511 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u57 Z2099 57),(R Z6334 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3305 126),Z4883⟩,⟨⟨(R u23 Z1186 23),(R Z5642 u127 127),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6825 u108 108),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3633,(R Z4989 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5012 u78 78) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z5670 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2467 46),Z6896,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3756⟩,⟨⟨(R u1 Z392 1),(R Z5312 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5758 u106 106),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2766,(R Z7464 u108 108),Z2766,Z2766⟩,Z4376⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5425,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1857,Z5958,Z1857,Z1857⟩,(R u126 (R u121 Z2998 121) 126),(R Z4812 u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z5548 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z2226 99),(R Z6478 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3412,(R Z4929 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5036 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1364 u28 28),Z5700,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),Z6973,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨Z456,Z5347,Z456,Z456⟩,⟨(R u65 Z1695 65),(R Z5777 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u23 Z2843 23),Z7652,(R u23 Z2843 23),(R u23 Z2843 23)⟩,Z4624⟩,⟨⟨Z758,(R Z5461 u102 102),Z758,Z758⟩,⟨(R u71 Z2012 71),Z6046,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3060 121),Z4840⟩,⟨⟨Z1076,Z5591,Z1076,Z1076⟩,⟨Z2254,Z6610,Z2254,Z2254⟩,Z3472,(R Z4950 u78 78)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5056 u78 78) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5717 u102 102),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2611,(R Z7124 u108 108),Z2611,Z2611⟩,Z3882⟩,⟨⟨Z529,(R Z5369 u102 102),Z529,Z529⟩,⟨(R (R Z1760 u102 102) u106 106),Z5805,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7808 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4747 u78 78)⟩,⟨⟨(R u1 Z817 1),Z5492,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2074,Z6178,Z2074,Z2074⟩,(R u126 Z3203 126),(R Z4865 u106 106)⟩,⟨⟨Z1128,(R (R Z5616 u106 106) u127 127),Z1128,Z1128⟩,⟨(R Z2342 u110 110),Z6720,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3589,(R Z4973 u78 78)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5257 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1533 126),(R Z5740 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2672,(R Z7263 u116 116),Z2672,Z2672⟩,(R Z4092 u78 78)⟩,⟨⟨Z561,(R Z5396 u127 127),Z561,Z561⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5854,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2949 121),Z4794⟩,⟨⟨(R u84 Z901 84),Z5518,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321,Z4889⟩,⟨⟨(R u84 Z1221 84),(R Z5652 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2407,(R Z6859 u108 108),Z2407,Z2407⟩,Z3665,(R Z4993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5016 u78 78) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1282,Z5676,Z1282,Z1282⟩,⟨Z2500,Z6900,Z2500,Z2500⟩,Z3776⟩,⟨⟨(R u65 Z418 65),(R Z5317 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5762 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2800 126),(R Z7485 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4440⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5433 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5974,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u57 Z3021 57),Z4817⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5558 u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u99 Z2235 99),Z6500,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3424,(R Z4937 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5041 u78 78) u127 127),Z87,Z87⟩,⟨(R u92 Z1373 92),Z5705,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2548 121),(R Z7005 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858⟩,⟨⟨(R Z487 u78 78),Z5354,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5781 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2863,(R Z7723 u108 108),Z2863,Z2863⟩,(R Z4735 u78 78)⟩,⟨⟨Z777,(R Z5465 u106 106),Z777,Z777⟩,⟨(R u71 Z2019 71),(R Z6094 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4847⟩,⟨⟨Z1088,(R Z5600 u102 102),Z1088,Z1088⟩,⟨Z2258,(R Z6658 u108 108),Z2258,Z2258⟩,Z3528,(R (R Z4955 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5209,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1443 92),(R Z5722 u102 102),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2634 u35 35),(R Z7159 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,(R Z3976 u78 78)⟩,⟨⟨(R Z543 u67 67),(R Z5375 u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5815 u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2924,(R Z7814 u108 108),Z2924,Z2924⟩,Z4768⟩,⟨⟨(R u65 Z853 65),(R Z5498 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2079 u102 102),(R Z6226 u116 116),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u126 (R Z3210 u110 110) 126),Z4869⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),Z5626,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6760 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3596,(R (R Z4980 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z5268 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1547 u78 78),(R Z5745 u102 102),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2680,(R Z7289 u108 108),Z2680,Z2680⟩,(R Z4112 u78 78)⟩,⟨⟨Z574,(R Z5407 u127 127),Z574,Z574⟩,⟨Z1831,Z5858,Z1831,Z1831⟩,(R u121 Z2953 121),Z4799⟩,⟨⟨(R u84 Z905 84),(R Z5522 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u46 Z2141 46),Z6398,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3335,(R Z4893 u127 127)⟩,⟨⟨(R u84 Z1226 84),(R Z5657 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2428,(R Z6876 u116 116),Z2428,Z2428⟩,Z3703,(R Z5000 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5005 u78 78) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z5663 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6887,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3716⟩,⟨⟨(R u71 Z367 71),Z5283,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1560,(R (R Z5751 u102 102) u127 127),Z1560,Z1560⟩,⟨Z2719,(R Z7349 u108 108),Z2719,Z2719⟩,Z4292⟩,⟨⟨Z583,(R Z5416 u127 127),Z583,Z583⟩,⟨Z1836,Z5864,Z1836,Z1836⟩,(R u121 Z2958 121),Z4804⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5536 u102 102),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u46 Z2154 46),(R Z6442 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3352,Z4901⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5021 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5692 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6923,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3800⟩,⟨⟨(R u65 Z428 65),Z5328,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1646,(R Z5768 u106 106),Z1646,Z1646⟩,⟨(R u126 Z2816 126),(R Z7537 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4524 u102 102)⟩,⟨⟨(R u46 Z656 46),(R Z5444 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u46 Z1926 46),(R Z6014 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3032 57),Z4829⟩,⟨⟨Z1056,Z5579,Z1056,Z1056⟩,⟨Z2246,(R Z6526 u116 116),Z2246,Z2246⟩,Z3437,(R (R Z4942 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5046 u78 78) u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5710 u102 102) u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7059,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5361,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1726,(R Z5786 u106 106),Z1726,Z1726⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7774 u116 116),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R (R Z4740 u78 78) u102 102)⟩,⟨⟨Z804,(R Z5470 u106 106),Z804,Z804⟩,⟨Z2042,Z6126,Z2042,Z2042⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4858 u102 102) u127 127)⟩,⟨⟨Z1116,(R Z5608 u106 106),Z1116,Z1116⟩,⟨Z2264,(R (R Z6694 u108 108) u116 116),Z2264,Z2264⟩,Z3568,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5224 u102 102),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1487,(R (R Z5731 u102 102) u127 127),Z1487,Z1487⟩,⟨(R u99 Z2658 99),(R Z7200 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4064 u78 78)⟩,⟨⟨Z548,(R Z5380 u106 106),Z548,Z548⟩,⟨(R u99 Z1797 99),Z5840,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R Z2929 u116 116),Z4782⟩,⟨⟨Z882,(R Z5507 u127 127),Z882,Z882⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3301 126),Z4874⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),Z5639,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6795,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3617,(R Z4985 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5009 u78 78) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1270 121),(R Z5667 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,Z3729⟩,⟨⟨Z386,(R Z5302 u127 127),Z386,Z386⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5755 u106 106),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2757,(R Z7419 u108 108),Z2757,Z2757⟩,(R Z4332 u106 106)⟩,⟨⟨(R Z594 u108 108),Z5422,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u99 Z1845 99),Z5869,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2964 121),Z4809⟩,⟨⟨(R u84 Z997 84),(R Z5543 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,Z3359,(R Z4925 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5027 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1339,Z5696,Z1339,Z1339⟩,⟨(R u57 Z2518 57),Z6950,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3826⟩,⟨⟨Z446,Z5340,Z446,Z446⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5773 u106 106) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2830,(R Z7603 u116 116),Z2830,Z2830⟩,(R Z4568 u106 106)⟩,⟨⟨Z663,(R (R Z5454 u102 102) u106 106),Z663,Z663⟩,⟨(R u46 Z1935 46),Z6032,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z3047 121),(R Z4837 u127 127)⟩,⟨⟨(R Z1073 u87 87),(R Z5588 u106 106),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2251,(R Z6586 u108 108),Z2251,Z2251⟩,Z3469,(R Z4946 u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5052 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5714 u102 102) u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2607 u116 116),(R Z7080 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3875⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5366 u102 102),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1741,Z5799,Z1741,Z1741⟩,⟨Z2897,(R Z7791 u108 108),Z2897,Z2897⟩,(R Z4744 u78 78)⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5480 u127 127),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z2061,(R Z6162 u116 116),Z2061,Z2061⟩,(R u126 Z3199 126),(R Z4862 u106 106)⟩,⟨⟨Z1125,(R Z5613 u106 106),Z1125,Z1125⟩,⟨(R u46 Z2300 46),Z6713,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3574,(R (R Z4969 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),Z5245,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1498,(R Z5736 u102 102),Z1498,Z1498⟩,⟨Z2668,(R Z7223 u108 108),Z2668,Z2668⟩,(R (R Z4080 u78 78) u102 102)⟩,⟨⟨Z555,Z5388,Z555,Z555⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5846 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u57 Z2946 57),(R Z4789 u106 106)⟩,⟨⟨(R u84 Z892 84),Z5512,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2105,(R Z6342 u116 116),Z2105,Z2105⟩,(R u126 Z3306 126),Z4884⟩,⟨⟨Z1197,Z5645,Z1197,Z1197⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6848,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3635,(R (R Z4990 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5013 u78 78) u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u121 Z1277 121),(R (R Z5671 u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2472,(R Z6897 u108 108),Z2472,Z2472⟩,Z3757⟩,⟨⟨(R u1 Z396 1),Z5313,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1606,(R Z5759 u106 106),Z1606,Z1606⟩,⟨Z2767,(R Z7475 u108 108),Z2767,Z2767⟩,(R Z4384 u106 106)⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5426,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5962,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3018,Z4813⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z5549 u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u99 Z2230 99),(R Z6486 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3413,(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5037 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1368 92),Z5702,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u121 Z2542 121),(R Z6978 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨Z457,Z5350,Z457,Z457⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5778 u106 106) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2852,(R Z7656 u108 108),Z2852,Z2852⟩,(R Z4648 u127 127)⟩,⟨⟨Z770,(R Z5462 u102 102),Z770,Z770⟩,⟨(R u71 Z2013 71),Z6054,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071,Z4842⟩,⟨⟨Z1077,Z5596,Z1077,Z1077⟩,⟨Z2255,(R Z6614 u108 108),Z2255,Z2255⟩,Z3491,(R (R Z4951 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5198 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5718 u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2612 u116 116),(R Z7141 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3883⟩,⟨⟨Z535,(R (R Z5372 u102 102) u127 127),Z535,Z535⟩,⟨(R Z1761 u102 102),(R Z5806 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2907,(R Z7810 u116 116),Z2907,Z2907⟩,(R Z4748 u78 78)⟩,⟨⟨(R u65 Z843 65),Z5494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2075,Z6182,Z2075,Z2075⟩,(R u126 Z3204 126),(R Z4866 u106 106)⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),Z5619,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R Z2344 u110 110),(R Z6727 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3591,(R Z4974 u78 78)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5258 u102 102) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1535 126),(R Z5741 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2674,(R Z7268 u108 108),Z2674,Z2674⟩,(R Z4096 u78 78)⟩,⟨⟨Z564,Z5403,Z564,Z564⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,(R u121 Z2950 121),Z4796⟩,⟨⟨(R u84 Z902 84),Z5519,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323,Z4890⟩,⟨⟨Z1222,(R (R Z5653 u102 102) u106 106),Z1222,Z1222⟩,⟨Z2413,(R Z6861 u116 116),Z2413,Z2413⟩,Z3670,(R Z4996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5017 u78 78) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1288,Z5677,Z1288,Z1288⟩,⟨(R (R Z2501 u108 108) u110 110),Z6903,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3780⟩,⟨⟨(R u65 Z421 65),Z5319,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5763 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2803 126),(R Z7508 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4476 u106 106)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5434,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1911,Z5986,Z1911,Z1911⟩,(R u57 Z3022 57),Z4824⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5565 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2238 u108 108),Z6502,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3425,(R Z4938 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5042 u78 78),Z141,Z141⟩,⟨(R u92 Z1374 92),(R Z5706 u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u121 Z2550 121),(R Z7007 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5355,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1712,(R (R Z5782 u106 106) u127 127),Z1712,Z1712⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7727 u108 108),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R Z4736 u78 78)⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5466 u106 106),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6102,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4848 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5601 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2259,(R Z6666 u116 116),Z2259,Z2259⟩,Z3530,(R (R Z4956 u78 78) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5212 u106 106),Z247,Z247⟩,⟨Z1447,(R (R Z5724 u102 102) u127 127),Z1447,Z1447⟩,⟨Z2635,(R Z7163 u108 108),Z2635,Z2635⟩,Z3988⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5376 u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u99 Z1792 99),(R Z5816 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2925 u116 116),(R (R Z7838 u108 108) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4773 u102 102)⟩,⟨⟨(R u65 Z854 65),Z5500,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2080 u102 102),Z6234,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3231,Z4870⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R Z5631 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6762 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3613,(R (R Z4981 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5270 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R (R Z5746 u102 102) u127 127),Z1553,Z1553⟩,⟨Z2683,(R Z7292 u116 116),Z2683,Z2683⟩,(R Z4116 u78 78)⟩,⟨⟨(R u92 Z575 92),Z5409,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1832,(R Z5859 u127 127),Z1832,Z1832⟩,(R u121 Z2954 121),Z4800⟩,⟨⟨(R u84 Z906 84),(R (R Z5532 u102 102) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z2143 46),Z6402,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3337,Z4895⟩,⟨⟨(R u84 Z1227 84),(R Z5658 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2429,(R (R Z6879 u108 108) u116 116),Z2429,Z2429⟩,Z3706,(R (R Z5001 u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20368 ok20368)
