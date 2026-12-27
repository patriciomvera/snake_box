import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34142 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 130851279847436) (lf 155653)) (node (lf 11208532131) (lf 819738700702728216) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 1008906378532044854) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 1103475376321282056) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13490135177) (lf 1026915279751708683) (lf 107762206408726) (lf 13490135177)) (node (lf 1417261) (lf 1008900880973791260) (lf 1417261) (lf 1417261)) (node (lf 5973385285) (lf 126450682986554) (lf 5973385285) (lf 5973385285)) (node (lf 2039929) (lf 1130514567882424352) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 126452897726522) (lf 8781623044573571514400) (lf 12013707411)) (node (lf 16174817457) (lf 131948912214044) (lf 16174817457) (lf 16174817457)) (node (lf 6376087627) (lf 9150548940839411433544) (lf 6376087627) (lf 6376087627)) (node (lf 3195157) (lf 1103512763341062206) (lf 3195157) (lf 3195157))) (node (node (lf 720660063086346376) (lf 1080983766665396314) (lf 7969903263730184568880) (lf 720660063086346376)) (node (lf 105565935550638) (lf 8855464070661142249516) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820260036) (lf 8412724221582542372950) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408193) (lf 7010555456314998652936) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 1116976279532273688) (lf 7010456383720266088468) (lf 1204363)) (node (lf 15369281699) (lf 864774699795087384) (lf 15369281699) (lf 15369281699)) (node (lf 1663173) (lf 8043681236124437119030) (lf 1663173) (lf 1663173)) (node (lf 1076488969238724782) (lf 1130494775330652172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11611021453) (lf 98965375320116) (lf 720660607472500762) (lf 11611021453)) (node (lf 130304007577765) (lf 1116991671687872540) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068439) (lf 1080990361923141690) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007277) (lf 16845684774) (lf 2007277) (lf 2007277))) (node (node (lf 83418980732527781374738436) (lf 1008911876090232843) (lf 7969849213937586257956) (lf 83418980732527781374738436)) (node (lf 169328347856932) (lf 1035953265466703900) (lf 169328347856932) (lf 169328347856932)) (node (lf 696349) (lf 8634112164368642523208) (lf 696349) (lf 696349)) (node (lf 3440925) (lf 1130534361910591562) (lf 3440925) (lf 3440925))) (node (node (lf 10403070090) (lf 1080989262411497483) (lf 122059347443786) (lf 10403070090)) (node (lf 1153027620231151776) (lf 98961684119604) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 135255904018598) (lf 9150593986731289870426) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342667) (lf 8191237149027105013768) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 109960491499548) (lf 7010528441314304147476) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1116976278525345816) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1958095) (lf 963870384271835190) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 1103492969312894996) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 864791193341919286) (lf 130852219371546) (lf 1433745)) (node (lf 7449468971) (lf 123151745237020) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 1008911876090396736) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 1130511270018580522) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 109960223506504) (lf 7231979452087373643814) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 810742496564248620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340878) (lf 1008926169741606996) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244331) (lf 5903633718300100444168) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 819738698689249304) (lf 8781650082664010203198) (lf 4228128799)) (node (lf 55531042054213) (lf 900818889976905780) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098538) (lf 8634112177562782056544) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3228009) (lf 6272586616372495335436) (lf 3228009) (lf 3228009)))) (node (node (node (lf 581639) (lf 131950724382748) (lf 999880487445512212) (lf 581639)) (node (lf 11141415048) (lf 1008889887871205400) (lf 11141415048) (lf 11141415048)) (node (lf 16175079625) (lf 963875879145439290) (lf 16175079625) (lf 16175079625)) (node (lf 8121147495) (lf 1130491477735243802) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1080963975456096310) (lf 7969741125347505913888) (lf 10805715085)) (node (lf 35737416622125) (lf 109956800512028) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930391) (lf 9150639008433912496192) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227913) (lf 16845881406) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 136347495596039) (lf 855777392386883626) (lf 18143619751945)) (node (lf 1414164371814629402) (lf 7896107278036934131756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 1053968763756265556) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 90169080578056) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 8855211858086892765208) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821732469624815622) (lf 8486511179185817124916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 1117018060370149476) (lf 15906726061) (lf 15906726061)) (node (lf 3539315) (lf 90169349013516) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 83572212072472) (lf 7969849200743446724620) (lf 286739)) (node (lf 11476983971) (lf 819738703521300504) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1116992771199549494) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090855) (lf 16845438984) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 221195) (lf 1080958476085461003) (lf 122055857782806) (lf 221195)) (node (lf 26941055082509) (lf 94566456066076) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 1026938369496236090) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140754200477940) (lf 1130496975964553252) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 131948912001035) (lf 7010528450110397169700) (lf 14161207443)) (node (lf 3691421747) (lf 1080981565829988380) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 8855419050058031251528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1103500669115629636) (lf 3211543) (lf 3211543))) (node (node (lf 972865490711117960) (lf 1026943867054456839) (lf 111063425695806) (lf 972865490711117960)) (node (lf 12819284142) (lf 9150620983040286703660) (lf 12819284142) (lf 12819284142)) (node (lf 1099008066820014244) (lf 8486529212276024311894) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 111059801817096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 94567328481308) (lf 6272613642368306118676) (lf 1597587)) (node (lf 11611185285) (lf 8412616101106624823320) (lf 11611185285) (lf 11611185285)) (node (lf 1613965) (lf 9150485880549023481910) (lf 1613965) (lf 1613965)) (node (lf 16175194289) (lf 16845471756) (lf 16175194289) (lf 16175194289))) (node (node (lf 139271) (lf 981883684142137396) (lf 91269800181786) (lf 139271)) (node (lf 8707709976289488486564) (lf 900819985864507420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108004270019068054) (lf 1117024657037197370) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826438225983) (lf 134701315047462) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83572884127876) (lf 1035933476740448320) (lf 93469628776486) (lf 83572884127876)) (node (lf 103915996995749) (lf 125352782102556) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701911) (lf 8855491107652069310536) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 5460866824533992112136) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 1053968765970890854) (lf 130856782774366) (lf 18143888236557)) (node (lf 1597507) (lf 1116991671687921716) (lf 1597507) (lf 1597507)) (node (lf 6913040457) (lf 8855473103149164445786) (lf 6913040457) (lf 6913040457)) (node (lf 3178841) (lf 8191264170624869285896) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 117653515763723) (lf 107762072190996) (lf 11074084997)) (node (lf 15503515811) (lf 8412679151501408124952) (lf 15503515811) (lf 15503515811)) (node (lf 1695945) (lf 8412724203990356328502) (lf 1695945) (lf 1695945)) (node (lf 2056419) (lf 1130491477466808342) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 100064886947894) (lf 8191210137324945391642) (lf 1433735)) (node (lf 11879702699) (lf 136347495383068) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 1116998268757901376) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 1130522265135022122) (lf 3227907) (lf 3227907))) (node (node (lf 819738705199775878) (lf 119852807913483) (lf 999890383050162214) (lf 819738705199775878)) (node (lf 105015642841239) (lf 819749695819005996) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018337) (lf 119855223881812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 7453160220494521352200) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 83568521084952) (lf 1071978764487606342) (lf 6375596059)) (node (lf 125907571876035) (lf 1026919677798547508) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407546245347) (lf 1053965466563592288) (lf 131407546245347) (lf 131407546245347)) (node (lf 3441003) (lf 693631313126834188) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 8455946251) (lf 7010456384819777716246) (lf 1122313)) (node (lf 58827831877675) (lf 1026904286380720152) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1053947873035026490) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 137999044624410) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 105562444922938) (lf 111061412429856) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 1026930672914726940) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136903762043033) (lf 981894675970031688) (lf 136903762043033) (lf 136903762043033)) (node (lf 3178765) (lf 16443326538) (lf 3178765) (lf 3178765))) (node (node (lf 10330573015638421454856) (lf 8456405003) (lf 8781505956480817807402) (lf 10330573015638421454856)) (node (lf 12953559221) (lf 9150485875051465343020) (lf 12953559221) (lf 12953559221)) (node (lf 15772459235) (lf 1080992560946430036) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 7231871349203642138632) (lf 3424567) (lf 3424567))) (node (node (lf 106113677861009) (lf 7084360455804573614104) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933166964805) (lf 8855464075059188760628) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 1080990362862747750) (lf 1941733) (lf 1941733)) (node (lf 3424633) (lf 7453232280287582666764) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 864774700667502616) (lf 5903633724897170210836) (lf 1106053)) (node (lf 1351717) (lf 1053925882802421784) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 7896071254737473241142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 134699301781512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 819754091852234763) (lf 7969849206241004863510) (lf 1269899)) (node (lf 1351104630041640972) (lf 900818886352863260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 1035947767908483130) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 1103489671851704356) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 9329164346) (lf 7010555471708161441828) (lf 1220629)) (node (lf 3691405331) (lf 1117012562409111580) (lf 3691405331) (lf 3691405331)) (node (lf 1126021967331803290) (lf 8855446071655795523656) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326231) (lf 138002265882694) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397651) (lf 1053965467436007520) (lf 13153910852) (lf 32437539397651)) (node (lf 175926223028256) (lf 9150666019036560490540) (lf 175926223028256) (lf 175926223028256)) (node (lf 6912794663) (lf 8855473100950141190230) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 7231979435594699227144) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 98965375057948) (lf 7231844334202947633172) (lf 872488965)) (node (lf 15369281669) (lf 900803496814116888) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 1008906378532257846) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1130514566540247052) (lf 811091) (lf 811091))) (node (node (lf 385035) (lf 1035926879670681652) (lf 7010528444612839030810) (lf 385035)) (node (lf 8707709976289488437388) (lf 1035927976698888220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348821) (lf 7896107289032050409536) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884026638398) (lf 1130525563401519142) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 98966248267908) (lf 1080969473014235200) (lf 8781442903887011250214) (lf 98966248267908)) (node (lf 1098981675319574692) (lf 126452293746716) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105784551419033653416149022) (lf 1080973870188331080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 7010393326728413020168) (lf 3162407) (lf 3162407))) (node (node (lf 1946378253) (lf 1080992562758418538) (lf 909831583300108350) (lf 1946378253)) (node (lf 5570650179) (lf 8412580087702768582708) (lf 5570650179) (lf 5570650179)) (node (lf 8121098341) (lf 9150666044325327929434) (lf 8121098341) (lf 8121098341)) (node (lf 3244383) (lf 81373255860236) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074183301) (lf 125351036682251) (lf 122055723565076) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 8265123213309972791320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932169) (lf 9150611981338590085174) (lf 16174932169) (lf 16174932169)) (node (lf 1859763) (lf 16845553686) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1008906381418037302) (lf 1071941381092065306) (lf 1187857)) (node (lf 11745452199) (lf 981890277923356700) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 8412724209487914467392) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 16845766704) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 125351037141003) (lf 7010555475006696325162) (lf 963870385950048390)) (node (lf 1107989974220161190) (lf 900814488306401324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821471) (lf 1080987063388209236) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 6125012661583527231496) (lf 3178801) (lf 3178801))) (node (node (lf 18144022470681) (lf 1035911484024258584) (lf 18144022470681) (lf 18144022470681)) (node (lf 125907571875973) (lf 1116991671688134708) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444023324234498250) (lf 8855473108646722584676) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3285391) (lf 6272613637970259607564) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 94561892663307) (lf 7453205264187376533526) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 9150638986443679940632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 1008916274136809530) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 1130494776672829472) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 117657073008698) (lf 7453340377673756033056) (lf 1450129)) (node (lf 12953460911) (lf 1117002666804314140) (lf 12953460911) (lf 12953460911)) (node (lf 136903761928345) (lf 1053952271081701448) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293453) (lf 16443490398) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 1035945571099918422) (lf 104465416306736) (lf 119307280507029)) (node (lf 1564735) (lf 1035922479140995116) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 131949851967572) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 8781397851398063046664) (lf 3440955) (lf 3440955))) (node (node (lf 123156108083344) (lf 8043591147639215128600) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933166964745) (lf 9150620987438333214772) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 1117024657439916144) (lf 62129856929895) (lf 62129856929895)) (node (lf 3187075) (lf 8781415867995595816972) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 83572212531224) (lf 7969669061156398088212) (lf 1597573)) (node (lf 10773132750418740527108) (lf 864774696976515096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772246211) (lf 8855301946572114755638) (lf 15772246211) (lf 15772246211)) (node (lf 1080995317913796782) (lf 1130534357481406472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 80999653353768227677749252) (lf 900818886352863243) (lf 6493974574551758274586) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1026919677798285340) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511405016791359471638) (lf 1026943867054456890) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056381) (lf 1130534359360454692) (lf 2056381) (lf 2056381))) (node (node (lf 29139004497941) (lf 105562445086784) (lf 118758262374436) (lf 29139004497941)) (node (lf 12282388643) (lf 1053965465221333020) (lf 12282388643) (lf 12282388643)) (node (lf 745557) (lf 8634103157169387765832) (lf 745557) (lf 745557)) (node (lf 3195163) (lf 134706147213382) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 1117015862219309152) (lf 14496235590) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 819754093865517108) (lf 141300197744817) (lf 141300197744817)) (node (lf 135255904018658) (lf 1117010363788755030) (lf 135255904018658) (lf 135255904018658)) (node (lf 3342663) (lf 8191210127429340741640) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 9328607260) (lf 7969732111551181389844) (lf 1409392645)) (node (lf 1368103) (lf 1026904284635758616) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1116992771199762486) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 16442884116) (lf 2056437) (lf 2056437))) (node (node (lf 647215) (lf 98964502642699) (lf 104463939911706) (lf 647215)) (node (lf 4228259887) (lf 105557411708956) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 8633977051981774651456) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952545) (lf 16443064362) (lf 17248952545) (lf 17248952545))) (node (node (lf 84022336846697872777953286) (lf 109960491597896) (lf 111061815083046) (lf 84022336846697872777953286)) (node (lf 1098981675319459988) (lf 1117024657037197340) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245099727) (lf 1035945568885194836) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 81372987424776) (lf 3309863) (lf 3309863))) (node (node (lf 1946329101) (lf 131950724497520) (lf 7969903271426765963326) (lf 1946329101)) (node (lf 14161633475) (lf 8412616116499787612212) (lf 14161633475) (lf 14161633475)) (node (lf 1621357445350457416) (lf 8634103170363527299168) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3514795) (lf 7969660049559096819724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 128649974218763) (lf 7969849205141493235732) (lf 1105927)) (node (lf 11879620745) (lf 8486511163792654336024) (lf 11879620745) (lf 11879620745)) (node (lf 1646737) (lf 1080963974583681078) (lf 1646737) (lf 1646737)) (node (lf 2007269) (lf 1130514567211335702) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 8781650062872800903194) (lf 2214731785)) (node (lf 16040452263) (lf 1053947873035026460) (lf 16040452263) (lf 16040452263)) (node (lf 103972048137830297584173128) (lf 1008911878103760960) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3547567) (lf 1130514568956166192) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 128649974677515) (lf 111062083518506) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 7379562415175108132908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 1053967664244621396) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 7231817306008113594376) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 83571339657240) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 8412697181293080428596) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444022773874507946) (lf 9150639028225121796196) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359091) (lf 7231844329804901122060) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10268778629) (lf 94563637493771) (lf 91269531746326) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 810742494416699420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569923) (lf 109959619084346) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 16845635616) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 123154362794042) (lf 909815090625691680) (lf 5570207763)) (node (lf 16174686381) (lf 123151745450012) (lf 16174686381) (lf 16174686381)) (node (lf 1117012018962432152) (lf 8043744296414825070664) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260687) (lf 138001460543550) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 1026940568519524363) (lf 8191210149419573297200) (lf 88520954912905)) (node (lf 69823350956063) (lf 8486484153190006341676) (lf 69823350956063) (lf 69823350956063)) (node (lf 8634112179769926238370) (lf 8634058128869695373398) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 7453250292487068925960) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 9150395792063801491480) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 900819985864540214) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324327) (lf 1130488177992351752) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 104463000387596) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 7231979437793722482700) (lf 286725)) (node (lf 11476967587) (lf 8412535036313332006936) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 1026920777309962294) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291503) (lf 1130496974085505032) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7379382255801213173892) (lf 1035922481624170540) (lf 10066903062) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 1026915279751708700) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973385237) (lf 131948912214074) (lf 5973385237) (lf 5973385237)) (node (lf 8121147481) (lf 1130525562998865952) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161191059) (lf 126453166161978) (lf 91270471270436) (lf 14161191059)) (node (lf 16174686353) (lf 136347495596060) (lf 16174686353) (lf 16174686353)) (node (lf 6376087579) (lf 963880279876485192) (lf 6376087579) (lf 6376087579)) (node (lf 3227925) (lf 1130534361105285182) (lf 3227925) (lf 3227925))) (node (node (lf 972865490711134356) (lf 1117012563684425818) (lf 8781650074967428808752) (lf 972865490711134356)) (node (lf 12886466742) (lf 1026915281496997932) (lf 12886466742) (lf 12886466742)) (node (lf 1099008066820260004) (lf 8486511197877514797142) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440961) (lf 104462731952136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 1116976279800709144) (lf 7231817312605183361044) (lf 1335435)) (node (lf 125905692565667) (lf 900803493995544600) (lf 125905692565667) (lf 125905692565667)) (node (lf 1941707) (lf 8265042165009354391606) (lf 1941707) (lf 1941707)) (node (lf 1974385) (lf 1130496974353940492) (lf 1974385) (lf 1974385))) (node (node (lf 11610988677) (lf 963869282075574283) (lf 7969714100451206758426) (lf 11610988677)) (node (lf 103915728511117) (lf 98964502642716) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568621101266) (lf 126452293746746) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2007229) (lf 1130507971215212582) (lf 2007229) (lf 2007229))) (node (node (lf 99516071190675) (lf 1008911878976176192) (lf 909817289648947236) (lf 99516071190675)) (node (lf 169328347856916) (lf 1053967664244621340) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 8855473093253559795784) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1130525566756962392) (lf 3522845) (lf 3522845))) (node (node (lf 14631002250) (lf 1117018061242564708) (lf 130855440597066) (lf 14631002250)) (node (lf 9445602264933595480224) (lf 981883680853540916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 1008926171754922074) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 972852292208869384) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 9060384796) (lf 7969759133148945661972) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 83571340115992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 8486484158687564480566) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1103512760522489876) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 900819990360948790) (lf 855768596293861402) (lf 1695889)) (node (lf 4228243495) (lf 125351036928028) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 1026926274868314176) (lf 66526426882073) (lf 66526426882073)) (node (lf 3187075) (lf 134701583482922) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 109960491941960) (lf 855775193363628070) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 8412526040109193527340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177982670) (lf 1026940568519524436) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260715) (lf 6272568599774962565128) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 83566776254488) (lf 972885277557702724) (lf 6375612447)) (node (lf 11953868501719538221060) (lf 963869282075836468) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1630363545428901930) (lf 8855473106447699329120) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342697) (lf 84671790792716) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122439) (lf 136347495137287) (lf 7969903248337021779988) (lf 1122439)) (node (lf 11812520072) (lf 8486529178191163850776) (lf 11812520072) (lf 11812520072)) (node (lf 15101141137) (lf 981890277923356730) (lf 15101141137) (lf 15101141137)) (node (lf 8121147479) (lf 1130494776270176282) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 7969759139746015428640) (lf 11879456909)) (node (lf 35737416605713) (lf 963880277192015900) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622509721) (lf 9150666030031676768320) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 16443277380) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233365) (lf 136348502523988) (lf 7453340383171314171946) (lf 48930482233365)) (node (lf 1414164371814563866) (lf 8265042159511796252716) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181492323) (lf 1080990361923141716) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 6272640657369000624136) (lf 3522869) (lf 3522869))) (node (node (lf 87045020344130017658339344) (lf 9150359763266782461976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 8855446060660679245876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177957) (lf 8855491124144743727206) (lf 16175177957) (lf 16175177957)) (node (lf 3252619) (lf 7010501415318493364236) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 810731504870522904) (lf 8191210129628363997196) (lf 548883)) (node (lf 12013887651) (lf 864774695634288664) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 100064014319670) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090831) (lf 1130507969201946632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352267) (lf 1080958477897957420) (lf 130851950936086) (lf 352267)) (node (lf 11068262641749675245580) (lf 819754091852234780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1761367) (lf 1080981565829988410) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 1130500274499485732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013756563) (lf 131950724382778) (lf 7969759141945038684196) (lf 12013756563)) (node (lf 3959857203) (lf 1117010363385823260) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 981894678385999944) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 1130522266879852612) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 118760007204926) (lf 1269787)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8855464093750886432854) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 118756383326216) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 98959536390151) (lf 6493974571253223391252) (lf 1597603)) (node (lf 15369347237) (lf 8486403077401597247512) (lf 15369347237) (lf 15369347237)) (node (lf 1941645) (lf 900819989488533558) (lf 1941645) (lf 1941645)) (node (lf 1153054011731837104) (lf 1130507969470382092) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 253969) (lf 1008905281637974068) (lf 7010510430214329516058) (lf 253969)) (node (lf 8707655931444491223180) (lf 100061195714588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568621101206) (lf 131949851967546) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1720444884563640414) (lf 137999849930790) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 98966248267922) (lf 1053947875249963072) (lf 765703200816054310) (lf 98966248267922)) (node (lf 103915996995733) (lf 1053968763756265500) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364451415) (lf 9150639012831959007304) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 5682227753418909384712) (lf 3277089) (lf 3277089))) (node (node (lf 2214830107) (lf 1117019160754192486) (lf 882809985267433534) (lf 2214830107)) (node (lf 4765294659) (lf 7379562419573154644020) (lf 4765294659) (lf 4765294659)) (node (lf 8121098343) (lf 1035947769519194202) (lf 8121098343) (lf 8121098343)) (node (lf 3277145) (lf 8191327221019652587528) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 119852807454731) (lf 9932685332) (lf 13221568645)) (node (lf 12282355879) (lf 8486466127796380549144) (lf 12282355879) (lf 12282355879)) (node (lf 1843407) (lf 9150593966940080570422) (lf 1843407) (lf 1843407)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403))) (node (node (lf 1695879) (lf 981884783653765174) (lf 8781505947684724785178) (lf 1695879)) (node (lf 11879702695) (lf 8456192028) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 105561572671552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 1130525563669954602) (lf 3252619) (lf 3252619))) (node (node (lf 963853893275631750) (lf 119856096297044) (lf 8781559997477323096102) (lf 963853893275631750)) (node (lf 105015642742935) (lf 8412535047308448284716) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 1026943867054456916) (lf 6510288929) (lf 6510288929)) (node (lf 3391789) (lf 7969669054559328321544) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 963853888912588824) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 1035926877187506228) (lf 15369543875) (lf 15369543875)) (node (lf 131407411962059) (lf 9150666047623862812768) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 7453178237092054122508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40133852274697) (lf 9329164316) (lf 7969687076654419230742) (lf 40133852274697)) (node (lf 32438747488291) (lf 8855473066865280729112) (lf 32438747488291) (lf 32438747488291)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1130514567479771162) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187977) (lf 109960491499578) (lf 118757993938976) (lf 1187977)) (node (lf 11216124835161333678096) (lf 1035937872303685660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136904298930377) (lf 1008916274136907848) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 16845979722) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421438472) (lf 9329164372) (lf 1071950177185087530) (lf 10330573015638421438472)) (node (lf 12953559213) (lf 900814491930394668) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1117021358502264916) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 7453232278088559411208) (lf 3522871) (lf 3522871))) (node (node (lf 123708011454617) (lf 7379508360984463310872) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528773) (lf 9150611980239078457396) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 1117019159881777254) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 93467883945996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 900803497686532120) (lf 82473304375316) (lf 1138821)) (node (lf 55528894275619) (lf 1116976278525132824) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698537163) (lf 8043645207327418089526) (lf 14698537163) (lf 14698537163)) (node (lf 131407411994831) (lf 137997836664840) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1400971) (lf 98959939239947) (lf 7969903249436533407766) (lf 1400971)) (node (lf 1351106279510409228) (lf 98961684070428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641372183) (lf 1053962166686400570) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 134701180829732) (lf 2056411) (lf 2056411))) (node (node (lf 15944596496403) (lf 900825487650652224) (lf 7969786163542802956324) (lf 15944596496403)) (node (lf 12282405043) (lf 119855223881756) (lf 12282405043) (lf 12282405043)) (node (lf 1126020317460381850) (lf 9150593976835685220424) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424537) (lf 134704670638150) (lf 3424537) (lf 3424537))) (node (node (lf 50029725442067) (lf 1080987064931844192) (lf 111063828348996) (lf 50029725442067)) (node (lf 175926222913568) (lf 1080958477025542188) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 1035945570495938646) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 855758700689211400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 100059182235659) (lf 720657308937617428) (lf 1409359877)) (node (lf 125906229502117) (lf 963853888913047576) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 1026920777310175286) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130525561656688652) (lf 679987) (lf 679987))) (node (node (lf 647179) (lf 1080962874132037643) (lf 7969759136447480545306) (lf 647179)) (node (lf 1433647) (lf 1080963973643681820) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 8043681241621995257920) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018097) (lf 1103512761730449446) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237015) (lf 1116998270033264704) (lf 104464745218086) (lf 1237015)) (node (lf 1098981675319574676) (lf 1080992560946429980) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123710025195735) (lf 1117002667207360584) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211559) (lf 5534689829625983565832) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1117021359777448042) (lf 972881979022819390) (lf 18143888187405)) (node (lf 13624713411) (lf 900818887158333492) (lf 13624713411) (lf 13624713411)) (node (lf 7584129097) (lf 1080983765792981082) (lf 7584129097) (lf 7584129097)) (node (lf 3277151) (lf 7010429357724455305228) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 125353654517788) (lf 130851816718356) (lf 13221666949)) (node (lf 11879637157) (lf 8634058094784834912280) (lf 11879637157) (lf 11879637157)) (node (lf 16175079631) (lf 1026920779055136822) (lf 16175079631) (lf 16175079631)) (node (lf 1728691) (lf 1130507970141470742) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1026920777309929479) (lf 7969903251635556663322) (lf 1140957193)) (node (lf 12819226795) (lf 1008911876090232860) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 8634085138372831739968) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 1130507971886301232) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 125353654517844) (lf 7969786166841337839658) (lf 1253401)) (node (lf 1107989974220161174) (lf 981879282807029804) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321377) (lf 1117015860944044116) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 6272586614173472079880) (lf 3211569) (lf 3211569))) (node (node (lf 35736342749213) (lf 1053925882802176024) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369543813) (lf 98964502904884) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498218) (lf 9150621013826612281444) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3309935) (lf 6493974566855176880140) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143286557491204) (lf 94567328596012) (lf 7969714098252183502870) (lf 9740205143286557491204)) (node (lf 90068884532267569981440010) (lf 9150666008041444212760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1035937872303685690) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 1130496975696117792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 119855827861562) (lf 7969849211738563002400) (lf 1204243)) (node (lf 16174686383) (lf 109959619084316) (lf 16174686383) (lf 16174686383)) (node (lf 1117015867454570696) (lf 1080973869248577608) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162383) (lf 16846143582) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929289) (lf 1117010364661170262) (lf 111062486171696) (lf 88520954929289)) (node (lf 35738356244535) (lf 1080958476085788716) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 136347898544212) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 93467615510536) (lf 3473723) (lf 3473723))) (node (node (lf 123158188531864) (lf 8412526029114077249560) (lf 123158188531864) (lf 123158188531864)) (node (lf 4899528713) (lf 1035926878798266420) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574827) (lf 1103458883646619656) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 96766418878476) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 963853892201398296) (lf 6125012668180596998164) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8412580072309605793816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772377291) (lf 9150449851752004452406) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 1130488178260787212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 900818890849321012) (lf 87971265249306) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 1035926877187244060) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 1080989262411497530) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105589) (lf 1130496976098770982) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 963875882702389312) (lf 7231979450987862016036) (lf 46731190542357)) (node (lf 12282388627) (lf 1080987063388209180) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 8855464086054305038408) (lf 745501) (lf 745501)) (node (lf 3244315) (lf 138004682096710) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 123154363039840) (lf 14898937926) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 8043600170231632674868) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 8412724223781565628506) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162443) (lf 8781505937789120135176) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 105557411463179) (lf 91269397528596) (lf 2483134469)) (node (lf 56628540203047) (lf 1035911484024717336) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 100064014532662) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 16845537300) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 98965375664180) (lf 10335338522) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 109955995090972) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 9150485886046581620800) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 16845717546) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517438318590189256710) (lf 981894679258415176) (lf 118758396592166) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 131949851967516) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973774) (lf 1080981565829988436) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326247) (lf 666607516339306504) (lf 3326247) (lf 3326247))) (node (node (lf 10477894764999764770828) (lf 136348771008632) (lf 8191264200311683235902) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 8486403092794760036404) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 8855464099248444571744) (lf 1925227) (lf 1925227)) (node (lf 3391845) (lf 5682272791614206427148) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 128652189450268) (lf 8781505944386189901844) (lf 73735)) (node (lf 96768164659336) (lf 8634085116382599184408) (lf 96768164659336) (lf 96768164659336)) (node (lf 1974497) (lf 1116992771602710582) (lf 1974497) (lf 1974497)) (node (lf 2007221) (lf 1130522263792844822) (lf 2007221) (lf 2007221))) (node (node (lf 3288473609) (lf 1035927979182309430) (lf 7453223284083444187168) (lf 3288473609)) (node (lf 16040583343) (lf 1080969471201902620) (lf 16040583343) (lf 16040583343)) (node (lf 103971162662587912732344344) (lf 8855464081656258527296) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 1130525564072607792) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768329) (lf 128652189450324) (lf 118758665027626) (lf 18143619768329)) (node (lf 34638576050203) (lf 8855301941074556616748) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564909216) (lf 1080989262411497556) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375413) (lf 8191047997842755108872) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777241) (lf 6641602569237720039448) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 9150566944242804670516) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 1053967665586847844) (lf 16175177963) (lf 16175177963)) (node (lf 3391859) (lf 720652910891106316) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13490004101) (lf 94567328809004) (lf 7969759134248457289750) (lf 13490004101)) (node (lf 1053937981860438154) (lf 94561892663324) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569875) (lf 119852807913530) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1130507970812559392) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 123154631229498) (lf 972865486348402720) (lf 1812127763)) (node (lf 132504104607917) (lf 125351037141020) (lf 132504104607917) (lf 132504104607917)) (node (lf 9150593986187843141784) (lf 8265105225299742343240) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293455) (lf 1130514569895690302) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394325) (lf 1035947770123173978) (lf 7969876242132420296752) (lf 119307817394325)) (node (lf 69823216705591) (lf 981879285223211052) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 8855419057754612645974) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 8191120055436793167880) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 810731504266543128) (lf 2617548835) (lf 2617548835)) (node (lf 5973286921) (lf 100061195747382) (lf 5973286921) (lf 5973286921)) (node (lf 61030076833839) (lf 1130491476527284232) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408255) (lf 9395814412) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548869) (lf 83571943637016) (lf 855760899712466956) (lf 548869)) (node (lf 12013838499) (lf 8486322012608304431128) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 1035927976698921014) (lf 118760746287240) (lf 118760746287240)) (node (lf 110620845065368920025317422) (lf 1130500272620437512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1138699) (lf 1053936880133685292) (lf 111060741341206) (lf 1138699)) (node (lf 26941055131661) (lf 1035922479140667420) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 136347495596090) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 1130534359092019232) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 128649974464523) (lf 7010510435711887654948) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 8456405020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586635) (lf 8265123239698251857992) (lf 6107586635) (lf 6107586635)) (node (lf 3277077) (lf 134703328313412) (lf 3277077) (lf 3277077))) (node (node (lf 972861642219094152) (lf 119855828156506) (lf 107764890763326) (lf 972861642219094152)) (node (lf 12886466734) (lf 8634112148975479734316) (lf 12886466734) (lf 12886466734)) (node (lf 1099004218327990436) (lf 8855446079352376918102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473729) (lf 107761266884616) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 83572212875288) (lf 693635711173345300) (lf 1597579)) (node (lf 125906229436579) (lf 7896107267041817853976) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663117) (lf 8412616117599299239990) (lf 1663117) (lf 1663117)) (node (lf 7584210993) (lf 1130500272888872972) (lf 7584210993) (lf 7584210993))) (node (node (lf 774698310208405636) (lf 963869285632622644) (lf 7453223280784909303834) (lf 774698310208405636)) (node (lf 103915460010125) (lf 100059450884124) (lf 103915460010125) (lf 103915460010125)) (node (lf 999917878962176150) (lf 1080992560946430010) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1941693) (lf 1103489671985922086) (lf 1941693) (lf 1941693))) (node (node (lf 99516071190661) (lf 1026926277485690944) (lf 7969903257133114802212) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 1080989262411497500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 9150620998433449492552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 1130534362850115672) (lf 3178785) (lf 3178785))) (node (node (lf 119857170497674) (lf 125352782102539) (lf 122060286967896) (lf 119857170497674)) (node (lf 1153027620231053472) (lf 1026919677798334516) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7584145509) (lf 1026940570264436826) (lf 7584145509) (lf 7584145509)) (node (lf 3359063) (lf 999873890375745544) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 5637373963) (lf 7969786154746709934100) (lf 9463472261)) (node (lf 11745419427) (lf 8043744270026546003992) (lf 11745419427) (lf 11745419427)) (node (lf 16040714443) (lf 9150566945342316298294) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130534358286712852) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 100064618512438) (lf 7453340374375221149722) (lf 1433739)) (node (lf 7449468967) (lf 126450682773532) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 1035933474257272896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 138000118366250) (lf 3195139) (lf 3195139))) (node (node (lf 118209782161559) (lf 117656804573268) (lf 8191210143922015158310) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 9150395803058917769260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 1080983764853276756) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 82472499068936) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 864774695634042904) (lf 1071967769371164742) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 981883680853753908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630361895557480490) (lf 1035951068054077536) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359083) (lf 7010456379322219577356) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 136347495137291) (lf 8781623037976501747732) (lf 1237127)) (node (lf 11812503688) (lf 8855464059666025971736) (lf 11812503688) (lf 11812503688)) (node (lf 16174882961) (lf 1026926274868150330) (lf 16174882961) (lf 16174882961)) (node (lf 8121147447) (lf 1130496975293464602) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 100064887291958) (lf 104464342564896) (lf 1187981)) (node (lf 62126769446957) (lf 981894675969933340) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043081) (lf 1116998269160849472) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293449) (lf 2007110) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 136347495596043) (lf 7969849217236121141290) (lf 48929945329673)) (node (lf 1414162721943142426) (lf 8486403088396713525292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024067) (lf 1117019159478976596) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 91268592222216) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 6715425574329711493144) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 9150593965840568942644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974509) (lf 9150639029324633423974) (lf 1974509) (lf 1974509)) (node (lf 3375481) (lf 7969732107153134878732) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 810731505138958360) (lf 909804095509413900) (lf 548899)) (node (lf 15235113123) (lf 900803493190123544) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 7379562420672666271798) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090799) (lf 1103489669972656136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 614411) (lf 1116987274916986924) (lf 855766397270605846) (lf 614411)) (node (lf 1351106279510458404) (lf 98959939239964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775721031) (lf 117656200593466) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708437720) (lf 16845668388) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161240211) (lf 136348770959418) (lf 8781415881189735350308) (lf 14161240211)) (node (lf 3959873587) (lf 1008926169741606940) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 8412724213885960978504) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277079) (lf 1130525565414785092) (lf 3277079) (lf 3277079))) (node (node (lf 32437673631771) (lf 1026943867054456843) (lf 122058542137406) (lf 32437673631771)) (node (lf 35738356162593) (lf 8855491092258906521644) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927751) (lf 9150611998930776129622) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 122054918258696) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 98965106622492) (lf 87970862596116) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 8855337958876459368472) (lf 12148056197) (lf 12148056197)) (node (lf 129755929673868) (lf 963870381587464246) (lf 129755929673868) (lf 129755929673868)) (node (lf 974947) (lf 134699570216972) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 1026919677798285319) (lf 7969741122048971030554) (lf 385041)) (node (lf 8707709976289488486540) (lf 1008906378532012060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568553951382) (lf 136347898544186) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640382) (lf 1130514568285077542) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810731505810817156) (lf 1080969471201902599) (lf 8781415882289246978086) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1080990361923141660) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364418639) (lf 1053952272424058952) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 5903588682303826657288) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 126452897923174) (lf 7969876249829001691198) (lf 15944730714125)) (node (lf 5033730115) (lf 864790090139303988) (lf 5033730115) (lf 5033730115)) (node (lf 7584145481) (lf 8855491117547673960538) (lf 7584145481) (lf 7584145481)) (node (lf 3342681) (lf 8781650052977196253192) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 119856096296988) (lf 111060607123476) (lf 10000375941)) (node (lf 15503581351) (lf 8855401009271242670104) (lf 15503581351) (lf 15503581351)) (node (lf 1974479) (lf 8634103147273783115830) (lf 1974479) (lf 1974479)) (node (lf 2056371) (lf 1130496975025029142) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 7453367395972985421850) (lf 1695919)) (node (lf 12819243183) (lf 900825483422728220) (lf 12819243183) (lf 12819243183)) (node (lf 48933972287513) (lf 963875881829974080) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 1130534359763107882) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 123154362794068) (lf 8781650069469870669862) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 8855256905078282829868) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321433) (lf 1035951066443415636) (lf 15101321433) (lf 15101321433)) (node (lf 3440941) (lf 8191029983444245594120) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 981868287690506264) (lf 6375596055) (lf 6375596055)) (node (lf 15369576645) (lf 1053941275965423668) (lf 15369576645) (lf 15369576645)) (node (lf 131407411962027) (lf 1080987064327864416) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539307) (lf 7969687071156861091852) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9739988966106397196292) (lf 810742494416699403) (lf 87970996813846) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 9150620972045170425880) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933443) (lf 109956800512058) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 1130525562596212762) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 5637619723) (lf 130852622024736) (lf 11879587985)) (node (lf 11879702701) (lf 1053952271081603100) (lf 11879702701) (lf 11879702701)) (node (lf 123709622395033) (lf 1026930672914825288) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 16443441240) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929301) (lf 1008923973335646294) (lf 7969903260431649685546) (lf 88520954929301)) (node (lf 12685058221) (lf 963864884029325356) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 128651317035092) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7969741112153366380552) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454609) (lf 810731501447970840) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 1026919679543509044) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 9150666053121420951658) (lf 1941677) (lf 1941677)) (node (lf 3506553) (lf 7010528436916257636364) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 83571944095768) (lf 7010438369321756573716) (lf 1204357)) (node (lf 55528894341157) (lf 83571339903000) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772278987) (lf 8412580088802280210486) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994799) (lf 1130514566271811592) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1663115) (lf 98965375107124) (lf 6125039693076896153626) (lf 1663115)) (node (lf 97318390292645) (lf 981883680853491740) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 1117012562409111610) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105595) (lf 137999715713060) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 900825487919087680) (lf 104464611000356) (lf 29139004465171)) (node (lf 12148170915) (lf 1026943867054456860) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 1008916276150272072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 138003205521478) (lf 3490073) (lf 3490073))) (node (node (lf 50031738724379) (lf 1080987065200279648) (lf 118760409858116) (lf 50031738724379)) (node (lf 106115691421873) (lf 819754092120686644) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526567) (lf 9150666042126304673878) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260743) (lf 7453340364479616499720) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 100064886702108) (lf 7453205263087864905748) (lf 2483101701)) (node (lf 125906229436549) (lf 981868287690965016) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 1035927976699134006) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 1130534357749841932) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385031) (lf 1080962875944468532) (lf 8781415875692177211418) (lf 385031)) (node (lf 3288719403) (lf 1116992771199516700) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8265042170506912530496) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 1130534359494672422) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238247673875) (lf 105562445430848) (lf 107763280150566) (lf 30238247673875)) (node (lf 1098977826827436180) (lf 1117021358502264860) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195727) (lf 1008923970718318676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 5682263782215928414216) (lf 3227943) (lf 3227943))) (node (node (lf 2214830101) (lf 128652189614186) (lf 999903577189695550) (lf 2214830101)) (node (lf 14161584323) (lf 8043681235024925491252) (lf 14161584323) (lf 14161584323)) (node (lf 8121000009) (lf 1117012562812010586) (lf 8121000009) (lf 8121000009)) (node (lf 3318163) (lf 666609715362562060) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 126450682527755) (lf 855765297758978068) (lf 13221798021)) (node (lf 11208532105) (lf 981868290106933272) (lf 11208532105) (lf 11208532105)) (node (lf 1843401) (lf 1035927978309894198) (lf 1843401) (lf 1843401)) (node (lf 9224480056518695862450) (lf 1130511268676403222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 1026920777309929483) (lf 8781559990880253329434) (lf 2214731789)) (node (lf 16040452267) (lf 1026926274868150300) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 8855446067257749012544) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 1130511270421233712) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 126452897726548) (lf 8781442906086034505770) (lf 18143619768341)) (node (lf 1107986125593821334) (lf 1035922479140782124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821465) (lf 123153758814292) (lf 17248821465) (lf 17248821465)) (node (lf 3244337) (lf 84671522357256) (lf 3244337) (lf 3244337))) (node (node (lf 53328528793629) (lf 1080947480969052184) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026930679425286276) (lf 8412679166894570913844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 1035953267077333092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342703) (lf 87970325725196) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205143287027277830) (lf 900814488306286599) (lf 7453223278585886048278) (lf 9740205143287027277830)) (node (lf 129204361715875) (lf 1080947481909264408) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430134467) (lf 1080973869248479290) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 1130500274231050272) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 119852807700491) (lf 8781505950983259668512) (lf 1543675923)) (node (lf 12953460909) (lf 117653516222492) (lf 12953460909) (lf 12953460909)) (node (lf 1008925627905540248) (lf 1117002666804412488) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211535) (lf 16443621486) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394327) (lf 1008926172358901850) (lf 118759067680816) (lf 119307817394327)) (node (lf 69823350956091) (lf 1116987273641623596) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 8412697199984778100822) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 7010528434717234380808) (lf 3522875) (lf 3522875))) (node (node (lf 123158188531856) (lf 8486313005409049673752) (lf 123158188531856) (lf 123158188531856)) (node (lf 5973286981) (lf 9150639001836842729524) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574823) (lf 1130480481410842632) (lf 69826572574823) (lf 69826572574823)) (node (lf 3416479) (lf 7010555458514021908492) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 1008889888475185176) (lf 6272586620770541846548) (lf 1335431)) (node (lf 11611185315) (lf 8633941001194523066392) (lf 11611185315) (lf 11611185315)) (node (lf 129206509461699) (lf 900819986669961270) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913600174) (lf 1130491476795719692) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9887652990688889487364) (lf 98965106884660) (lf 7010483408616565243930) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 1053941275965161500) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610110881943) (lf 125352782102586) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105581) (lf 1130500274633703462) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 981890281211904064) (lf 855774093852000292) (lf 46732801155093)) (node (lf 819754100241744018) (lf 1117015860944044060) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794709) (lf 9150611991234194735176) (lf 794709) (lf 794709)) (node (lf 3277083) (lf 1130522267282505802) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 123154631475296) (lf 15972810822) (lf 85232590957989897477251082)) (node (lf 869299194305052832) (lf 8412535051706494795828) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130857387704486) (lf 8486511200076538052698) (lf 130857387704486) (lf 130857387704486)) (node (lf 3195211) (lf 882780298453483528) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 105562444922908) (lf 7969741118750436147220) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 1053925882802634776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695947) (lf 8043744286519220420662) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 1103489670777962516) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 100059450884107) (lf 111061009776666) (lf 1187979)) (node (lf 3154468903) (lf 5637619740) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 900825487046672448) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 1130507971483648042) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546404981246148614) (lf 1008916276754251848) (lf 122056931524646) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 136347898544156) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373654) (lf 1117010363385823316) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162411) (lf 7969660047360073564168) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 774702701744455704) (lf 8191327250706466537534) (lf 2214846491)) (node (lf 1017928978064244931) (lf 8855337974269622157364) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030076604459) (lf 9150612004428334268512) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 7453160222693544607756) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 131948911755271) (lf 7969876226739257507860) (lf 188423)) (node (lf 11812520100) (lf 8855446045267516456984) (lf 11812520100) (lf 11812520100)) (node (lf 1843345) (lf 900825483422728250) (lf 1843345) (lf 1843345)) (node (lf 2023543) (lf 1130525562327777302) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1053942377691824182) (lf 7969732118148251156512) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1116998268757737500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103972048106303450790821912) (lf 1026926276613275712) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178761) (lf 1130534360165761072) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233367) (lf 131948912214027) (lf 130853293113386) (lf 48930482233367)) (node (lf 32439015923739) (lf 9150449846254446313516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 1117018059967332436) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 87970057289736) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293661) (lf 7379472332187444281368) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 981883683269722164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726117) (lf 9150666049822886068324) (lf 15906726117) (lf 15906726117)) (node (lf 3424627) (lf 7453205258689818394636) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10268844169) (lf 981879286095626284) (lf 7969786155846221561878) (lf 10268844169)) (node (lf 1053936882281627786) (lf 900814488306286620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 981902380672499858) (lf 123151745450042) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 1103489671583268896) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 125351036928011) (lf 7969903254934091546656) (lf 10134659219)) (node (lf 132503030833297) (lf 126450682986524) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454455960) (lf 8412679177889687191624) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326223) (lf 1130522266477199422) (lf 3326223) (lf 3326223))) (node (node (lf 119307280490633) (lf 1035947770391609434) (lf 972874282441424944) (lf 119307280490633)) (node (lf 96111964126363120197550110) (lf 8486511174787770613804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778560549) (lf 9150566962934502342742) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8781415865796572561416) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 819738698957897752) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 963870381587251254) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324303) (lf 1103472077786349576) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441023) (lf 111060070252556) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286731) (lf 83564762955787) (lf 7453340366678639755276) (lf 286731)) (node (lf 15235063971) (lf 9150404799263056248856) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1080963973643714614) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 16442785800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 106507) (lf 1080958476085460999) (lf 118757322850326) (lf 106507)) (node (lf 24741897609229) (lf 1116987273641295900) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704818709) (lf 8456405050) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284696) (lf 1130494776941264932) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 128652189450298) (lf 93469494558756) (lf 12013723795)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 8486484168583169130568) (lf 6107521051) (lf 6107521051)) (node (lf 3162391) (lf 138001863196740) (lf 3162391) (lf 3162391))) (node (node (lf 972865490711134344) (lf 119856096591962) (lf 12751257662) (lf 972865490711134344)) (node (lf 105565935550638) (lf 8855473077860397006892) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074083391570215076) (lf 9150593984532266614870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 9127378952) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 94560953008139) (lf 7969687075554907602964) (lf 1335443)) (node (lf 12148121765) (lf 8265042148516679974936) (lf 12148121765) (lf 12148121765)) (node (lf 13624713357) (lf 8486403093894271664182) (lf 13624713357) (lf 13624713357)) (node (lf 141303419363505) (lf 16442818572) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 139275) (lf 981883680853491723) (lf 7969732114849716273178) (lf 139275)) (node (lf 6936768500368374268044) (lf 864791188308672540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002144061571222) (lf 128651317035066) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058959936815292) (lf 1130511269750145062) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 810731505810817156) (lf 1035933476472012864) (lf 8191327236412815376420) (lf 810731505810817156)) (node (lf 169328347742228) (lf 1117018059967332380) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701915) (lf 1035937873914544200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 1130534363252768862) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 125353654730852) (lf 130856380121176) (lf 18143888236565)) (node (lf 1153027620096835744) (lf 1053941275965210676) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 8121016421) (lf 8634112174264247173210) (lf 8121016421) (lf 8121016421)) (node (lf 3490135) (lf 7969903241739952013320) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 9328820252) (lf 104463537258516) (lf 10000343173)) (node (lf 12282290339) (lf 8265105198911463276568) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 981884782781349942) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1130488178931875862) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 100061195714571) (lf 7969849208440028119066) (lf 1695883)) (node (lf 7449600047) (lf 131948912001052) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 1080969471202066496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 119855827861588) (lf 909818389160575014) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 7379517379178834346028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338081) (lf 1117012562409111636) (lf 6510338081) (lf 6510338081)) (node (lf 3326251) (lf 7231799291609604079624) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 900803493189877784) (lf 999917870841004102) (lf 4228112411)) (node (lf 13490495683) (lf 1008905279020630068) (lf 13490495683) (lf 13490495683)) (node (lf 13355938164155175485482) (lf 8855491120846208843872) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 7231817308207136849932) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 136348770959388) (lf 5903651740395191353366) (lf 1368199)) (node (lf 1400875) (lf 9150611964845915668504) (lf 1400875) (lf 1400875)) (node (lf 1080987069697294480) (lf 1035933474257109050) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8523800679) (lf 16845586458) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 105557411708939) (lf 10737991712) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1008916274136809500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311441666201) (lf 963880277192114248) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326217) (lf 2056262) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233353) (lf 136348770959444) (lf 8191210146121038413866) (lf 48930482233353)) (node (lf 11584834533905444192282) (lf 8633977040986658373676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504023779) (lf 126452293746772) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 7010510420318724866056) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919787536) (lf 810731499703140376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 8486529193584326639668) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 9150666050922397696102) (lf 16175177901) (lf 16175177901)) (node (lf 3408249) (lf 91268860657676) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738704393715736) (lf 5682272796012252938260) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 83568521330712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 864791189650931766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192058063) (lf 1130511267736879112) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155211) (lf 94567329153068) (lf 7453340372176197894166) (lf 1155211)) (node (lf 1351106279510458380) (lf 864790088797028380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 1026940568519524410) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754200461528) (lf 1130507971080994852) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7748434236364146507923) (lf 8456192011) (lf 96768029491236) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 1026940568519524380) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868826) (lf 8486511190180933402696) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293463) (lf 1130534361507938372) (lf 3293463) (lf 3293463))) (node (node (lf 50029859676187) (lf 1035951068658057312) (lf 130854635290686) (lf 50029859676187)) (node (lf 175926223028272) (lf 9150638997438796218412) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449927719) (lf 1026938371241181270) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 130851011411976) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 98959536390155) (lf 7010483405318030360596) (lf 1089541)) (node (lf 15369412773) (lf 9150485864056349065240) (lf 15369412773) (lf 15369412773)) (node (lf 1695823) (lf 981884780365381686) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 137998105100300) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 1026919677798285323) (lf 93468823470106) (lf 647185)) (node (lf 8707709974640019669132) (lf 1026920777309929500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 900825484228100160) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 1130522264866586662) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 98966046916740) (lf 1080969471201902603) (lf 96768163708966) (lf 98966046916740)) (node (lf 103915996881045) (lf 1117019159478976540) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 9150666034429723279432) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227941) (lf 76974940848136) (lf 3227941) (lf 3227941))) (node (node (lf 1946378261) (lf 126453166358630) (lf 8781532989073698357310) (lf 1946378261)) (node (lf 5033746499) (lf 8043645206227906461748) (lf 5033746499) (lf 5033746499)) (node (lf 8121016393) (lf 1053962168028708954) (lf 8121016393) (lf 8121016393)) (node (lf 3211615) (lf 6272559594774731063308) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074117765) (lf 123154631229468) (lf 118757188632596) (lf 11074117765)) (node (lf 15503646887) (lf 9150548914451132366872) (lf 15503646887) (lf 15503646887)) (node (lf 15101190345) (lf 8855464076158700388406) (lf 15101190345) (lf 15101190345)) (node (lf 1859795) (lf 16442900502) (lf 1859795) (lf 1859795))) (node (node (lf 927837190414745734) (lf 1008906378532012043) (lf 972862187813519386) (lf 927837190414745734)) (node (lf 16040468655) (lf 105558753935388) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 981890280339488832) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 16443113520) (lf 3293443) (lf 3293443))) (node (node (lf 963870386017198214) (lf 123154631229524) (lf 96768432144426) (lf 963870386017198214)) (node (lf 855784546461073558) (lf 864785690750566444) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025179297) (lf 1053965465221333076) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 5903651732698609958920) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 1026904284635299864) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 1080962874132299828) (lf 13490495621) (lf 13490495621)) (node (lf 131407411765419) (lf 1117015861346893920) (lf 131407411765419) (lf 131407411765419)) (node (lf 3244399) (lf 8781343810401557757964) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760533807327459983364) (lf 819749693805658123) (lf 7010483406417541988374) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8855491081263790243864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 981894675969933370) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 1130534358689366042) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 9328820282) (lf 855771894828744736) (lf 1319057)) (node (lf 132503030849709) (lf 1080973869248479260) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930329) (lf 1035937872303784008) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 16846094424) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 1026938369496236043) (lf 8191327239711350259754) (lf 84122774184073)) (node (lf 105565801316524) (lf 1008900880974118956) (lf 105565801316524) (lf 105565801316524)) (node (lf 15772475619) (lf 1117024657037197396) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 8191102041038283653128) (lf 3391803) (lf 3391803))) (node (node (lf 105563922038928) (lf 7896017195049270280216) (lf 105563922038928) (lf 105563922038928)) (node (lf 5973286983) (lf 8855473082258443518004) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 1117021358905032810) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 7969759128750899150860) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 83568521052171) (lf 675621312663830548) (lf 1335429)) (node (lf 55528894275589) (lf 7379562404179991855128) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698504387) (lf 8486367065097252634678) (lf 14698504387) (lf 14698504387)) (node (lf 1080995317913796814) (lf 1130525561388253192) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 864790088797028363) (lf 6272613645666841002010) (lf 1155085)) (node (lf 97318390292621) (lf 1008905279020367900) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 119855223881786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 1130525563267301412) (lf 2056429) (lf 2056429))) (node (node (lf 46731190509587) (lf 105558753935371) (lf 111061680865316) (lf 46731190509587)) (node (lf 12148170899) (lf 1035951066443415580) (lf 12148170899) (lf 12148170899)) (node (lf 794715) (lf 8486529204579442917448) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 138003608223814) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 1117015861950873696) (lf 13556596806) (lf 50031738740763)) (node (lf 106115691323553) (lf 7379517383576880857140) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 1080981566769725526) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 7969849198544423469064) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3892543499) (lf 7969714097152671875092) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1008889885857841176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 1080963973643927606) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1130494775867523092) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 1116991672963498036) (lf 7969786158045244817434) (lf 647199)) (node (lf 3288719399) (lf 100064014286876) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 8486403099391829803072) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018049) (lf 1130500274902138922) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832447000599) (lf 109960223162440) (lf 11140644902) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 128651317035036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162959) (lf 1026938369496236116) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 5903624711100845686792) (lf 3260711) (lf 3260711))) (node (node (lf 2214830093) (lf 1117024658312331376) (lf 1071961172301365310) (lf 2214830093)) (node (lf 15235326147) (lf 8265042163909842763828) (lf 15235326147) (lf 15235326147)) (node (lf 8121098313) (lf 8486529217773582450784) (lf 8121098313) (lf 8121098313)) (node (lf 3342687) (lf 7453151215494289850380) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7231862348606289805445) (lf 126453166161948) (lf 7453340371076686266388) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 8412724187497681911832) (lf 11879637129) (lf 11879637129)) (node (lf 1974473) (lf 1053942376819408950) (lf 1974473) (lf 1974473)) (node (lf 2040053) (lf 137998776188950) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 1026920779927552054) (lf 8781623041275036631066) (lf 3288473613)) (node (lf 12819226791) (lf 1035933474257109020) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 9150593972437638709312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3514795) (lf 138000521019440) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 126450682986507) (lf 104465013653546) (lf 13745439023113)) (node (lf 1107989974220062870) (lf 94566456180780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272225) (lf 1035953265466703956) (lf 15101272225) (lf 15101272225)) (node (lf 3260721) (lf 7010456377123196321800) (lf 3260721) (lf 3260721))) (node (node (lf 35736342749209) (lf 1116976278524887064) (lf 35736342749209) (lf 35736342749209)) (node (lf 56629748359235) (lf 8855401024664405458996) (lf 56629748359235) (lf 56629748359235)) (node (lf 9224435015574619766954) (lf 8855491123045232099428) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3482023) (lf 7010483400919983849484) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9731907717) (lf 900814488306286603) (lf 7969732112650693017622) (lf 9731907717)) (node (lf 783720904639398026) (lf 1116976278928293912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134419) (lf 1117002666804314170) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 16442982432) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 119856096297018) (lf 7969876233336327274528) (lf 1812111379)) (node (lf 11879686289) (lf 119852807913500) (lf 11879686289) (lf 11879686289)) (node (lf 1117015867454570648) (lf 109959619182664) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244303) (lf 16846274670) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 1008926172627337306) (lf 7969849220534656024624) (lf 119307280507017)) (node (lf 69823350956087) (lf 8486466138791496826924) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 8486484176279750525014) (lf 15772442787) (lf 15772442787)) (node (lf 3211583) (lf 765686708141637640) (lf 3211583) (lf 3211583))) (node (node (lf 1008911880453030032) (lf 8855247886883911794712) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166948361) (lf 9150666023434607001652) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 1130485978969063432) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 7969786150348663422988) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 1008889888743620632) (lf 84672327663636) (lf 1597575)) (node (lf 12148056227) (lf 8855301930079440338968) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478159274122) (lf 7896107283534492270646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317645164718) (lf 1130493675819008012) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940485) (lf 98961684070411) (lf 7231844337501482516506) (lf 9731940485)) (node (lf 97318390243469) (lf 1080962874132037660) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631447) (lf 1053968763756265530) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105533) (lf 16443031590) (lf 2105533) (lf 2105533))) (node (node (lf 46732801187861) (lf 1008911878707740736) (lf 7453340379872779288612) (lf 46732801187861)) (node (lf 1482805) (lf 123153758814236) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 1026930674659786824) (lf 794653) (lf 794653)) (node (lf 3326235) (lf 1130525565817438282) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 1080989262411497479) (lf 118760812511306) (lf 85232590957989897410068490)) (node (lf 1153027620231151792) (lf 900818886352912436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135255434215590) (lf 8855446081551400173658) (lf 135255434215590) (lf 135255434215590)) (node (lf 3244363) (lf 7969876220142187741192) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 109960223064092) (lf 93468420816916) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1080947480969510936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827023) (lf 9150548930943806783542) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 134700107087892) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 100064886734902) (lf 118757591285786) (lf 1187975)) (node (lf 4228243499) (lf 119852807700508) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 981890277923520576) (lf 66526426882121) (lf 66526426882121)) (node (lf 1157561459784024256) (lf 1103489672254357546) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84023517546408279781031942) (lf 1117002668079775816) (lf 130853024677926) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 7379508371979579588652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269373646) (lf 117656200593492) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 5682272789415183171592) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 810731499300290584) (lf 8781623061066245931070) (lf 2214846487)) (node (lf 1613893) (lf 9150485879449511854132) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1026943868799320160) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539301) (lf 6125012663782550487052) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 131948911755275) (lf 972858889278636052) (lf 319495)) (node (lf 96768164659336) (lf 9150593950447406153752) (lf 96768164659336) (lf 96768164659336)) (node (lf 1974417) (lf 105558753935418) (lf 1974417) (lf 1974417)) (node (lf 8523817079) (lf 1130534358420930582) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1080963973643681803) (lf 91270202834976) (lf 9731940489)) (node (lf 1450033) (lf 105561572507676) (lf 1450033) (lf 1450033)) (node (lf 123709622509769) (lf 1035933475868033088) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211529) (lf 16443228222) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 131950724382804) (lf 7231979454286396899370) (lf 48929945346057)) (node (lf 1414164371814629418) (lf 900814489111822380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 125352782102612) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 7969714090555602108424) (lf 3424565) (lf 3424565))) (node (node (lf 35736342700049) (lf 774702704428941336) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 8412724202890844700724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941739) (lf 1080989263351119972) (lf 1941739) (lf 1941739)) (node (lf 3506547) (lf 7969714092754625363980) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13490069641) (lf 1008900883859898412) (lf 104463671476246) (lf 13490069641)) (node (lf 1053937981793255562) (lf 94563637493788) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933397) (lf 125351037141050) (lf 5704933397) (lf 5704933397)) (node (lf 1117028512710705334) (lf 137999447277600) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 125353654517818) (lf 8191264183819008819232) (lf 10403094675)) (node (lf 12953460881) (lf 128649974677532) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 8855401035659521736776) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 1130525565012131902) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394313) (lf 1053962168901124186) (lf 999895880608301104) (lf 119307817394313)) (node (lf 106115691372719) (lf 8486529189186280128556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603336999258325028) (lf 981902374967394390) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 96766150443016) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 7084369463003828371480) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 981884780365168694) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 1130494775062216712) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473791) (lf 118756651761676) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p34142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc439c86c30da21b743cb92b8a5cf0ef497092cb1dee3b4415d8e9b1d8a380c21c80db084a3b1c1d783df0f1e1e5c36186d10dba1ce40388003047d4b9639a81c90d964b8e37b80baa5c3023c34882d304f60a6c12d52db81761bcc37b86c30d961b743c992b9a57201c2054c3bd1dee3b4404080a925ae4b6a96fc0bb07be1bdc96ec7e30f2539b60d2838507120e2c19d82eb0ea21b0c37987310176090473652db811e1a4412e8ebb05a64b6614d827aa5af4b2c32086490b460aec34b86950c72100c31586870c4a29ac96b8d631bce1d4426786c31d5e1cc496652d78d22378c650826905d14b463ac82e8a597017c0308eaa9cdb065c73140a981be023c1de86410c92168c77b8ed101ba02a473686970d2a1a4c34891df0c56109474086250b7a378a736c0650d2610fc8ef80cf05a639ca054c0a905764b3c73692cb25a14b5611f92d383f209fa968c081008a019434c86970c9a192c32486410c720ffc20185810946053c0a5833b004e03f4120825d06663a6c14d82369cdb023c3488e6d1d954b3e77980a905764b2c75092cd83fe08fa965c0af01521ce436887971dce0f9c1ef83e3075612341ff84031e154b261d783dea58f09a465052c58d321a54326864106aa0e9c1c1529f875e124c1f24e6d85a609ec14d825c972710e476b41a5812206921dec2d7077a0e141c4834b0d2a1a641d3869323be4a447364b8d8d222e1c5c98b8c877b3bdc96283bd25360b5c033929f070a0e241a5824f1da238a41c5828524ee10bc96380ef019d4b1e348888f110a17e44414b938bf22e4a94fc2d7253d49de045828501ae49da962c3bd25364a1c75d52c380da000409c52c181320b9c95fc6eb0ea71fcc3a952bd812a4aee21e80cea56f1f8c38552b18d2e1a5431552af8e1649963f186f6877b0b5c93283bd011e4abc0338ef70d321a541c28389019e0e2c1d3834b25224ac414092b68eb31b443ac52b78d264adc8ef8e6da57639b40e68e46a57707140e48e5ca56f4adc76852b9800a0f7a95bd2b5085e49dc06d86970d2a1a4c12a824f1bf2384c315843d23fa18942c68da8a4ef0aec93b805d00c2395a95ac08901163992958c201009e1a6434b864d0c96192431c926d0666043c11b920d079616021dec2d7011e4abc0338ef70d321a5c326864b05524ac41c2838907160d2c93280cf252249b408792b51d7639447688e6705820714044842f0c96192402e927701b63824022843d241a10a41de52b59da24ad4746526d811e49b295ac2831d751c1e3f88706a51f01749475271817649c436e52b38fa21c72958c2d7048e0e22932c6990d2a038493252af8d22082413f52ad859a0bd41c252ab8946052a954c2b700be02ec93b86f707161b2c1c18735067608f2953c1c502714a961c292a385ae0d52950c7f10e614a7e34c869524c94a763f98718a5371a6434b8691055a0ac404982d3040609fa94cc7f10f1d4a5e3f986f4a52b0b341cb8384a5271c940f252918d26068e04881a2a4df49bc0d4808f1c6949a6326864100ca019c1aa9268a51f03ec05d86f30dea1bdc36186c70d961c9438c870b03ca066c292813aa51b03f40a4470d8e1a1f4439b528b827201b438387f10db94a263f98700a50f1a4493ec09324f94a162128e34a5071b4439c52818ff61f1e3fa87c6a4ff1ce405d86d10df5069634981a4a4fb0b4c13d527b8122069293cc1ff0479069608281a4a4ef0b9c93ac0bb24e71d44938c7f10de549be0d381a91c8a38d4936c04d014949ae21b8f1aa4d303241c4526781820e22932c3a70709498e117921ca4c31a4c92fc091034949762c88f1aa4b70b6c1c252598d2e1a54348837f060218ac3b5c4410c411b6636c876aa46b48d43b65257a4761b6e36d87f6a4ab01f40c35253828a0d52928c65f0d5d48c6918876ca49f0c2c926c6850646492e3f3875d8fea1d72923c65b248d1e963d286db8db61f9434252498cda0f6c24a524786260cca922c6570d6e1a2a921c6570d661a22920c65f0d0948fe103802ca47b1b6c3bf523b8cd61aba91cc39106861d963bf875f8ff21d9236ac75f07221b543c152378fee48d63fc875aa4670c2419147dd826e0d0a38ac7dd0c691b5e36b8714a4631fe43f2522f8cae1a1a916c6d50ed20d0a915c7f90f4948a69128654a44f1fac3af5225804e00a42bc522385a609da910c66b06ee0d0214cc203053209da90fc32d0202049a90ec65b06d20cc2347c6b50d1d486e17492198e621fc43a8521786d61a9a90ac0c303e1484e03180e702f2020a908c795241f1f44386520d818e032c0164207840a081c32a520b80c603bc0bf840301054826073817303dd481e22380ce88fb040c23e5205887e14ea901c6b70d1d4806339868ca3ff039c0b981f0a3fb13fc8ef91e4a3f705ec27e51f982da47de07e8128a3eb13ac34751f38cae1a3a8f8c553087e119a8f7c39b23db03b418251eb859e187a255c4ab0c8a12928f4c5590d4d479e2a886a6a3cb38542848e16a3c7196c1178588a3c307bc0f886bd0d4d477e2a991dd887e14fa11ac06301d60ffc041422588ea11dc329863d066208d4112802ca3b7082413b47bb8fea1eea8ecc44f08c6033a8ebc6ad23ab1f948e9c7f90fed474633184c30d09473e3328684a39b0c341b9835ea28b47048da85932289472e10482d104a1) (ReplayFast.packedGroup 6 0x49ae21d926a83ab075412053138d26311c1ba8bfe8ef71f443bd5311859a0e22987c0fb038a022c1ad833d03324bcc986d2b70e354a5e00780bb252e1b123a2c7b50e894c1e9838e6ea5f7080c97d530b819a119a984c065093a052a983c35b1d994c161648e9a8f331df43cc5303811e1a4414b827aa6031bd405d52ff81264b2a97ed2d707254bee3488093052a09f297cc6490c82167a97bc05b01a6026403792f58dc21bb2979c0fb02714bc61ad826ea5df0b341c252ed811609ba975c375071d4b2e34892caa5d31fec3b7c7f50edd4b9e02d80d9037e078c09c92b70e514b963e887428de31d143da86f08d87023c071829f0d854b5e3f48782a5970824168827e947b28f408c811d15fd28f651e811f13a51b3e3da86cea59312b40ba84a2a58f18a430e47e98fd61fa2962c6fb017520063d387b910011e8e3fa87a2a57f0554191527786160c8a91ed27707091db61c7923d0ed94ae61298350a497492c19052b185d6188c30b52ab8cd214a435752a986160c8294dcefb086a3c0a93bc2db059a02a293ac30d06f60d828f2c0e124d91fde3fc87f724a11c0638087f30dbd37e68f28df8a4cb1a4c8ef4e5b9cb60b7c054926185b61104909c6490c821a44744c59f0c41398622080ce9cb70b7c05482db0d22496c1c4824f24b2186272ac4371d55394606f8b869c930c2c9094e479cc2391c0de8e489c9709c470fc0bb252e1cfa39ec7f10e792e2e5c58e1f1c4538a65bb8e1b8062026a5aac05f24f22d541204df78fc61cd25c5c289050a3a225c2c7290dc31f8c37046d18b7a3ab209fc05d01764abc09f40a9877a3bdc76880a91ca21b447568eab0872392c326864106aa0e0c5c5838b05a6386c74d927717091b460548ef71da20aec1de86930d221934320805f24d20d54962838324ce2e2c06280cd05a6499420f801900520ea41d992611c52395c72a8e4d0872164c96687390da21e5c1ef83e707da0fa46fb8e5b02fe020a714c38b1d763b9c7338439038a49dc2128e28a4cb39447755213864248d41b0520b8ff21db28fec55703ed39860df81c51cc139b639f875305d139460548e511cda0714777d2911ccd39b61de80a9258a2e2c16980c50c8219341aa83830716499c7368ef7086a023476886930d22192c75d85bd24ee38a49488e6723be3bcc28491fd01b63824022920b1dde129c2478d78a3fb07fc954828105061b0c7464e1f8506387a791c047242539b61de8ea09c3707149488e6297171934320835507112df675685931e2102a60548b7d1715378e95f809c8dd71fcc3754b8da4ea0ba25c5c3bd1dee2e262c68eaa970b10947104b7d9dee163c0544b77884a38ba5aac5931d891b1e07286c3809e0292345c08b00be07fc96682710e661a1e3f9873e83ab499439a41a580be4b32054cef71da20ef434b86950c9219042d186c3015218943158691258e378a054c0a90d86022c1de92cb034a3bdc76882bb03aa398c0ff92cd0e661b1c39f82710b7a1094735426d8be636aa0eac3bd0c8219242d18ef71da24ac4312868681531b0c04583bd2596190432485a3034a3bdc76882bb0d261a4494d80a916ee2e2414280d716f22d545c28a8504da06543458e631cc22df40ea92a89713022c7108e1b1c3a4b3406e81bd24fd2dde349842f087610e47178f17050a14fc345c45b16ed02a60548ed11dee1a4c5c4868b087610e48ef8f1697130194349864b0c82034406d80d71bea477c0b9808323fe00542ab92aa8d174a6c361808b077a4b2c32086490b46069477b8ed105761a4c34580c101860e1473681ed050a14fc8fe468ba5361b0c05483bd0c8219242d18ed10d163bda5bbc691170a2e2c2f98b8c8d174b2c0d282bb0d2a1a4c32586410c72477c8fe828516f22e2c5b292e70d16128c5c48b770a5612fc79151fd8116388470d8e3325ca4b32736c2bb0d261a445bc8b55170a2e2c2f98e6c8d870ef496581a51dee3b4415d91fd25723a6c7628e030872036c9648e2300621b0c1f88ec925ae03bc97352d79c46399495a92d71ce54b9e0ba92e18aae07c296bc1bd03524b3e05d809b0de61fc437452c9a3fa0ef495c8e031d8a4b9c1f684291d814ae6348809305a609ec970929aa3fb02a403286990d2a1a448fe809305a609ec13f83852536005c06f808302e60e9a8fec3bd0c8219242d181a51dee3b4434b86951cca18943158686970f023c02280a48e632a1454d821516411bf62f98b308d971a4465185f3193d1a1e3498da91942065459640a9877a4b2c32086490b463bdc76882bb07ce02a494d92870d96388c74d8ec501ae10e43618e0301021a5c34a86410c72100c31586871d9218946b18a6b099e379a361c0310e6201c411f86dd001a1b0c3c783de8d9702a494d83e7077a190432485a31dee3b4415d86910d961bf422b91fd050a2e145c585f3170d47f69658e211c5e37d496684390e611bf604092d68d971a4c06e80db01ae38746fa91df259d02a61f383bd0c8219242d181a51da23bdc05492e1256a4b9c21282bb0d261a4436986cb01ba036c6fd8df91c2a47f42de8da68da710d421c8f108d974b2c34986910da63aac7348f11259a16f439a8c9f1b4e1b2c0cb92e28da71b4c96687390e621b4470a879725911b4e34986911cc63ab42de83af193e369c1ef81970f3202ec36986fc8e63)) (q (ReplayFast.packedGroup 6 0x153478e53178e320224005933ea5b310fc78652d5800a01c2753c591259938de1f88f249bc7071c78680890d261a4471b80950886107c01583b31d4e3b249b1827f04fa0b2414092d51e363b5c783803716ee378c9ab52d588723c3c9428cab006e4bd404e4ec9812a1a4c3488443083e0ecc29f83710d321a547628ec108720fb4766842526de477c22a8e23059e39cc1d181a91d6e0e345664ea78d26110c2a1848b012a1a4420f83b30752007c015837100b63b24965936304fe4ccc16480bb0de61bdc3f887e30dba1e4c6558ea727163aaa753c05b07ba0f941f685931d4d3b263498443012a1a4420f83a900b63b1476487930fc61bdc05d82b326de4c5a71bcf0d25aa1b4c96c82c7038e3c34044805b01761bdc3f187931c6e4bfc7638ec525fe0ebc21f8ec980b61a4c2a1853f09160f741f88ec89c6f4b64786931f1c6e4e462838f10a717024c37b87e30e6a1bcc3f887510dba0b1c02d86911dae4d5c140827d004e07e4101823d1d2a0cec19e93231cae054c0a45357858e1a4c173838d1d5f477c73f4e3781260b1c04481c700b602ec37b87e30e6a1e4c37987f10dba1a4471b8ead16fa08fc12081f9001a000c19d833d04fe0f940368e590192122c9c54e378112016c05d86f70fc61e4c34983af26ae086406685430a7e122c1ee83f10e5b1534757421981261bd43f986c50de61fc439686dd0112016c348827b04fe0a0400b802703f2080c7438035001e01b410c80f702a60c7c0968e36a6af0ebc049805b01761bdc3f187930d261a442c983e50916150c066827f03f249fa98fc2c70112071c02d80bb0dee1f8c3c98ec71d363b1402d8693075e164c1f2848b087e150a96ccf0d25aa3c843698ecd01264b2c1b89333038e022402d80bb0de61bdc3f887e30dba1e4c78d8693075e4b641f88f25087e153429f52d98126016c349869107ba01c42458031006a150c71a8e99019a4b6298ec6f70fc61cd437987f10dba3b3404992cb1d6a0dc4999805b0d224c7416481fb264609fc11e8153003a009c19d833d0292397a96ac1c70112016c348844725aa4bfc16c861d1d8a4e549c887930fc61bdc05d82b926ad4b569c6931f25aa4e569c9935f1d894e4e218938ea63f0ae41618e9ca5ab111c0e3808900b61a4405d86f70fc61e4c39a93911d8a4b5416a931ea6cb0b549b252d580b61a447558ec501260b5496a53918d26111c2a1848b0a7e016c348938f075e0f941ee858b07e2188416a8ec98a9a3b229c7d35f1d8d4e3622393598c92190434882cf1d113c362818ef292033c3404481c706b62402786c0d326b1240679382c11e2e10e402d80bb0de61fc437489011db610949c28e3292033c347938f1708720b0402d80bb0de61fc436e86f70fc61e4c39a89011cbb0b2c9b549019e4e0b0478b843900b619243208eb10b4607fc2c9824312020f7c1f1833b067a00142458e5d00de4e2e0a9814e9e1b3c5c1f684211e194e267588f270c9219043488f170b464e1e2c98c9ea6070b249815385850a1bea9c1c33b07114dae04a86930d2210f4078936b083d4e0634885f30bea1b2c9a1c195165532ae02d8f1b26863c3a37dc0310139181e37d87b50fa63c84160926b06b61aa47888f211956188c2c6860699571a4465386490c8232ac2f8859919454dfe79086490c82168c5be8ca2a6fb1b843a0536f812a11143498691083e007c9b7861ca6f70d2c131537981b610c496d521985d6486493c537781b6034c712536d8d261a449b6537588821a4430e862926ca4dd49bb80cf00ce484a9bbced90d321a5c9bb53658d22024c13f801d26c94dde0478e31055a0a1443953759db23b1c1b886990d2a1a5c07780e51d020e8c9b9ce31055a4dc61429338a6df02549b353658d321a5c348809304f609fc067820326c94db604a841f08be4dae00f80cea6d3110432486410d220b6c1c486210696167a9b3c45f019d4d9607282b0a6c7024c34882d504fe00ac3498445083d4d862c5927ea6bf110432486410d22024c96582d51d114d76348861d0c523b5a9adcf270926397a9acc4251c654d5e3148eb69e07397c78180fb06b6067a9aace7f0da606a45bb5353a5fe3aea937ce851e0649bc1ad8281033e002413753519cba142472c534fa62e3af41608f02a69b02ec37987f10dba01c29a5c05b02b604ea9a2c05b26894d267188e350a124d1e2de8410a62f0afc98b534581761bcc3f886dd00b64d0e01b83ed00e14d060d48aba88170afc1ad800b001a067c2058272a5b70fcc02d92daa67f146c0cc533d8a0e324a979c15b25e51b4e3698f1b08623c8299dc6f301754ce61c68b4f86b62d3a99bd31b05723af298ac0bb171a1bcc3f88751262a3af41418e8ea4e702ec1c6927305d54cd617c827aa6674ccc16282c71d454cce75a82c31e054cc63498ebd1d8e1aa42848daaa65f164c966527fa4fe08fa996c6490c821a442d18c9ea65716f475e47db8fea1f6c31a53138d264c4c1b98377192d304e3498c13199e0dec631532380b64c8a994c35b06f94c9e3708754a64b016c03a5323806a01b2990c15b01b20adc372531f8b16188298ececd25f63a6298dc2bf056a3b4a98cc05b006e0fe40375317858e3b3298ac38d05d54b0e1f983dea5170fcc1ee46e580b61b943da8739047a0024001928a8dcb016c372870f2585) (ReplayFast.packedGroup 6 0x140ce842f07524d642058c6f8d2610bc29f80050da610848ef854d08aa3c1c9aa8f1507ee2b92205c693085e14fc002818b08721b4c9b584210a9a11541648f0b260e31ba1d4c42f075249ac79384391cf50ea62179358833b067421f81c70112016c9ac933301761bdc3f1879307521cb437987f10e4a1b74349853f0a8a477c2a68e7f1e2a059c0f2932303523a543618e2e87531a4c2a1848b0a7e016c78d854d1c6e0ea20cec0050d26102c9ac819d1d623ad435480f1192e26144c380cf06b64c120cec1c70112016c20593592666067405d42fd9d9603c4757419da666001434986490c821a442d18e7b033a164c4bd8da7192236ac1ad86a90be63b2c17e8da8833b1bd43f9873f0e32071c0028089263a03c41ad81ff033a067c137926f01ee0a0472281b123ca38d2205c441266638a400286930c9219042d1840b1d623ad4909c6a90b1a36aa205c1c70112016c05d86f70fc61cd406680c7000a1a4c348840b0b2632446d5835b06f61aa476592d30485102e0e3808900b602ec37a87f30f3a1cfc38c80051e4e4c7421e860708161032786c7911dfb1fcc3ce4eaf81260b240674e7b8d26192432086911e2e3c6c2d186a91b56325c6d789850be20d6c6d98ec505fb0b2417e4e7180b602ec37987f10dba01c4001927e85fb1a44049827b05fa033a714c0cd018e001434986490c821a4478b8f1b0b461aa464b8daf1b560d6c2f88ec5266a36ca1f1ce9b260638821d4c3dd07c60ea41d7934116fa3c823c7ce2b26063af20c9c1c7000a022400583af033e0d6c9c740059e1a064c00280d101b2036c06981971bc639c4166808f087e4a121decef705b60e1434986990d2a477c1d34005800a3b9a0c7c0bb255e04ea002cf0d0d264b642a1848b0a7e064c044805b031e1e3c73d8ef7077a10e47698e29032e0aec1f881bd02ce02ec37986f70fe21f8c36e879300de00141ee4e7b8d263c3429f85430326022432086910c960b643108e1b0b1649949b7854d1c8e12a49b48ed326364de477d478f831e4b640c98f0d0112016c3c78ef708721cb475787930fc61bdc05d81bd0152065e34981968f1f1a4c78692d90a7e064c3488e890f1e10c473d83f1263e38a416d936d0c3939ee96c818f1d121e3c2188f0d0d2614fc0c986990d2e484c16d82d51da63bec75e842523be38ac1568e7b08aa06a41428a7c9d131924320869105663a223c7cf0d0d264b6429f81930c921904348878f07e238a416d8e889c53153477e478f9e1a1a4c96c85430916022402d878f01761bcc37b87f10fc61b743c992d507b91e3e0c98f0d0d2606f490982db032f477c73d418f8d263c3496c853f0a86064c044805b0c82192c0c78e5d059649940cb8ef70da6386c1608e47017638a43c78efa9c8f062c0de8e471cf60d2c1c44e29875e122c02d86f70fc61e4c9454e1ba5fe1a4c29f85430c82192c75e878f8a9a0e241a584a8832f0b2c34892c6831f4b640c98f0d0112016c9ac8ef708724c5c39687930fc61bdc05d81bd031e49947408e7b059a4daa0c7d2d926b23bdc21c8089262e016c786872d0f261f8c37b80bb031e065c0de878f0fe21ba42038e291c362d5a396c4390d26150c245853f00b61cb41d483af26822df498f83e2a6831a4c348841f812a107a98bc2b305820b149998e9b012603c4942d269019d1cb621c86930a86122c29f805b07ba0f941f885930e593c763118691194e17d43654ca58d96329c2fa8ca48d971b2c6504eaf85760b1474e41939e1a1a4c0c980d91d5e3c340c980d901a639c404780db1bc62d5c1ad80d125b23b542128e289dab019c16580ce9ce31a4c8ef8e1c9c531a4c32486410d224d642d191df1d023a1473885bd270d378e34991df1ce92d5e34991df1ce64c0c70e4a7b9d9a4c0c71a41939e1a1a6434986971bc6099c1ad9317088614fc0c98e2914f6397476b8b771e3a4d8404b82851e3617f41568b5694f71a4c78684430a7e099c34c86971daa4d6476b8b77012e0a148ef82ad1cfe06a453d4ed58d2619243208f1b0b46477c22d9355158e4e045654e2983263c3498b8de306b610e47148b5105b24dba5a8c0950d261a44221841f076614fc1ad826706e21a6434a869726b210948ef854d08b6115415683a31daa3c2c63a8b5105ca3172785c3f107da3c2a76aced51c4a39d41f693409c53025434986911e1a110c20f83b30a7e3c3c94283ed23be11549a08e8483271a4c7869317088614fc2a1848b012a1a4420f83b30752378c15f81c70112016c05d86f30dee1fc43f186e90f264e2c783803703263aac72e8ed716ee0a1404e4193a62e025434986911e1a110c20f83b30a7e0ea42a1848b1bc60afc04481c700b602ec37987f10dee1f8c3c9938b1e0e00dc37a87f30d8a1ba40ff800f032638a29c5c05b07ba0fc41f6854d1e154c5e6f18f0d262e01d47888f0d1bc64c5c03a8693085e14fc1ad840927161b4c78ec2d91e394e2e217936126b21b4a9b0c3710d321a4c34a86911dae477c73f83a326af0e346344f1d8d22116c30e40758d2610bc29f854506b6071c02d84310da64c7c8ef854d26ea3a0478e82cf02ce3b641c68075170a079a98bd31727214cfe02d9360a62f378c15f8089038e016c05d86f70fc61e4c37a87f306b63c34349850725b2150c29f848b263e4c5c1ee531f87e2))) (q (q (ReplayFast.packedGroup 6 0x1a441ad8c93192e23dc0cf800b001203dc1378281050a0a0c10c826d1c3617e448083e50916150a136ce451c6a3a64028826c84331a4c002835b11ee325c04480c3087e10f448093490d52029472280511d3107569a98000832725f4044805b1cba067400092ff266e02ec37a87f30e7e1c6434882d90326075422086210b164b6c77c41d585b2019c00280890d261a441ad88f7033e0024137828508824dbc31080cf26ea162c07293791c5d064e16c92ff0d221104310858b25b63b12000c97d1cba022402d8193266602ec37986f50dee1fc43f987e30dba1d4438c873f0e6a08640ea8ef9000a4ccc4be80890d261a441ad8c93033e0024137828516ee00043688eb4800325f4044800506b6067c00080f30d2623cc64b805b24f24b34036833b0d8e054c0a48f0283ab086477c82191d5608644be808900b6064c99980bb0de61fc43a88e5d033a001434986950d2e1a4417581d51e361b1c6d785f10c5636ca363c6930d2217e42fa8e4719250bae10c8ec483ab024c05d86f30fe21d4434881d524fe0cec0fc931304fa0a04173421992fa022402d8193266602ec37b87e30e6a1bd43f9873f0e321bcc3f886dd1cba0864175835b1d464cbc77b42eb8c8219242d1800501121a4c3488c93192e23dc0cf8c91001203dc2fc826f1c8a32ac140828500a638d4136c0e50149086632081930c92168c999897d1cba0014044805b0d261a4410c8ea31d7a3bdc04985931b4e49fc6d581f90be609f41408b8c843300140c986410c92168c4be808900b64ccc05d86f70fc61e4c349826d1d6a3a6c10c872d24263ac210cc0cd087a08641d78eac84db00140c986410c92168c4be808900b64ccc05d86f70fc61cd437987f10ea2397434886c7012609b43118b8d05d60a04989827d067607e411e426d8c8219242d180050d261a445aa859304da1c2a5aac0050112016c05d86f50fe61e7437987f10dba32ac2108e371e411b1e3498ecd16aa164c648837b1b55064e4be819d032635e498d8ef90112016c05d86f50fe61cfc38c84411cba0014349835b192e23dc0cf800904de0a0414282830d8e016c05d86f70fc61cd437987f10ea21a4493c933f06ee4ac26bcc97d032611040ce93651d8925f60e381bd032e25f20c9c193033a4c6c72e80050112016c34980bb0dea1fcc38c873f1af23a8c1ad88f7033e00241378281050a0a0c363ce210d8e3a1a6bcc6f70fc61cd402d8ea683273974002808900b611049af8e891d7a071c05d8d790dea0fb43f98ec10e321e742108193081a4e3a72ec19d1da1391e1ba82ea84db09b46d34e318d52164c6d54d798112016c05d86f70fc61cd437a87f30e321bcc3f887510dba00143488e9b1d7a39c4038858b0002000c30b819f047a188c1b982ea8e171a4c3488db31b5a17e46d446079da6386c76e419d833a1c2c3034b7998de3c5a385c42f05964dac20586d28c0f06741658607038e391c94a926512f9181e0ce82cb25fe019c16f80050d261a443038b79252a0e141c4838b06760d2c385935d1dee35e4078936b019e023c4bf85bd109a3a040d48e309af339cc72680f102b603ec06792e7011e06a4711470b8112016c7628d79058202ec37b87e30e163c525bcc607033a0b2c97f806705be001474a935d1cba3bdc078936b16f2033a787c6931d9a3af435480f1130e033a74ac43f1d8a35e477c8f171c371a4c1ad86a9192d35e62208f1a8c0f0674165800501121a4c303837107120cec1a58f0f08163bdc74a80fb1af23bcc2a18e1b09160b0409f4f0f8c0e0674165838906960cec00284411dee3a546bc843f1de535e6320864b0a4612b46bc4e958c0e0674165838906964bfc002808900b639349b582c11cb202ec7838efd0de935e604486930d2203ec2498d791afe17fc09f4607833a0b2c97f80050112016c303840b269e02ec37a87f30f3a3c3c044805b033a4bfc165860708164d3c05d8067000a1a4c945835b11ee3a52303c19d25fe022402d860708824d3c05d92af087e3bfa957c6f50fe61e74220819d25fe10fc4804607833a0b2c97f80050112016c220934f01761bd43f9879d0c0e3c3e75e8ef726d63c1c77d46078112016c05d86f50fe61e7438c80050d264a2c1ad8c97268a067c3548f0f001610842068606a5171bd43f9879d033a0b2c97f800501124dac71b8ec696f32de477d4e5da5fe001434986911e363974762835b192649be2de8f10920300140448f271d9624047838f1e9e2b395c9798e7e9e0f0ebc9a34e37875e10324bec1c703923bfa0cec19d12fa10bc9ac82cd26d61b4a4bec19d059a49a400286930d2238dc4be80f126d6102c0678ead1dee024c4bf85bd1d3525f67738e37033a0b3493480050d26192432093591dee168c2c9897d1d2b03c40674e379c6e3b9a73cd2951cf138de0ce92951c6e06f473c4e3788823bdc750819d059a0e2419d808900b60b142c981d583aa02ea1d4c2bd24f10676002819d01e20ea42178e3687530674078800507523bfc21f8e3687530674078800503920ea471bc40b05de3be25bcc6930d22024c995897e85df3bdc75186930c92190434885930b4625ec4be8da7192236ac06785f3059236a475e82ef04d22de2205c691059e4b1a1d4c19d1d46022402d843d08823bec77c93331dee0ebc2c980bb0dee1f8c3c992c2833b) (ReplayFast.packedGroup 6 0x142474193711c650bae3498c6316a60e341428e1c83ab1a4c73a8e251db606a42848abe833b1a4c75b8e231ce63b2c0d4838d0a122b420cbc0010d26380c7028dfb1bf20d6c17540b98d321934320869506a202e20c9c05f261d02a6733819304ce02a43c792fb1d1e00ec751805f000a4a6c77b8efb01124ccc3488093059209fc0fc8ef9075e164c0ce8e5301f6071400786c50fe61bd43c880bb253e03540cb8efe833b000470581930d22024c164827f003a1b2c0ea40a983261a4404982c904fe0074365864d0c8217f41ac80050c92168c0ce8ead1cb23c845be80a91e3d06760c9869101260b2413d80050c8217f432683590da206741de46d18c8219242d186930da23ad47558eb10a12163462146d18c96190425686930a0e310c61e858f26b63c6a2fec1930d22024c164827f003a17f4365c0f10c7310fc06745fd800a064c3488093059209fc0ea86410c92168c00086931bfe38647098df91c62385a1dec2f50d8d0756013801d0c9a19043258351029205440bb84a2833b14249a8833d1d61064e7708641000a19242d181931dde19340ce835906b607547568e591e422df419e8c0483ab064c0028eef0c9a19040ce835903a908665528377157107561ad86930d22141c6498bff0b7a3ad419e8e571cbe07542c9932c83270014777864d0c8206741ac8ebd1d8e3a6c726833d0d2619243208ec50b46064c2838c42833b3aec0028eef04320672177c2f1019d067632086490b4617f40748691033a3bec7518ef91dee0bbc2c985bd0779067632086490b4603a4032835b033a3ab47888f210b261b2c481860785e6033a0cec35b0c8219242d186930d22067429f8543093a181c2de8c9f0b1e2e22303c6410c92168c75a8f1b1e4a0fbc2c8845518e506761ad8691033a16f465386a92711067632086490b463c6c79385090339086675d8005087e08621ded343193d086610c8efb1e3e3c841ad86a926fd086610c8eff1e4e0d6c2de93888433190432485a30a123a540ce83bd04310676349835b1c36067464845fd8002192432086911bfe382c70a8e1906b616f42d193871c25102e97c861887c71f4438243bd8b7a3bda17ec38d03c507560ea8e5e84df153c254426da6364cdc75b41d58b7a39320c9cecd0b263a6a054c6a9067a3152000c0011ddd01d694c86dc800b1104205400180020344002807526ee023c05482db08824a1203ac0050002036473c40058002036c06c800500ea064c0ea8de30c0e3b6a0eac193000a01d434986490c821a440ea82cb26d609b477b8efb1df216f42cc858d1b4d09b60c9835b000a01d40ea86930c72192432086950d2e094c2c185990d12323c64885a7192907560c980050002034c03a81d51c563bdc2128efb0b7a08667518ef70d26192432086910b463be42c98da683ab1a4c002819306b601d464b86911926192432085a3192217e492e8eb4833b164475a4193800a000406d807501b21a4c0c993771bc63b4c76e8eb7011e3b6c96586a91d3a06742c78daa833b000406d819300ea4ddc0478eb725961924320859a8327001400080d300ea0364324864114f62d5c3c7819300ce4bfc1658ecb26d63c3c74a85990b1a4cc20c9c00101a60f8c06c8b5700ea29ec00281931cf61a4c32486410b26168c4bd8dab0d520bf20c9c00500ea192432085a31c52164c1f986930d22369c6d58d070be6114438540758882102c00080db000a3b4c34c869500ea02e61cf86c680eb1104205800101b6064c769835b000a1a4c0689377011e23cc06782d90c9a19041a84001833a01d40548075000210bc0ce86910bde0b6c1c283890c4218741c5833b0c4607549b7824f01720ef410c826d1caa3ac2136c05b2431086676c84331db5075616d85ef03aa4dbc7638433077a3b2a03ac001033a001434c86930d2a1a4410c807524d609b4137835b1926325c2fe8f2723be0e8c74282eb871a318a137c00100ea49ac77b826f1dfd01d610c800100ea019c16c936f05d63be42188efa85d71a44217861d000a1a4c1ad88f726cd01d603a8ef900ea0bac10c819d000a1a64349869506b61b448ef83a318c60e3473f46d18da201d478b46d1800a067410c82eb00ea0d6c36882670d321a4c34b8b77084a0a141568b528da300042198f1080eb0bac10c8001085e00143498431086e01d477f8efb0a7e065c21284210a9a11547158f0b03522b9203ac001086e10c40ce800506b61b445a880748da3099c34c86930d2e3c7c21282ad1c660a145a942eb800210bc0ce82eb05b24d749b784311db10bae0ce8ed304320bac76b46c7a626304a175c001033a10c421b8ed916a23b6a10cc001043249ac77b843916f109be21c8c6e84db2e4c76e4219800206740ea8ebd1d8a10dc9c98ec91d950756217936483274d9475b4001833a000405480010d220b6c1c484410c42093c0c9419f888218720c9d261000339740ce80050112016c4be800125fe4cdc05d86f50fe61c6439f819303aa086477c933712fa0224349869106b6324c47b819f001203dc1378281050a0a0c5bb926f04d908660ea819312fa022402d8e5d033a000497f933701761bd43f9879d0de61fc4374800504323bdc7838efb084a4e14715421983aa064c4be808900b639740ce800125fe4cdc05d86f70fc61e4c37a87f30f3a1cfc38c80050d26)) (q (ReplayFast.packedGroup 6 0x1c3459947d985b6033a3d3c7a70fb11b1e370806c85d701b436e86e305d61cac363819a806b07f401a827126fa01b2378c03b03fa0264378827096a71e1c1c84b51876e0ed432a47f98ebe1d6a3fac6b323e51cbe397874086af06b41ab47e3856e035c01d82890fc51fce36f86eb01351dde13986870eed1fc60a5867d06a10d5e07b840a869f0d3c32383568fd7072494747e3810e4b023f0c05f24fd102e15f840a8fbf022c97847d788664a7a3eac08725ed04e60df81388fa706fc9a547d1837e4c8237dc0870df51a2e15e868a8f83195c8fa407180b601c2036c05b00d901ce02d807280df016c03741998112066211ec05f04790276043809c84e3022c138419b8112066a1f0c06107c10f7e03083de8133021c04c440f811a103a1eec06107b90f9603083e48487017c121424180be090209dc05d027504f602e813c881b0234206409b810e026a139c08b04e5104604684108e2b1fac38a47698fd61da2389c7eb0e251d2e3fa874a8d931f8c36447b98fc61f02397c7e30e5d1c0e3f187028f371fc499d46c18fe21b023c4c7f10f351e1e3c487868eeb1e243ba47638f121d8a391c7890e451e9e3dc87a68f971f5c3e547bd8fae1ef2366c7f90d991f163fc87c48efb1df43ea47c38efa1f0a3dbc77d0f6d1eb63be87ac8f6b1ed43e947b38fa21eca3d5c7d10f551cae3e8872a8d8b1fcc362478d8fe61e3231ac7e10c691f663ef86348d9b1f6431a400f8d9a003a364c6c9001d1b16362800e8d831b040074b3786b6071c15f837c8753017c1d44b3381f601749534751837a1d4253dc09324451a3e32b868e947b195c900497d80a2487a14cc093053125ee32b9202925b03bc8f845838cb2160a19ac65b06690cde32d83368ba71a442e9425180ce094213fc09304fd09de049827684f3024c13c427b812609ea480c09323b509f6049827c8a1f1a4c28745d78d22175a288c6930a21144e34985128a1b1a4c286414f80ca053a0a8c06502a1020e0318082814b023c052414d80ca05320a5c0650295160632c85808b1319642c445858cb216122c3c6590b0d175634885d48bb31a442ec45d18d221742199c65b06650ce632d83388663196c19846898cae1a22346c6570d19068604881a08a2b1a4c28a4005880e0012479c06723951e860008e148f3b000470247938002382a3c7c2db1cc11de62f486a68ea701940b6928c8ea3022407b81a703311d3e2ba802c8e7f03f40a4c06502911ce614887358ec21cb63eb874e8e3b10ac8f4471981c2023c1ad80a503e207bc2f686bd06d61a9c32d863b1c82175c51e8ba68e2f17b4154470b850a3ff2382c7050352069c7db47059fba06b481a46f585721bd237cd0e9034e413237ac0dd071a0b9a205c08b038e0d6c20581988de71d4c39f46d38b2246c2368c55324091b3e8f0836b03dd1b1e28b81e48bfb153c0f8440b877a09ca204c53f0a8211cc28943bda5ca1c721d2c2c300be071c99492790e6a1f8c3bc439d874a1a7c1ce43a3a27202ee19e9084800b02a41668385000a0bd49434005832e02a41668641070a19241d180051dde02ec9c685a31dee0c04349869108120ef43488195166e4e0459943bd8d22329205dceef059a0e1416686930c921904348830104b202ec2cd8ef7077a1424204cdaf0e1617d46d343bd9d623b2c7198e97057a0a1c2c7868a874703a45c392ad01510016054864124d24a541668649000a4e342d18ef71dde16f474d8e731c463b140d4859310ae1b2a002c0051ddd06763be87a0800b02a41668641070a1a4c3248005060202ec2cd8ef70e1617cc37a40058a1200140ce42eb8fe21c5a136c00f0d9e1ce209cc0f502aa04e20cec6d11d9502a694880a881771a4420540a99cce3b8405d80a925fe1a643498697033a09b40cb825505523bac8ef835b0d263b44779850916a60a0c746426da6a602a20cec0a904ae065e0008e0881773b8434a86990df20e8c05492ff000202ec70a8e81077a4bfc34c86971ca2095415440bb81521be434a86990746065c0ce82eb01d64bfc13686970da602ec12a82a9170d02ee1ad81c725fe4ad4324864104aa16642fe80bb0d321a5c1568edd1d0a2e2c99c42eb838e1a5434c83a325fe09b495a86971d6e3b34739843501ba0e3412a862b0c4a24b498a40bb817616f478e419d81521be434a86990746065c0e392ff04da4ad434b869105b2110430e86210c460674175835b049e095436382a90bfa102472880bb81761bcc73a80d71c391bce06e80d51c491026218840926c117f60308ee6817702ec37987f10dd217f473a8e8b1c4a06a401d8287013117f65c58b8c85d73adc73993951d8a03740309272833b0b6422080eb0d2a1a641d192ff00ce067404780ce832f4bfc00086911c0638146fd819705d60d6c2fe838d05b2111c30e8e1308ae10a462e83eb1c1d1be605480010e0a02a400086f9000a02a412b92ff00021a4c3488e191c0616f41ad933c8e0b095c70546f984ae385211ace1f04e502a60548e668173012c11a40a99dc23bac054850701711bde6ef85a71bd11bd62f88daa8da316f4793423f80be08fa2fec0010d2238647018dfb0b7a0d6c9ab42eb8d321a5c15680011c060bac70243bd9d8e3b6434c869726e50bae0008dfb26e237d20eac6f90175067634c8697055a06741ad81d505d6) (q (ReplayFast.packedGroup 6 0x4684874833b03862d521abc357057a07fc045842e86fb054c1be8001074643a21ecc43f0a810f5e30f8da70c390ea62bb874e8747059c0ad90930a9a10fc204437d81fa4c248748167233d0d5e0ad908484e741340b090e881db42f438580352272086c139835701da054c0f74357857a07fc1cb83a923110a7e14f8e18817707fc05d835684e74a540ff918906ae054c0009189017603b40f740bb83fe0af41ad82730e861dec0e3838b06fa0cec05d8149002a1c6210dc21b1f1244e401a870b217a096415e83a31c620f6404783d68acb3f7486d90f9050e31ba1ecc0e907b110be87c90ff0b220724707440ba09a43a40b1919e87b3054c0238083057a43a40de8caa87af3ff4874911703521bc21d1c25901d20af41eb82cd07b21c141d143d9857a07fc02f90e9037a10ba1ebc6f90815086e89c80350e160f5c10d8f8885570b34182421ba27200d40a9870b0172096415e8e1b05563f2c85290cd00760a1c10d43d79f1242f40a980ed03de0e5c71783d887530d6c3bb8b3687473ff43789116855709640768e1b07460aac1d443a3857a07fc1ad83a304e60e2c3a092091bee38d21d4d007223e0a1c369868a874738a41d183a485570e5c0f7423581160afc1ad8234806b456485e80350aca034c7fe80350aca036438583d7075243a41cb91e505460aaa1d4c3d7006a159406c9139015a43a40ff91e5050209c43a08df707520cec3a98b33874646221ebc0350aca44e438583d701b243a482682cd015a0e5c5c586dd006601cc8cb83ed1a0d0f5e01a8565014e02b489c904d01ee00cc8c481ff00be0d6c13987410dc237dc3648073034a0f5c8cb45658aca42f210dc57d043518d619e8e448acb00d489c870b0c6a159239ec2a31ca11b961cc8eeb1dd21a9a31ac635252a19ba360c0d51ff919be7fe80d521d118d67c480ad03fe30f43a08b5704e1159689c8035231207fc056835b04e61d046fb80ad182511b607e816f02510f668c481ff06ad0bae321868881c70c4c1984035a2b244e43858b33006a42f407181bd059a0f641758fdd006201b436e92a127060ea2175c2eb07b3038c94a808f039206f472590ff00ca3872071c0e307b22e4c36f86eb1ffa43a40188e5287b3038c175c2cd057a0e5c5c586dd1725038e94a82bd07b21b740ff873d04e20a0487480e305d64132071c0e324d90f6603680371a0d0d762a981f6806b00d485e435786ae3ff201acb3322720af40ff870b0dca04cc1ec81c7006a401c018806d0dba1b7c39e86eb04e6063404d4035838e389415e81ff0116017c01a91e520ae03dc019806d0dba1b7c950873d0d824a241d481a504e61594337835d031a048423686350db20d0a1ecc70b22722ccc37282bd03fe38dc1ec827306b6401c018806d0dba1b7c95086eb07520cec71990570ea643c4729c1a901350f6615e808b00be1d0434386e11bee4c040369325034a00c41ec900c9c6f1c2c89c8b331c6e4622723c5df0bad39063b2838e85d703dc01981a705d538de15e81ff0116017c1ad82730e821a1c36186e11bee4c049919325034a0f648914e33835a026a714c1ff074a0cec7fe875306af0d5c82646e5857a07fc372908f06b609cc3a086e1264601b483a80311c651b9615e8e290dca0cf48c44e338d863ef201ac281053e00d488f4b33a2721c2c71990bd166603a47c44b339f12391c59982bd1c6e3902726c5690b0138de0d490e896670e5c9048397057a39343788b331c6d39360d681ef02f24132723ce471ffa018c0478e4d037a072470e90fe9c9b0b3415e81ff00be10ba725c1bd038a41c2723ce471ffa0e5c0b981f700c60b340478045019e113c0414e47a10a2cce1cb82cd07020cec599442f80c6022c0478e51019e0a042178e4a9c6738cc85e4e4580be04e43879283075139063788259222d38de12c90749c6b0e8c1d44e33a27238c68c482bd03fe0d6c1398c3d0e81102e8c481ff081603dc8264e2f85ea3942715c065019d38a60e381c5211d38960e381bd21e1329e0188ca69c47034c018806c9c43154c0fa4b3787162cdc19d87530745387e1ad81c70331387616686ca8e5f1794353421b83fa09c4397821a9c37011412c8e5105463866094813102020cc270bc61f0c3a38562b785d69c270eac1ee460b8c16033a385c70b22e5383e21b87e09c171df439d4e0981fa05423c7c0650f1d38160f2809b1c071bac393470b8e1645625a8cb5107a937fe2238b869bf70adc2c786250c0937e616d92069beb15a42eb4de38e061bb26d3c56f0b3d35e62ed85d696ab0ea45aa9196970b2e140f24d078852464a655ccab00c6022c02f908501fa052419d83a925064b1421780cf05b6468c21c919699570574201919e8de30a1c3784ca78fe601b2652c30b06bd327e2c8900c992b0c843ae8781071d324e09d920f001d32460608384991f486c11f4c6f8b221a2a631c79b2525310e2428120987b37dc609cb7d03492e9e24e814e87c704841f1800e972701b40188ffc971707fc950823d06760e025aad28316a91c2e385806904c52e261038236855703840008ee905551c2e89c8b890e152e1e16d861e8e171c2c5c34b89a2723e245ab8b878d162df62c891968e3b009c0a542ab8e3a07d2153c2ab0d4a0a9a5bcc2b51cda09c25bbc5df0d4d2d5e1408e5096ab10dc9624b338752) (ReplayFast.packedGroup 6 0x3b3401081490e0a23840ba81711e0e2372470c0210e0a05442578ee71d9a04cc465830d1dde3bea382c02102a23b9c76680c50e0a23844268f0f0712252a77dc6651df5252e01081511dce232c0a48eef011e3c4476b81eb12963c5682c81ad20113b5e76b902f035a3f5a788c08f0122431c8108fc5129606cc0f5909c9e1f3b3442688cb0cca0c3409980c5011e0e0448e83731dba0d0c76b83610ede1d9a785d22d0ff93b6676c909c9d8f3b1c1a14f07832a3c0e047809121363f0c0d9901e9df70d0c3428ec78db21fba70dc259074d234632d8e1a8e0b03141c48021022205447738ecd02661c1476388cb11a20da44548eef1dd53b1e76387051d9a04cc28d81111df620f41b488311dd63bfe1bd886a9df7025404883732172141c8c447059df61a743824efb8ea60e8401081511dce23844684ec78a3620d2470c51b11bb146442348d18ea6232c46e884c8e0b1d4c01081511dce1c1446888cb12ee213435e88dd9d8e2472468c7531d9a031c06280950126234446e884f0d7a1ae441e8e1710d621841b985d5231e17cc42d48dd818e031404a809301223b1c0ca88dd0d761af44ca8e17133a17541bd8ef91321237606380c5012a024c04889230d7224d470b893106f6175486585f31255234606380c5012a024c048883511a2065435e86b91182385c47288e10baa0dd446e8ef98be6432a382c0210ea6054476687050a3e20d2382c5451dce023c048870512963bbc4268ef3a18e43cc0d490089dcf02540488ee188e6144a382c5451de61c141bd886b032a3be47738ee09df3031c06280950126024435d896b1c2e131c2ea90d721a642cc2de89b49de73b1c77947058e0a0654779c847098e3b82382c545012a02a40638091218e42742a484090e093bbe1bd89869dd7199418683230ff20d0a4a5c94b098e25da773c919098e248a770c093012242fc8ad835b23153b76332830d06e648e2766cecd10713b4633a922e9d9b00840a481511d9a138c7684ecd9d9a3b7406380c5012a024c048869d0d2a1aec35e890b1222102470b88fb0a22175447b89070a4e17cc8d44edd818a0e2476e4e6d86d639b276ec02102a205247668edb121a004c76e83a106d204bc04780911d82062404088eb099623ba76ec02102a205247668edb121a023c04881eb0ea623ec76084c711dd3b6e33a84e924893b6681081b31f893b5e0d381a91f653b4e0d68fde9d8b23a476288be9da3147c47d4ecd91d222fc06283811d8e23a445f80c50702023c048875312220ddc764d0b91ff206b48234ec7811e3b247638ecb9ff206a48724ec9812242e4763c3731d8b0ddc4884ec1a09e42fc0d68ffe8417082c10686549d7b022c15a92c49d7703ec0c74eb7811a10cc3cd4eb5824a0ce2758c6670d593ab616482951d57080c13b4ea78092020a751c5b50b62348a68dc5ab0b5e169c68d4db18a3236c23fbc7f70fc93a6e03284aa8aff15842bf4b7996f2473a1a3c6751d350cfe19f862f068d1df6284840c8e8f1df43a34e9da5661bbc04d4e9b89c23a1a04cd2f501313a662f48580988701046214e9781260b4c0674e958bbe174a747c48509b51c061fb84850e0201ba746c2cd07011c0638081209d17042c92f4e898d8a1b7a0c7c05d031d066607a81ad038a0664986813a9d0f1ad49174e8581ce05fc0414e838ae219ec32a4e818186030430e46f3856a0b9c37992ec9cff10e42c683de9cf704140a84e79a44e1e0a73ac2690be645a2739c37b24ad39c6277868e9cdb0bd41d34e67844e0cc272fc6b70d4d04c6239850e825704c400a812a9cbb17cc356472f8cae1acc3974e5985aa0a6272bc5db0d4d395635986a69ca71d8c19049578836086a42ac95710a9392e1ba83629c4b197c2b4841b0a1a38942e84e45828a38de33e84ac9c6b19f41a94e338d760c043154e3186d208bc19c4e2f8d721a9a714c081031138962f785230d55388618483770685386e1b486a69c1f0c4c19a4e0386d20cca6fac41b0a25369e3b8922724ed341e33e814506a5170e2f985c2995715a42e84c6f8836143261ec56d0059304e35d8301074d2e4e169838497171f9c34247798cb21de25bec56d0ad600b24abc52112ad2de696b839096af0b941474b5586160d9259bc20304f11d3e046808b0e9d1dee17a839e8eef1fa4342474f8ac217121b3c30d06f60d9a3a1c2d307111cf604684350f351c6604780e1019d1c2e0778e208e0b034486446f98dd61e42378c3af07e60f7c372c07500e11b4e07786388d831c1c374466f836602622b2c03701b60fe403845398ade1742217c03707da0f7c03a806e885714e4205c4730a190e8e08281a086fb15bc30e43578132380c0f2429f82160682139c97b0d1e07d210dc4730a661432086c0ff034103b62ee8df481a306840d1810d0a1902ee14181fd16f100d68ac80350e1644e407680d10436036406990e9217a054c05d8ffd23ca0134151829e817700040a99295231209cc05d91fc84e741340b2919e843742f410d80ed006a09cc7c480ed22721c2c12c8e3106ae1b042b24357806a054c07680d1008e020c38591390e7a10ac1668b7d0d160a0422b86e5060909ce7c482730806102a139c0d102a6020c022866e843742f489c870b252a38c2076d0bd01da086c89c82bd00be022c01a815304e60df41ab80fd0292))))) (q (q (q (ReplayFast.packedGroup 6 0x25528b9c5670b054566327914d8c8612a2844c0cb238e150433c9088a2931d7419345a1875e10c4065858b0a8214fc24584ff1e1a0f922cec5a10c8616727edcfdb07e6412a7edcfdb224605ec8a4512387f6448a8a4c3e7118a13f27edc3e7118a01947ed815309a613f4843815b21d53f6e462806500c63f6c0c3882109a2448e1f991989fb73f6c1f3911f918a13ca88bc3f921430fcc8c84fdb87e61f4e24580652106439c06c810d217603ec3e9920f0dc601b401880371ff610a48c84de38366378a7e4cfc9214206b47ed4fc98366069c7e451118cf2423a87fc65f0d553d3e20d85d092c7134426289629e1b3c342064f3586ea4942796c3af08193aee0e28eba9e5704bc0c04f299e563cdc79481a91e693cae7958f2d035a3d3a795c1b3034e3caa87cc0bf02a607dc4d64de38136378c09050f58daa49da3d3c5630f4d43c62f18580a1d30dac17d83a6935b019403189aca12f19dc4b54c9586123252217c3ab085d425699382e8a113032c0328541212a14fa4b8c78d07850df62cf837d0b412316462909700ca12ac03391a52336422489e84910d1a19cc2c88970a12f032c03285410a7e19d484ac473095125064a0806500c63ece7c5815d1e8926b649389ad1e7201940318e9d82aa3d124d6c065124e25060318f5c924f249c0ad81612025249e816815720d9244e74e819a91b302fc0f848c591b223140a984f50cea032c05f86890d66119a46cc927118a032c27285411282019c03190db21e22364489862904c52366065854100ca2362493c8c5019613942a08065124e436c87888d991b23ecc4b8494180ce44f2493c0cb0192019c2c5861f122645242c6914c922716442c791c8918b425486d88c521e2436c06584e90a8213c4064919b212e0e1c8c6892712260f6c874491392820ddc4894927924e0ddc4d650f18196032403386730d12167c2d086b306f9425e06584e90a82466c4b5867321d2425c1ed898f12ab14744aa509789e2425a874c96d0a3a251286dc0c900ce01941a7867712d60e12866c377247643161c790bd8f0e200a858c5ed046d20b63ae8322900b20b440250a580ca018c8418f8702b6439a3eac03707da1f5284bc9370a3a24f284ac81d0a3a2052462c8cd0a3a2312847c067210b159c2cf47a78cda1e9c9245075838a071c91c507187560fa41ee505783f60b1411f40df808a037c0414f1f812a024c2f785bd1e3e241c481856f0bb14136309856f0b3140d606180c10c4140a607080a4a0430eec32a416d82da052a121c2bd048510ae209842a93e7137c74d91d8913b1f143ad480b901622744e7811d15f5227608c811f1471202e4f98a9902362f22402c805102a047c405482d913a20b408e8842913b046c08c889ca03b01940a58021019d281650285a71405406e33e8654a01f1af490b500d8cee48ba804c473095939662b480ed1cb21742803c41b08593ff62b385809feb19f425143d18be2158c2df43c987920f440164feb86ee0e4270ac095012638527f1cf65226a0fb489b4fdfa25244e42de913e9ca719cc4b547bf9ca61efa7eec829011e024c17a8227054d23be1138338905320a44774fd78102099278fc095012617d42fc890b1e3e241a7e8c5f921153f2e06380c5012a024c32186731f5d3f164cc851d12cd3f061448fea933b19cc3444977933a25dc2948986933b1494295899c9f7b0ebc94b4fb3826e42224b5c6b70d1123262708ed0905320a441a85211191256e0f5818290b707ac1d3482990523ecc42d80c512b614844a7838912d60dec22d896b0b76031c062809312be187473a495b90523ecc42d895b0a42253a4adcfbd109a256a7dec8291f66148442d484d812a024c076808f004a004c426485b812a023c01280130126213c7de885b01da21362ef884c9f7b116c43080c7018a024c2dd838910d618747ddc37b1ce93ede2f186a69f67147c28e88469f5f175c2ec85db0c3d3c9e2f786ac9e4b1824315487b845e160a414c87b0a4220a2790d02d203e06a47d84f1f8bb6175278ec4cf11c30474926484d885a11541ea4831906223841ad884c9e371ef43b04f0f84560a9a783c36b011e024c17d8f1a9dff0c2408c83229db719e42544ed9818e02540488ee70a821442477c8390a4223ba426c08f012221344704ecd850e0a0c7fa4ecb8fce1d7495448a19fc60a14888483181263c1c41881a9035a40a2418cf07011e024c7d781a71fa1203641888a1101a047c40c48a1823604644504831901220c408e88468fbb19c43ee494b90ce14844b3484d9dfe0cf4807906703663eea382c84d018a1c1476c8389004205240a88edb10ce023c048894b21721d4c765484d9db21c147668021029205440628381109a219c28d8ee71305213606380c5017a025404984e91da21a7435a86b31dce14fc0fa8e170baa3c74787884d109e21ac430885b0a4e17cc8e04f0f832a3c3a78ec0950126024485890c5218e432484e90cb0a9216f44c84f0f930e24744bb898112fe17cc0ee90f49dff023c0489095203606cc7df4ed99d9a3c3c76c851b1dfd3c6e2f382ac9e2f09a41b285c11e231f2c3b94eff9dfe20d2787c0211dce0542783c08f012602447e0909703664072777c37b12693b664c3837b11953b2601886f188621bc24a5c08f01223b22470c08f0122237676b8ed88e0b) (ReplayFast.packedGroup 6 0x274e0ee89d29aeb14a46ba526f83b2495a935c5b10b6634aa934c7710eef197c3bb526586d6397a930c37316f149760ee925786ee2de2924c459019d49163278598a47311d40165235a5fa1a12916c1451f99488e17c82b0a43f19ac1bb86aca43719e42515219a46a329290bc64f0c86128a909d2370d593ff61e68ffca40f03bc23352058daa48ca901c4450c39464e17a9192a3fb47f46b452018ce616628fec5f51ac147d65d58377172d348e2f985f91a4547c62f985f91b8547962f985f91ac5478608f811d13b1445e2649116a3b712ec2688ce6a29345243f351cb88ee19526c1c52b1b050e4e73c8392a39314ac8c64e558cae39527aacf55030d397e32b8e5e96ab2d5491a92a8a38f17c46b347f78fee1a122e3c5630bf2171a68bcd171a51262e4c591cea387170c2f990538f961ffc356505183ba2de2354d04720a61aa482851c18bea3ac28d8c3751c9146a61158588a3472bc42d88aeea34313142638d1ca32f08ac2c1519384560ac28c8c1db143520fe00e883e926f007449b42d184120b4413f512381fe04ba88fc4c5098e12c46805117898a12c45125111897628ca874c2f705613e961bd92751f474ba43564f8585aa1872766c4c5098e2efa739c66b1ce50d5e06a83569c4b177c7124235838e08d22aac0d50aa9228676688a08933198c24c4ea381ee3e12737c05f1f4915461f985509cb31a9472c4e6b8b4e3a8a337c0390cdd1f7e15f87de9cd300e47d14e658d7643a2731c377247504e602e81388df7034c37d47c18d6a1f022c9c089011a39ac734808b1cca4bfc73193631cde1924320859299571774655490185a2240285dc04f046d429647e90a18112022c5aa5089888e0b5406745938b26168c42a5061842a0a427edc8a70a32227a7e6c4e709553eae00a802907a93e3633d83551eff19442cf4f618ad217742c143e187560f827aac14f1c12062279dc44505aa173c30d424383fe090a797c051025d126625a846b09313c5678a90c69da727244e384cb13ad007e00f8ed3214519b633686630cd237aa75eca350a3627226e9c5b30b5a16dc6e94d1b9a2e349c2f88d2c9a2f17d42f98d20994f28bc2d58a2a970b16942d985b11a49258e68e8d1b1a2d236601888d892ab05dc20180de847b07ec161823c88db011c23649458ae600b246cc0d3013201b240dc5df0aea10642e846198402094230bc617019a18623a2c4b7097a130c6a947338e66253425d89448e67131c25a896c8db718f431b84ac8d8b1b6c355455580722e1214ac733047d063e285925e813b06fc06e818e813715543534059a5da1d1475e401f8366069c7e6401d803e018c00e80590136055c0ac8f8a8137016404d806500c63d141f8908680b3007400f8153022226b42ab88d8803b018c7d5809b12aa007c03180651f563d1407a809b08523cbc01c84211f1210c41d7801d0e12206c0e28ca71ea90076043806700c63d940648059003a3bf437586c51f4a103c0fd8f730b763d8413c8281052a027406b8f7e90373eac031801f00ca3d141f3809b103603d409d848b0922124c88f8f8a9037007c0318fab08523cbc01c80651e8a03d440d8f5d12c606fc7d1848b0dda4adc09d481b9f56026c00f811100ca018c2ab85531f16061474d8f8d091a206a4b1c06300ca3eac7a2809b003e04440c08f5d12c6206c7c584931e753eae1f9809a8fa70734249813a81371f4c88b87d3003e019484181570066006c2148ffb01a601b436f86eb013606b40d090ba8f4b0b941c944958cc61e9424a4947837e03644a34fa787f23c12363c6c70e513e8e0d98fa29f4b022c0ff86c49f47035404d4f9f8bca160a1acc67d06b13e1601c81ad0241378e381871a994f006c0d04b85836638124a0c03901aa378a00fc941003e018c4aa8f8692eb019c33c859e92830fe44a047d1867a1f424a3c15b170a01b24a0c01f214123262f18ffc8f6f14c43db8710902b1e8c24447d780ca193c32184ac803f205400f842108521f5c8258ffb119204348cb85232176144428489470a3a25d2464c0631f0e034c2ab90a521ce043465390ba8faf007c1f9806308423e241d7806300ca3d140338f65086e016400d85910fae1e4477e840d09fe142492f8f549043198c3424815a246018c7c383ef1f1515461fc83fb2385007e00f83f30aa116860ff87e08aa316842a89198834b0af40d2455187f6007e00f85a11f0a019403185510aa63e1c7a28f8b1eba061c4a089631192208426588149edb3db47d14f9d87de0fd47ce4f8580c63eac1f78fa48b43007c03185a11e7715347c647d380c63e1a2d0c01f0a9a0fcc8cd401f8b42007c46287d292ab0fac7c247d3932e0f9c4aa84f28b431f4c00f88c5132e018c4a684cb1e7616847b6c3eb1f3d168600f88c5132e253426580631e763eac3e9806308423e9c03380631eda16842c8898e9e770fcc3e949558b5e3f6a3e9c01f118a265c4aa83e700c625342658f3b09e647ec7c390a50fa53cee4628997211216bc4c7498b8fce1d749194955803e25540318f3b20c2032c1fd905f0a9a23144cb85af0b6a263c4c591110a8125561f98954994f06a46534fdb8b6a263c888898a92c70574248881a92ab018c79c401f8a8a3f6c0318f87118a258c1f380631fb63e2c0338f65118a007c00883eb0b223e1427983d52222)) (q (ReplayFast.packedGroup 6 0x2ea41348bf4a7bf19f48e553dd8b06194419853d78bae183413b535f96c6131c5af535d862a0c5c01651d78632475a5a7d0bf148e456c5a7918aa69f050c0c051d7863600b2513ca27144613546754a27899e131c51350c18cbe475a0c9d0c122ba44fc8c7819321151b1632f86c4a22f0b641284c1b98d60dec60d4d7d8a5235f2269d35f269e134c6a94fa38cfa11dc18d86549d9b4f5c88b935c9c8b321c9548bd299af05141a748d99f1623647ff4cbb8ca60d4265ac4fd1c8a13ca1b1c3751f460d8a5fec37506ee2ff2625cc4b1871131665a8cbb1992131466b4cb59d9a132c2638cb4a7af34cc6b984c51b9d445e26584c71a29294690f93d70d59291e8c59175071a43aa50ac373142929165228a510a56291a25cd11709714f6e62f837b181d4f661bb93d786ea30229eac37506be4ba435853d38ed21ff29e8c1010206195261fc65f187d4f3e18d8350a79b4aa41ba9218a32f15a42f09196a7970dd48e053c9870a0d3a9e3c6611b2528be11582ae899b130c51f44b3945e12cc26684b71a0136566b78a73096e36524eed3c70996133c4ee53c796be135c4ef4b6d8996135c5194b6196da132c25a8b6096db2db425f8b5ea78b19e42cd4a2f9a7a29042608cf4896728bc2598a4ea78705242544cb19962303409b8a16a783197c3318d96a77f169c2d88beea77b0b2412d4bbf97ee16cc5df53bb8ac216fa9dcc2631d4e09729dbc5a91bcd4ed609b90869b5b14646d653b3a7420cc29d8c377071d30fe334866b187d4ebe85e86aca75b0ddc5a9921ea75719cc9d4c6b509d648ba9d3c6b509de48ba9d2c45d0896033a9d1c4d514714dce29387f6a5fb16d45d549458cf219542b8c571128920062b993728903085424044979002125a3fbc65f0fed4aae35d92fc8eef4aac3bb87fc8f7f1efc2bf53a1843e08b4016539f8cf6093c9cec5710b3d4e6e16d82d70b394e66184866b0e29494e33e9252a72f1d2c3c0528188ea3a0a78dc5f30d564a042e04dbd9b7a14746ae4059856a01625c5c5e50859121e3328b8a8903121c24084831e354dd626784b5148d4bde1bb85f325ed4c1e0ea87b30a6135569838d54a3e347c49ba8dcca72b0c2408e8322a72714746af53918a3a35b29c7c4e50d1935ee29385291af54e3673192372041291629385291489460e2f982e52305414e82985610b81492673c83228893112492444bd986628e409b8d36897312e467384bd14454e169c28cfb096e289a8ebd1d70d09134e2698cf4a71708bc2c2538988ea19529c3d2890f214e1625984cd148d12e625c84d314654e0e34491f30cea13d29c0c4f112f54dfe1e48580a6fb17cc90f53798a2e14746a453778c8a144a9bac5f11b891aae2f9866b0d554dce124859ea6e30c241a1536f8cf6167a9b6c5e322e54dae2f18588a5674acc0074359828a0d629b4c2310b114d7e9af934ea6cf131c26584cf144d4d962688d4ca6c70f342c053618cd61ab29afc4c9099a344a9aecd5509a233da625cc4b098a30a29adc75f26b308e49abc3090cca0d02766d35719812f967668bbf17ca13145e84ecda6b23b342688bb2a6b32edc2658bc6a6af134465753559862132c611534f94be28bc2628a40a697110c2a051db817a031c233511fa69e447c8ed934aa6a74d3c88f933d14821d1469e534fa6aa4d4c9a753559a6a354c25f8ceaa6a712d42658cfaa6a327c428c89eca69f344c2598d86a69734f425c8cf4a693197c332866118a94d1e0a5834ea68b158c2f885c0a687167c2cc824d0c394cfe2db8bbaa67b135425d84d114494cee99d84c309ae33ea99dca27097e291a939d27308594ce6172838ea66f08c42c253358cbe4932862c67b049e159c2cd4ffda18a1ab26ebc5e91ff9353e2748a3c95ff353c28e851f15fd353e6a78521163134666eb85b10b6e34626ebcdd70b6a34a2999c2e5042a3252998c14909594cbe3f791ce9aeb149c6ba532d82320764902532b8a56149c6c35329a652368428d8b1ca653145c28f8b109b0314ac6c053278ada08842c153258cf2195278dcf1b0afd4c8e1bb91cf24ae1f942a391d324754c8628d8bc4a63f17e494f92811d6135066a085170a362be26a0cd410a3e2bda98ec3771929491692284a2a6374a7c940930ca62f148456a53158a422c9a586c52116194c4e3da8796961b146428e8b0ca61f01541ea530d8bf2199c3554b8b86121f6c5c553078a3214746d149fb823627ea982c6370c761662981c51d15594bfe28f8d52987b16242c183d318794bf6180839e9e373c6c19352fb8a3e2f1a97cc51f1aa94bde862921ea5e7131c57352f18a3a2c7a976c67b06a94b9e2748ed0a5cb159c96dc67b25254b6608e89c6a5ab147458e52d381ea0272966c2152497492c8e752cb8a3a2b4a3ddc51d19a1121e34287e70f761d742bf8487064d4b1e28e8a96a5871acc95852c18cfa051425352b58996473a303c3030c0d4ac633b8688a55f07ac2ad52ad842a4086184832087730ee481052a7842245ca950c4b5098e360294fc5630bf216fa94dd2810b7d4a562f78e32a527093c2cf528d85f24a32902c37724090eee1dd8578a51f19e42cc4b5396a6200a946c22b05514a2e00e893ca4970c249255285a4ee0c8c1848c02a4ff07740ec8a56a293452434252798b6216d45de5273887a107a8c8d19115a9) (q (ReplayFast.packedGroup 6 0x514616d861c8eaf1cac3ab4fb39f66059c0ad90868d8f00c4363544f81f604eaa26c0fb033509d630a82750ba5512e1058276a89300c44a35447841629ea834c1c120d151161d7843107bd510e018806ea88304240a84361861a0d82379c1fd05061bca88ed137067a461a882d1050b2244742be91aaa87f19dc3465313962e27440f08ad6a20b44142be914099b304140a54b1f808e04b23e1c58f20ae1cec3e185b894c3298466c8a2103b62b7a530d313163e0764530531383c207744ec4e6fa6261812462c5e31c650d162ee88c480bf017402f8344852b39bc14a543d86d60bd41cf869d055150ee07e814c905b047441654398a6a10f42865437828a061a84ac0db212a01c2a1ac2d90c3150be02a8236a7cf183c2cd538f8cea4e3a175c22f27ce0cc4352869f05d6160a9f3c6470ca21a2434e85828eef12ec3bb53d7a6ba00b40918332a70308bc2b3936386621a942c143b78bc608bc99391e30b060cd41db8053024600b294ec53103364a743d7534d8d22177c72f52bb99320dec624528b8b0210849eb522b8ade166a8cdc467082a10b287cc36901c5436e1b49017845e038a7e6c24f04b93e3618086bb26da18ac2c184410ad2188416c825c9f0b0b6ca0f4f0b91e6097274dc69311a13a2602a8ff6933719ac9f349978a3a330a4c9c66b1e1648ea4c7c09101de4aea007c3ad0086003a4bac05b269925b601980f7034e03640cd93c700dd25360e6848f27e924f621b90708c7303ac0318638923f10c41d783dc84f703dc0de819a841b09ec13b820d0ba123e6082818e8e0300cc38046c187560fa424283c2827339a43608138919b173c7c248c58ad2174a313c6270f0122ae89d833d2315210e1859334903b48dc93b47d7a17a4fb2313c76f0195126628f884284db047c91940cb86160d82064c18b24e900760648997019600744c740cb819625b4064899700ca25d43eb91590a4612bc13640cb8c4e263c065881d1199032e24c848b01961504462833d115523160338627131e16742f78499091603244cb80cb13361504860848f0922466a455c49900ce44dc249913c8e6715a42ee93628c4f03244cb801d803a24f42d58457132512663138733095e03244cb86630d0a1f94915894d093216444c7881d119a019c2ce85ef133643041bd88f8903b019c0328f8c8e6703244cb848b00ca1ccc843462780ce019483c44e59d1201c2064c4e500ce0194064907889cb4a2c86d88cd118a148c27240c98192436c46640c981922314291801d127a1396272896d0926123c09b881d09e24662272c4e51d350326462852301920194313881d21b623344cd88ab251613c47e6938112da247c1c3848d06ee4242455c0652105189e0338063202e22ac130822700ce018c13180c9017e01948418591131e19cca178e530d12189c1825017863e22ac0a9801b00222534096811d00ca405c2c8898f1ca643e2a19c30d06e60d02a18c5e70d760bec315542f80ce1672136c0670b3a17bc362899a847b07ec136823ca3270dac8c9542b82aa50aa8e5c5db239550b61b48c129a83178c9b44b0d961a3502803c5df200d19be06a866e844717ac111416d81fa05b29d3c677274d41d60de90748fd702243f5542b837e4fd2001c06d000608fa75dc0891d750e4e1c99276a853011c0414e6786da399aa13c581264e0f22a12c36d0d4d508e0a89421862e0ccaa0fc0ef1cc15076185933782324932924d24927d921ee2b3887aa11f0c6c18c867b211e159c9cf83c9266e475a88cd04f1f16055c84345a38ba624042d147e3a2ea44647ff87e32275506e047809508593db604880950a2535562a88f6c948b29146aa5419828e4562a0bc30304b950565f284c51d9a4e3462553dfa3ae4f7aa09c14106a950461aa8353281f092c1c252c1828a4b043298e34a81b183c947540b8bc60f4c9b4540984d23292a03c6510c860d4a9e3d29d0dbd4d562cb8654a657148c2ad49fd86ea27f2625d3551895088e2b682230b053686029812c9afb4cac6be8da0995b32b467253898cfa4e22336c66d278d484e1ba92132551501630685d2851b09a41464e9d8a6604c272dc9271eba3a7479c489d913a17023cece5b0f394fde141838ea39718242e95151850632928a7c6792395441e480859c9f83453c7e09106a217456c8ba82851ffd228645091511fda0a248844ff7812a4fda7f7c69f0c553f967f291531fee0a1c8894fe59fca0a0c1448fee9fcb3f94142910aa8070dd41b054018c8a167a80dc2c904f53fd6239901a996b32d47fa53ff85920b3c2e953fd859209da8b8d1711ff20a2488a53fb80aa1602101c20304f94fe60828148a7ef0ecc0165379a6f231c42658c7ca6f3131c9bc4f4b9e9640dc79e815b20314fd607a813a9e974fcc7a5816120e54fce0aa81571ebd0b4e169827e97532ea45a25341a68202a29f8c14b06a94d569aa84d118451b5636a8320a6974d2c28953ef85b61882710c66b1c4132b6656837318b54fb61ba8390a7d715a42f18cab0bae080c9eb47f18fe20d3a9f4c0fb01394f9e81087f91c414b4e046843525a5308e60e8c23098e30a2763c65f1d8e49029ecc67b23ae195260dd3d918354f96165859aa7c70dd45fc533d8f8a170262bc37304d2315a99dd33d26754de62688c6c9aab4de46aa53e186aa2fd608486549753) (ReplayFast.packedGroup 6 0x90e062888b048619ec1c4424384863c341bec0c7018a0df2121cf1f0a2a090c099888b1f0e031479f864f095a0e2496180950122260c4b984931f52141c7ad4f3f8b3e3c3644580c51e193c7e44580c5012a024428986450c9e167c786c24f0711090e44580c7012a024412185151dce150428986450c9e166422d884d228d1e5e1d7843107d63c341ef4515818e14fc78f851513451cee0d481e48a2b116c4db85b308aa24fa121c88b012a024c04882431ea63de47a18f7b0a121452121cf3f048602547c44515818a0e2406380c5012a024433d834b0b3a4dbc1eb864f0a2a490c4c142439f0e0ebc218888b0b1600847a3873b081a1e7c96e8df707ca0f7c24583eb02a20cec1a582431ed11cee1d784310b160084048879702a23d3439d879907be0fac7ac85091f411e5e1d784310b160314048848b0f2e0f927a3cf87075e10c4445858b018a02447a38f6f07ce0f7c3cbc79725063d341c44f6f804a004c1ea4f4d86760d2c1218f510a123dba7a3c3af08620094009840d0f3e4b741ef83e707a93cfe2c58f87012a009400980911e7e3d347a48509086e0ebc206879f25ba0f7c1f383eb07aa3d1a445c88b29393c7e063853f068e150a445d4a1111525de77e840c911719cc06380252682031404a808f01260244344896b0d3a1a7c35a86b31c2a385c20492010b3a1444382864f095a528c12982ad12ee3dd47cd8f810c4a222a4bbd4a512ee244449a8c5798ae223a4bbc0950122529c4bb8fa91eb63eb41ad8f1ea94f2ff448d54a581263dcaa51c0c5017a023c0498265055e0c12a50c67303fd52764dd949d293f19ec0ff549d91c652743bd8932a93b0ddc7c1477b811e024c414836b05ea0a5434e82ac852b0dac3bd41ff849e167c328835080770af40ff803b0529222e44589b104d2242a61ec5e918794d8e321864726c5526ea4d8ac10a3a2af2a4dc51f18fb148463e5499805211e4a4bc1a10a255256660851f159d4b5696a8b02a927147c28e8afa98f731ec28d8519157931ee55f852118f54ebe049809501d94bd61b68227055128061ba93af27d9189e1ba862727d9279614b8e508df74bd437d40e781ce3a9a4e0c9e51402047c4e054919e0e20a2a47c63b0c6e4a4aa46c5a714d54efe9df8be70b562fa2a45c50b0a75521e76a859a827b03d409e47a9a5321ea203ac075123d27ce4f980cea90b1bac73454798d420efc216546d84a2096aa33c1cb27e951960f58c12a5772c4428c8b02a3430b5c1c24c239a1a46846764359a8ce4aeca329485290e117c257946528f2522ca37948d0cb6195c5f284af28da18dc31f869b0d4218f406782f30c560b6416d8ecd06b212a42518c2326f204cc291830906f6264aa46c6590c761a840498013004a023c04a8ee70bae0f54939548b8cb2132c2da84d11a95521695d9479290a521c513548999de2bae2908aeaa90f4aec22d9464a90b19642659484a8f351e41f78ee4a8f3195c2418cf4a8cb51e424186590cae5192a3cc659090651e42da85b71ab5521626b85b5147151e632c946b99da16c467954659aba35bc2d98cf4a57712bca3386590cae196c95d946b2746115ca38947928c951c632c865728f527ce29b89f2a74719649d184cf290a1184a388a630b562992a42c4cf098e52042d38a56a7471964a3b84612906169c9d18d4aa907353426a8a3aa8f351e45f585a517ed520626384cf14b151fe581811d154151c6a3b85b10b4e51c2a3ec4c7099e2972a3dcd5d1ade16946b254798cb2195ca32811d14e651ce2d28a66a8e3133c535546ba8da18ec31b863d0b32167c254824f05b251c295dc63b0c6e51cc95d824d0b3d4aee32b92bb28d6120c6b2546b88ae120ca3b52bba8ce4aeca3c947b08ae51aaa3dc65709062c0aa3cc6590cae196c6ae8beb023e2c9a95dc111095e020431b863d0b4e16aca3d84c728f212a42518133028a148c95d855303114aee32c8c49061236fc95d8992a8f7115ca3b54798cb2196c5ef846117d151cea399466a8ef1964a3b85ab0b62355aa3bc65928eb356c2d38d62a8e712bca3686370c7a12a40a294718e0a1122a37c6370c7a10fc251546d8c6e18f403284a8a8d7195c32d946b0b4a35bc08f8bf6a8d7195c32d8d65023e2fc2a33c65728ce120c69e546985e6092c13154678906196469b85b10b6a34ec22b8ce6a8cb195c32d8a6d023a2fc24f7c611283d272e4f789cb023e28ca360c0410d810d961348364a8c74f440165461821a144aa2fc5eb046645caa2ec22b0bd6160a9efd3df0059516e0188974a2630b0415e82b52261075602d80db056a075287fc5b1164131a629390fe892f19a424b86ae846b0d6c21a85bd046a31a40ef8a10a8a34d041d980a8a3970dec186835ea28f111ca28509b8ade472a7e1d14721363f0aa2cc5e90b11471607f81030a1d452e04982d5283d451e0d98fc29f7f06cc0d38fbe99bf461c2c89132997701240b780fd04aa05243f8832d0259319e3228cba982f337c633837b182d42f60698070a13f0b5413f476da39a0dcc3b65025a17a3faa7ecc0ef0ab53f567ea91470b1a452a7eac5910b1e47127e3cfc7035a069c7ec4fc79f8e06cc84f4fb59faa3ed27dccfb9204e06a481b4fd5a06606a48124fc39faa069c7e1509b835a426aa2bc37b11b951564d1888d042a22daa29c369074d)))) (q (q (ReplayFast.packedGroup 6 0x9ae13587f089cb1a7c344426b8ef603141c2826b0cee4b0ca1f81ff137213c44d785ad128509ae488805b012a023c04280930e0a23941b99189230e41fc8ab8ff907e610c41d781c501f6034c01884e504d625d2407c30b24911fc63bd80bd03de1fc23bdc0c5212e0e243bd47f1901a004c0108127018a204c407887f102221ac41e943f029220d41c383770fe1204604780911f72059c816480f818a023c0488809104a50fc4bd880f070e20441bb88dc9027004c0108127011e0244411857f07e620e440984eb1032147440f483990fe0fcc41c891509d6246428e892290730764816482380260084093880910fe208c41c487f8042425c0a489269047024c445903f06b6411a3f8c08f1dae40bc80a815b10111e5e0ec902b1fa606b484c437d8ce6490c1be419188623ef20c6c18d03224a5a01dc5e90fe100d63cb803500764ac4961869d0d6a1fc68ed83cd28351ef647b826912fd0a2643f851710f9090e3de858f0b1a44aa01dc035048600ec3f893af018e03144d989ab111a0a2448682690c42243449980c5012626ec1c285f906ea45a2144c035048600ec44693af1366024c48682691ee600d4121803b111a4ebc4d9890d04d21fc44d580c7018a023c049882304aa20c430d89b70be245547f88289221920c62f18f8c904700d4121803b111a4ebc4d9890d04d21fc406380c51046188446248238fe226ac01a93af1366031c06280930c3626dc2f887bd8f7a45aa121c7f10f2e00d49d780c7018a024c121909706020bd44d989ab121a186c4db888d04d217c47be916b04ae1ef62c8912c8487090c01a879710461fc441882f9111a26ac9d789b30126094c12c87bd04d22432121c0350f2e208c3f888310bc6160c3278f6d048520c641189ab018a02f418289b70bd608ac2d68589079a24fa411c0c5017a023c04992b125861a7434f8a2f06091fc63cb92e500691e5e01a87970ace517441447bd9eee16447b14797806a023c04988290bd6464ca2e822b0c860abc34f8689018a0e04011825111c624cc48689ab06e6337a2bfcfc91f6914562f491728a0f0dd404982e51cea45e44c8852712fd00ee04780931e1d00d60628023006a14543f889a311c600ec4d582510b4a26dc2bf94911266141c66f457f936e0314a4883808a0f0dcc486403b906200840a487f11046238c04a808f0b16235c28382df04b2095c599877b126624341b9876d230e41fc7fc9133222a0ebc09a803a8a0f1fc44d1883111ae162c010814911c602540478093012220a414082a7121a084412a8227061a2ccc3bd88b712660c841b98761230e42e48ab91330f7a141c3cb857f0d1520c63f889a3106226ac040893f0b6626dc45088d7818a0e22450c0932136238c0479491126626ec1bb88d704ae095415388a11119235e3358377136615842ce85ef121a487c18687fb0ede1f1c3ed83612776141c2348f6d1305230e3238f7e906316a4040893e8fe31fc435980c7018a023c0128013004602444b380810d1247cc74286731f9605dc0be838904a218841ea949112e6266412c88311186215c4d7890328ae236a461c5a9220a230c4758373122920c646b8853106223fa4ccc01300460974858862a92e71acc8f9817d0d12191c19983350d4a096431549678fe2004c05e80830d66100c8f94925812a02449bb47f18fe21a3c8f9869d28360ffc8ed47f1817a004c3f884ef0f82020a28ac0350a2a4b0c33b92b10d6a1a343f8c40323b514564d18515136e16944d5867b049e0df228ac035134626ec04a80930a2a1a442ed909b0baa175c4d585ef0c9e16a4333893f0102208c3f889251266116c4cc81e114022432492c0811046023c009809300460c047838455111a08dc4cc84031fca13244b347f18fe224cc433c6bb11a11fc648689bb018a02541c58375070a1fc412a84551c1e51849944515806a26ec06380c5012626cc28a838b124a24341ba89730626399c44682690fe2093c4d586210bf245a23f8c313011e0084048834f0fe2219c904816f11b925ce048890d011e25cc12a834f10ce482465d88dc92e7023c049897305f20a9a4b9c093111a51541349108924b0e2c445c0c5070914564d989bb018e03140098093004624cc1808f07121a2234134851528aa08dc7e689ab0c4217e48864515926600d41b4942d248e115c7914243930614644b34035806a090c06380c5012a024c28a89ab135e240c84b838512520dd47ca92c30c3e222c4d492b10d3a175228ac03504863e1c2c685150b521694492893f08ae26da492d097258603141c280c70c3e26e4498890b06ea3e6a28ac0c7018a268c4d388ff212e0e1449283751f364b0c30f403584863e1c4b98591006a3c7c4d480c50712145278fc09501263c7a01ac9af11b619ac062802304a2031c04a808f010a024c04885ef0c3e18842dd803508620e24a48892912060ddc5008f311eae3dd40de80d5057a16824b9c0c500460944063809301223d8c7a889730c3e0e247b394911d8b0d6c7624973818a008c12880951ed6024c4b98f710b1a26a478fc5df0ba925de28c89388f5f25dc3d74f0d818e031404a80931f5d145638280c50046094406380930b76188428a888b12e6164446d89af06f6240a4b9cf630b7a3dc2445cf750b7a3e6a28ac0c50046094404a8f951e923dac7ea833d11b5) (ReplayFast.packedGroup 6 0xc824c0c65b28490d162f78344877b03745c642718686123c91d419ba39649d413883bd033525fe9a5850e92ef0dec186813709863b1a4bac269239520b6184882d0fce47424b9c41b1c8d259e96a852125fd258e34e895f885a254e07280a4929f19443218350928717ac11591729263054c0958e5a917703fc92f484f81ba24c219ec84f11760ddc1bd8a0a847b0cf411e493f859e18a4182493b86d2491a49cc9631cd62e1469749358c2e187c22285d68887153c221493382ea052a498c2bb25c524ae2b485869253070c75b492381e2248a221c4432915249e2e7909e8a7710fc2a6853a924b177c29c45958b2a4d52491c2cf1cc1247606c816700dd246e31484669233095c1ce49158d0213f2488c10717e90036005800d02761c3411f47bd80c61ef22a0c4410a9a1502485c177093a3362483c0151d09240e0bb80b88e8f0b0413887470c09168604585a091ff0a0c34548fb9c1608fa137c26f095923de18180eb04c9134e2698a2726ce135c2688a3691e30cc49238051025123ae667851b15bd23a626784d51a9523962f382f925e9238e7e18f2091b7272446bc5191399232e60b8ca306e63152460cc5319ba0dcc64e48bf917e30541bd8c64917f0ddc1ba8c028fe3305c1bb87f09177213c50a8a208c331864132484f909e282245bd0eb1eba057c83648b582622c32458cc1b195922a68e78c52914b057c0b28167202122865028a069137211c5214895a3ae38d2447c88f112a29fc08e8a78912b046408d8b40911f277c4de811f13b522167f28b4e9107483c007487f875639fa343c7090d0e1f7a43ec04d025d21ce029812e90d721ac2c785911e3121ae759858d1d5121862ab84fc90af002c1ee485393a22bf408e8a9a909f27f44ff4847a3c227ec5514841a57e0e4241ec375293520e61ba8377180120d60759428904b12141f48a2290470ddc9f1481f9876321c1b98cca9033323462083731999204e2ed93ff0c1a18aa408cb5f0a4229f23f8c37518091ef607480ce89d313bc274853c8ef70c041324507849e098a204c095012635e21c0c5e910f50df68e792312399007e00f8fb8854308bc9b6400180020a84290851f08b6253a150c8470a3a116c427400180020a842db85ab06fa0e04290851f127211544a743819082375c42b437d80020a842d889530a42214a150c95f0a422182144c977127509ae8128e62848700840098128810b023c049869d0d3e0aba01ac2f90c550006042800112961dec18980c7018a02f433b92b1258650fc44583530d3e1ad49238171203a4e3c8ed400180020214062802304a23f741c0803511d2240c48887f119bd00d60428fdd000200d4034826b1266090c494426b8002021401a8069071609ac12180c5010a0e2c000802304a200d403480bd04c2098c113830508b63f12121c0c50702008c12880c7017a0254049809104c2098c409822705420c1435986890cea3f2c49285430c423f5412191450a121ef443e426b818a02141c583810002008c128803500d202f44d588db06e609841318811044e220c18282690d6626a47e586888003021401a800100d2031c06280950122162c135877b0ce60df4344824f070e1a7434f86b50d661c1470a8409294618749a18511044e094c32784ad0512241c4da892b110a141c4d84289851223a4478891111f6242c439852923050a2606283871026204413482889027204c77788c090271fc41b988e49023023c0498fed0062034c04a809322c61bc48b043798c8e19442cc426b806a01a40428379011e024c414836d044e09aa1bcc90d0626093c733859d26de098c130888d0bde15742b782df042226cc1468269267a1d22135c5ed055d07fe9059408810b00d4042894a83ef43940ad907e824f055c823408583fe09ac3bd80c501220e1c04288e9126a23041bd90b8810b07fc3bd870504d601a405e802100260214339868910221ad40fb81271e06396c40440858ef603140ff838704d601a406380130126008c048825104c6098416f821106f2021417c8237275e188412182a10fe2315c48847f186ea0ddc45f42a1a1861644855408583fe1dec03480c50046094413182df04c208441bc838704d6031c05e80950126187c18282a10baa021448589b9236222d21bcc8b1102626ba0ffc26b0ef6000403480c7018a025404980910cee4ac4961888b03fe1a7434f86b51c2e528c20485d50a221fc41bc8085120626bc4d483751df10de60488981121626e44ca852706ea4322042c5a50b5a021445d8911136a269c18585630be208ac78b888e810b02540478085012602442fa90b5219643447e790d5057e0de421880d328b51fc60488935126224a4491891d0bea149c86c426b8ef601a406287f1070a09ac40c8677258650fc0ff893109e224a42d68914903324d447480c5070a031c38288c110220dec33a89250a86246c8e4891c84d703143f8877b070a01a4063826b103222541ba881f0e0a204433a89250a8622948e488a8903f03143bd83850cee4b0ca1f81ff116a13c445885ad1135206613587f100d22064961943f274e13c48ed4819818a1dec1c280c7012a024c0118705102219cc33a8fcb124a0944310854304c6098416f82111026090c7ea8ec5192a451428488ca9027240c46d83751929204605e802100261a3427781f51e55)) (q (ReplayFast.packedGroup 6 0x2ada7bcc67509c93dde29092c69eeb4bec549483d907a3da27b9cf7325e22c127b9c52125f13dc62908a3a9edf0a7c91481a08d634a6c3584f6b97c2147c54d4f69a92a14849654f678a3a37327b1c65106364dfa7aec47302620e8c71b4f5ba4d2032a787c43b1e1d3ace7599240819319ac1bd87f70d0a148c3f381310ede03227acc11f14313d5e7ab8abd023a270a7abc11f0232283a252c53309493d4e1bb866b0d3e1a943ad875d23a61e04356838f0bde0b7c3154cd398fe09b45614b19a08e43940aa907e858703d44a042bf85860afc8944a5b8cbe50724e9c9d319a62c640ec8a5a9ea3297450f81dd13a93d3e4e38acd03c22b9a252c47302620e8c252481d903a3cd27a6c1a727d93d261ba87f69e8f12741d181309183357c45fc52116511c3645f88c081970dd406541a586c20d7c59b870d03493d1608381509e871944323864d0ca6082c168909f0b353106332865f1881316e61f867118b536d66be8db48e7706f439d46af83c21aba4b6c1bd12d93cfe20b949883ab022c0ea4f3d8c9e5002796c4311e59246e078891a927f03c449f42758ae609d2798d47728e13cae06994429e4f00c485e4f218cf24e72466c445119925360ac894c927b123449e427b834e09ea336c6810cd928562018a149c9b17747264f1f8d221904324859f0c2d3c6618d93e08de3036c3784d0b82b24fca512c6931fe919b632f866c896728942594d058bd64a3267cccf91a1614a46824f0f8f6e4fd230cc61904c53c1e028923e8e77035439d4b37838a513a56cc39507321a9a2e7c2d50b9e2cda43fc3eb10fd28761398f5493a7274c0ed81e115b1274e4e98a1c8d5f4fb496b86ae9e071da41a04e619cc250c277cc6591f6d3bbe18687dc9dc3111c30e4ed78cf24912765c5f527593b1e26193b49d8b50cc34591cc979b0b641314a9d953a14845e64eb783b24744759d2d727d90bee1b586bb05f53aa66da81951679379e7548de70bf237b2754c5f30bea37926f7cdeb1be217c46f741f783ee3e0a48dc44112353a560688510863b041c18e4e6ba13e0a9a730c44106d64aac60980ef0fb1395e20d946108f604a4029804d200d2db62eb85d1146f0b5430f48d18d7a2342512ca25097e2db2512ca250986133c6734a25944612d451244b989724e146758a37098234d2717c05307a9387e2b393249c2f12a407e93c282b7437c83c815b1ec9382e894835b2265377616b82509ba70da4198864712d5373e1988647245d1d963b2834094ff147c53f4dcb83d2365a495c5dd125536ce18687da9b5f15743168f270ba5368e4b9864f1be9151e1ba92410fee1fbc2a38dae8d5f1354920454b86ea197c6d186af0fee200c2a58daf8f0e4fb26d1c5230a8e04c40c586269b3f3b2c9204d9d929e166a514cced099e28a26cbc2ff074d361e6b7851d1b9535fe0df81e49af3058c621496d82c225b2359c119023a2b3a01ac6b3006935de35b83690741337e1e694588fa3416482290191e7a40dc3e8903c99af025c1428fc0999b005c0138128997703040f74cad804e00ac61e83d493eb014c5a8485390a632b408d811f13e932b651d811917951ea60b9834e89b710dc2a4848d07ba1ea426d40af8f221b7c1ee80af00dd1bce1b9837b19790e3606e838d06b61bca651c08903fa4acc70f4c8d88661524298470181ee1c023bec4330ef9315e372891e832302340c84c55a2fa12748bf4c17817a07d2608c24724a530160819238923324641a74c0183d249525fac24b06fe335a5e2c53709552e162e08f1106bd2dee0868ee0969f29840f990ea9667196c9ae93410ca92b9632984a894f32ff46084a5f859e0b2474a4a4f8bae109c1574a279afa373a49cc9391ba6289c2da85af1ba1289e6e98a271bb928be2ef8f4e944f15ec6e993b6944300ac13b827d05aa206a489c03d01aa06a44894a1582fa20d22c2cb7d0b09282e2f28e2e9413179c1149222940f1a4472b4a05a84e4c9c5be83c926d118368109237243d182e306860a93ff0da419c49fd86d243e4028924693f70c4c09283348727076408c839293bf0c4c6834987a15e06bc81f41ff83fe197c3308dab0cca311c4c2c24f0b3919762c186a501c518be189925283ff198c33086650cbe18bc32e89851b4635fc6238dab130e277c5ee89fb0c1236bc4fe936d1192084402a824f128608849ce8b7b005a475c0a3832106a61d6c1b881ff192d27f632f8da50cbe16d42308d0a93f7197c6d986611b561994623824f0cbe19846d5865d0b6242146d249df8cbe19846d58665188e0c4c4ef8db30b624e046d249df8cbe261c3308dab0cca311c3318d7f130a1974308860f0626093c1aa939d028e38ac9d0941693b717b44c049c986da089c07149bd86d20c4c87c92b9073d26e62908ae4936b26d408d811d153d26d65808119179d26c63a28af702322f123a2c11b023a2a52264c7450992133c26a8d34935f5204a4149ab8d3a1a941cf44c98e8a361c3a284c91a7926a62928d96934f35dc2948d9c9347367c6bd8db2932b370c2938de88963265452f8a410962293a4ccd1191332404c0b28f449333057c0ac8f38932b26549ba8a36932b131c88849918c8a194c1a942fb85f60e7a2d0c087056a0a145c642bd857a168245bcfb3116d260e0c5835b0a26101c98f473586124cda145c28b0e6a) (q (ReplayFast.packedGroup 6 0x467c2108f8b232a3b043ea919881cb0874114802c80bb007c27184ab00b3007c27180591ffe007c271855321d606f429b852302a615141b6836b0502023c212829d054a0a8c21480e5022a018c02280cf0566017443e8183028a0e0c5238117208a31548bb9153222645ec07b803f034e01841d58ca280bb0acc0de8153091600a40798143030604040708383148e045c83e805d0225045e06e82e70eae079a08ac1870312050c43e41138112454c889918122f641f40fe8883166d019e95b8b3680873dec0218ade80b3154c00f84e30a8a054c245806700b1038633e92a31129019e1b681530502050c87581a9037a0d5c0178039025e413a02cd087166e4adc394873b21d5010e1bd8aa6803f03842a581ff01920db4140812b14aa14dc0d1806700ca044c813905f011201842a9801f206e109414e82a5054610a40de9063208640e4822905d08620ebc15a81fd008603740c680588227068c1b6812b06d606c409f8195219e044c65d8719046a0e1478a411380c20db40d8813f032a20340d1812b06d6007c212829d054a0a8c07280cf0566428c86990b72166429c06e803f03fa04540e8811303210456030811513d227b40e9811703210456030811f022a28640e98190827f26c451a811f13e1019e06481a306da04ac2a581ff09160dac3528067070632441c28b93059a0cec0f782b305b6007c21285d5027e06c41c68195034e26c452990e3220216f487e413fa06e409c80c904520ca418c04481bd01f6037421a813e80cf295429b854b03fe019a11ac1b106ea08d408c8f58846b146c5d741b183623d5c4f340678192068c1b6812b09160dac35291df003e023c212829d054a0a8c21480e500ce033c159823d05b2175431a9037204e416480c90652072418c821805d03fa08d231ac38d034e43cc87e90e322020d6c2de81b114210e36851906b21a642dc86b815525a508f61c6823d214641ac86390b30c6a42b211ec089034e03dc83990f321fa437487b90e100ba0eb401f823c871b40dc81390592072410c1c6904480cf04ac0318067100a1f4252ac1ff120d06c608c811b1741038652d854b03fe03241b6836b034606c40708a8f0a362952547c1d90232333c0ca812b204d03860d881ff01c203240d18a5b0a960db4851819514aa0464095903683630324547854a81c3152c06486a50d321a8c1b681ff14b61b3c07081b0951f146c64b41b1834604ac57c8fb10362409a52dc54b01920db44e2c51b17b9152e064836d0a961d12421cfd903de156a2a5c0c906d60db442188db0a9627141a392ba9087210c5894a4395e616d459448438a322c12359c1cf265507fe064836d09c21acc0ff88430e8a4aec46d89c598f6197c34287e70eba49dc7ad8f490a0626c2421c1ff0d6613841b680c910864d440ec89c5148614645d14a4383b2146c7598bda938b2f447598ba09087210c0ec8119101e31ea421c84313f2047c7ab8f5b032a28d2421c5211482210c50741ff819207fc475c5210a363522415c51b1a8d07fe064836d03fe1d1654a8519152507fe1b684e101922c142a285191622273455f81ff0e8a493a359c4e101920dac475836b06da290c2a5cad10727146456740c986da0dac7bc80c90a660e4c2a58907095e20ac56f8add15722a3c4e2830b0d664cd2415c4af1056290e2908a19175a317c52d8cc8920f1a8c34c869f0d4a3f64367855a90571484665454b8192138c25243938192152c27184af1d3a062c2a284ff09160db448383931056290c560889b1eb63d5a521c11b02322a5c5e9482b948620ac7ab811d1eb62c121c9c9070192152c27184af06da3a741d1818b0a8a13fc245839314862b4c415caa3151a20bc415924106ea3d2475987ef218210ec0eb81df0f0e4c1c15d92ea95a70db40648e9d0316152c25784e3120e0e8c1c9853315a62b2c92786651eba2ada569d3351eb60c24552867d2011290e4ec89bf1eb6270a1c9ce9d03160e4c560852114863d6c5074ac18a4227b21c9c393152e2ab62908bd2952f0764759852117410e4e0ec869f0a6611cc352852107263acc9028e3717f50e4e10d8407190e493c1c9927712ae18b416f87611ada1f2c2df85ef0c4a18ac6b849079ef203242a584e306da137c74e83a30a660dac2398f951c6e241a4fcc9f928fe046c08c8bd0920f04ac1c18c1b208e241c4fcca4113ae047c4fc4907a08e0e8c83f8b1902ae06844838f828a971294064cf7906d60db40648f73152e147c4b3851d157a152c5674a978a3e2a847be84c7152503261b68f89019231f456040c9952e19f41b58f790cf23dcc6a98521163a2b4c58b8aad0b56032458d8f53090649da6a9ca971ef219e43218d531a9a51742d38d4a952f2a5c7b94af98232226a54bcf8106d63da41b68a971f122a5c1b68f770a3e2a4a54bca970a3e14742a58abc952f11cc54b850f0a46526c79a837506163ea47a487fb10061d743c383230722120c0d38af8952f062c7c685231f022a5c7b94cc1990616ac6404a9786d60db454b851f0a423eb47d08cc09f5b0db45e34fa19f52526a54bcfa1152e2b045698fa99e6a4ba40654fa19ed21474549854b29353e5659e85211ae53e3623983a309593e267bb8bc69f033de44b34f7d95423df45514f7f86e60d827bec51f151a151c5474bbfa4f22efa7bdc37506e6) (ReplayFast.packedGroup 6 0x20fe2ef88d0903b0474927480d83b22de23efc22f1ec112661b993f7239902ae055806e803b20343ef84990039203628e801d0fbf11543ef48059156421a3eac6b90fa91f7e49b8521107d1f5e88e908c8fab179c4c047d1945e193c63747b7898649023d9c5d10bae0b54a2547b1879a3a623b2c21119bd1d5e68c8dd924d637b23a0c091019d1c6634d86a3074d1c3e1418fe08dff4a8469b464b8cfa12a48ac864b0ca61322367c663188113269c493de8963132425843c58f221e341e246b380c210e496f4687890a136a31ac48500820f12313c6930caa11e623d8479005916f60818f2e8b3715a40c88b6c8a973cbc43985868a6314846b7450384f64f1c03641cb8a0607140df81cb2139140e28181bd038e41ba281d06920cd133647985d2824f049c7c1407180e23c9c0198fb0894f0db44774483a3e2371a1c9c90124fa0d421b0c4b5099901660499088808701640218aca864736046df42a38a4e1494681429da39e475490f426b8996131c5b1406380c6011ca31423588e6129a111c9b513aa047c4fb41d588f604a20e9cdeb1be216946f0406d806603640b0806c831b03c423341219bce37ba08bcb532381044e32386510b3503ee22d8966819316cc59340bf8836249202ec69f0d4a0172032c7650721017617c822b1ec218ac352822b2352088c07d401f904631e200dc44108cd004600880c916190046064848b06da151400f84af031a0d1c00d811706e6004402e811300ca0e4c3b78361017e04842418af682430dcc25783930ede0d8407b875d204200fc18684830242140c1354121895e1a7c0e781630ab6048429186ff13261c1ca15406580ba01942418b0480cb122c089837300ca0a743b38781032a4d5c1c78e4904720b7c0e8c21104b9044e0898aad1545044e1b984af0a8a0e4c3b78361017e120c54940bf861a199483a8195034e26c4500826b1e1e3b7202ec69f095e122c11a805d1ae6047c59e405d93f2054c02e862704d60a8c2818b1080bb0dcc1868545039e156c2918e63219a264c3fd80dd037e50ac3b792b706c21ca415181e48023006c0c6811706e60c3400f81d1068e0324245836d002208d4191875b0eba474c3af920b0f0247341b090a11d5219ac4078a511cc63884975843b058205749f440118036063408b837301921a7c00f84af068e0044245836d050202fc08981d307261dbc1b0805d039e075476e8523026612aa02ec0010cca0dcc18684af0916156c29191d91e6a07548668993056603740ae8b370e1e017429843938d3e1e043fd83910d663cd2089c2810916007c0c6801b022e02fc1b681130b6e16ac2d88bbb12862ee2089c2810916007c0c6801b022e02fc089866506e60c3434f84af06da0e4c26b85b50a62152c79a85230ab6073c9f68edd0f021e0c3b78769034a0d022a5cbed12862fca298c30d0ff61ff43b78769068206941a143938502122c00f818d0036045c05f80c906da0e36548851b1769044e1b6869f0d4a169c2d78bbd177208ac17c936b0c56088c7b080fb885239aa05fc66506e60c3477583230eb61d743af920b0f024d5c1b08391071e0adc83a80fb02ba037409d81a50e1e01762d592d0803706341b681d10192007c1a3811300ba02fc291801b071a207455a851b18890e3600d8393023e0e3461c81a71f5102fe34f84af0ab6073c05f801b071a0e4e2418aaa871b047c61781950c4d02fe407801a80cb0c343ae876f06460d840ca829c80372e6c28d8a8a8023006c008836d025e007c257836b03a20e0c05f806500c60db435186990d4a061440286cf135a0cf4823435799ee148457942a582ba3cca151c1951a8e047c5ed41d186d6074400f84af028a19f457281c8853b352408f8bdc83ab0dd440783910efe474c928823483a3007c06481d103aa23ac4ec8b05099e2cf210cc84711362c1408c8bd283ab0db4064801f031a045c0e881d513f20864291837524a2200c3c393ed02c606d446d4219803e12bc48341d5822e06341b6836b0192007c0e884af0d3e0754291884283ab086411a81d5047b27b429089be83ab133c0ea8a92846b2f6c28d8aa08433207410c821d948214844eb4219903a203c0ec92ba83ff146458841d586ea076428d8bdb0fae49420e9c9c51545074634f801f095e3b420e4cd072342494a0c8c6150a7106361b580c9031a2b442908cbe831b0dac28d839280cf019c39440e1818a475c0704117819231ea08acb95154a047c5fd411397fe146c552405d988e146c55b40598086086200fc0c9003e068c27190bf003e138c08991750d3e007c27180590ab601740b981450ea6062c0a982a305023b0446c4113803e138c02c836b022612ac0a283828227007c271869f00b2156c0a9854509160dac1408113084a0a741528115038e045c0c681d1032245bc0e4907a83a3449c83b81c98a1210cc3db8b368323054c24581fd0fbe1d0495b8b37210d06368b69125212607f43438b36822f122c0b9919f0572071c7c5805b01b64694044850908664c1a08ad1bd237245940e48509086614c43d887b3256e075459b8f9724124242089c01f09c6462c00f869f09c601642ad818b02a60324245836b1ffe035c9608113022a421c3a991a51d8214240218abe822b0ae475d84332349044e34f801f09c601642ad818b02a60a0402e875302e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292457485b715d9332e4788ccd028e192a574c5ab164216dc5748a499492307c4c2c4df0cfa0004127939f25b62614400856f2832485c0168ee100f60b3c202805504bd111679e949687af167422283d694932924658cb250a42356a524c5ab149232c45904cbf86fe0bc45a94cb18b5631ee2908d5697ab07b417f839c949319ec2db8c1f000231146588cfd1b1e093c9cf8ae70cbe32246108a4918f62f52658cc451962000433d824f273e30843318cbf199614845e44ccb9996198c2908a39283a31fa665c4c3096a28e265fcafb1532273c40e8ac2996331142db8c1f15ce2bb45744ae78cf6093c64b81eb00024e7c96d84ed0102193c324863b04c22b9c0c44b0f8a4214645874c45988a527a656c5211531328e9cf824f0cf6000427680810a0e098464b8a8f01ca3cbc0c491ed059a0b3c6ce4c978636504a643d2a91cf24baa62ac37518a931f628e8d5a98f7207469b4c798a3a355a638c51d1471317e28e8c7e98ab49043f787872182311e312838e988b0e1416d898498430c4c49d8c2101fa0d52620cf1927e130f6123821f04c127ee11689fa985f34342db8dba897714a425d86c498432a3c87c4bff97fe355a60fd493180b2c542908d4a97ff14845904bf39a2214746794b9b959e4c9223ac47512892bce0f68d9695e303fc09449b993da26e2576c52128d52aee5778a7d8a4233ca506c1350c2b18545784a018bca38ca49bc6091c65157e93381f0826b24dc09a855f08b628022afc45b15e504d61ab8bdd026a24dc53e855f157528064f68a008abf49043f3876f2396099c93a818b061a1f943af866506f60d0411c8e730a46474c50688230a1e11a4322864f1b66167c2af85611a42176c6d74abb926e04d45ee835714fa14846364a7da4821f9c55d837b218217bca18876f14fa49d48e582690316099c5768da310452d8e1b492aa96a707ac1ce480d8a6608d20d2c6b90ab504d63798937026a203422d937909a6447c2628c2302a6122c0d28af303ba14846754af3a5e62b82506c52119d90696186866507223b7403287810b4e1dbc0d2480d826a2aa460e84b517362d8a09ac6f317ba199409a86850fce1dbc4068153141a2bcc93a8bff1ed12bce62e8abb24ba31c2506caf3197a414468a480d97ba199409a86850fce1dbc379838309fa20340f98a0d21e62d4c93a413597ba1bcc09a815306ae49043f3876f122249d45f98bffa4ae06ac3f54bf3959a148465741358cca1bcc40692410fce1f943b7875f141a0c3493a834317e6495c09a81ab138d2fce0c58acd1962065474e8cb2826b495c0ec813515c1283662e8abb24de2832406caf3197a20345184bdd9552148460e4bdb99f2149c2958cfa826b0c348e78e73053a3acc77d87eb0fce10ec0e186af12ee04d43b78519253a500a3f5c30d239e39cc14e8eb31df61f9c3f7843b0ede1e1c8e5940325d60ad43f54bb9838610ec2ff81df176b1464983481d899e20725d7c26920a51fae06e87ea90b71af442d4937904624dc6998d1d1a5e30a463b8cf50cd60dec5da8775175d2ed640186ad238239742f78d25017e34aa5d7c37b0cd649d48e5818b04ce14746898e9d1b463404695846b1cba15846d987fa926f51ac49b8ba38a42468a5cdc4af1896129460f4b958ade25ca5c9c93719d926b62908aa8922326b463642bd86f60c3432f829d239e49843f387e50fde39cc0e1876f0ebe1e1c21d91cb06824bac06e82bc91d717bc05f482391d6244230ac52119e9016602c8ae08c27184c30a80ce8de7007c606801f0de6317200fc01f06e6208c615420b841609f25bec51b1a112d8e28d8c2096a706ac7a74b3385da0bdc0674b1d818207d2589c0c303dd2c46549835495f3098457c825c960b098412e804b15f303a404147bd84ba1ef41304af793d64b6219bcccd066d0bbe17f82ee80b32bc425a8ae2803b007402c4741803a1d02325c01d0c9511e600e8478899300742644ae7803a3c1a072c01d01c9038600e80e095cb00747b14adf803a3e12569c01d1cc1181e00e86068b0b00742c24ad1803a32b2567c01d180915c600e8570928b00744a24acb803a2cca305c01d0c152b0600e92bc957f00747444923803a248a3ecc01d0fb127ce00e89f2957300749ec4ab7803a2df2177c01d05dd27be00e89ee955b00748a54aa7803a507a4c7c01d131d0ede00e83b6954b00749eb4a05803a2812551c01d1fed2a5e00e935c952b00749d24a93803a475a224c01d08912a3e00e93a094b7007461e43c9803a0f2252ac01d1d5d294e00e8e968da700743694a51803a37e251ac01d1c391b2e00e86ca844b007411240cf803a033a50cc01d23b100b600e802c9423196c50549eb823e046c4f54a018a3e33aa4dcc9b919d527c60ec811921e927b6290851d15cd27a62908ae293cf14844e349c584d22e124dcc51f15c126c628e8d0c935b148455d49378a422ba2488cae10a3633a22d1c56f0b45241e2908aee91df17b493248eb8a3226e246dc36905ea089c46d40358bce00d246dc4a704ca3c8c1d348d998564b345b548d18bbe106c4b985d50ade37fa1d4c01d075122ae00e93b28c4f007410f93a10aea189a1a2c267068911ee20d8c6f0a2211ec0d0489b81fa052a44ac9110295220e3238688846708cc2f593dc90e70da4423c6bd03d60e82421c5e911a1) (ReplayFast.packedGroup 6 0x295c07e834b13a21dac22f8ea6869705ac2f19327281616f407e8cd90b123d84582834b13a20b443b580df04ae0a9c4424a5782d607244cb891503e6295c117812b13a2396c753825501824f224e8cad30b5e3dc44e84ad3938e148451145bd800216f252bc16b0bc6160ca03858903922c141258997070a2456a0585e3264e00044628ad30882117c04194690c4215a4945476b9f16413c0b090ea8b0307d40b585e300024c9ca058581028e16f60168ab7079643c22c0d40b0bc64c9c32c80010c9507d60e4891481c319f41a980e107090726340816b0bc600040e484f30b020f2c1e99327005a05045c485bd030a060c03e81f48b7b05ac52b858107a60f2c0008a93076e448c2de876a97130c045c488c494af05ac2c083d3079600042f19327005a050454983b70d020724279883114ae01f45da81f503052ed62f185830c9e0f4c891876a94af09940c3830303e91dae210851316190bee732800128622b7c17d458182d6178c00085810c86350455b8a57192d07260b589970ed600045da83cb07a62a4c0e44bb582d6178c00085810ca2494c52bc24b11ed292e22393ee91ef117c22680ce8ed71dac1e983cb089a23da3b5c1450bc61604726940706fe1dac46249b1818607d24cbd2e502d523de000814501c223da400ccad17911bfe91293d08c0749043f787870fce1dbc1ba8d9f22a24baa300c9cf0a4228e2263d3171985125624a8d39098628ea24ac4cf096a292a0ebc52113a105ae0eb845b02d511469128fa283af31ec6028c7b1002075c22893930c0231fc64484c70a5211ac24a84ba8c030dd42a387770dfd114663d899683af20042d78c7b08a205ac34081d711d2308c65a81df94ae131c51c41d7891620042d78c7b08a205ac4d88c991b7e26244c68cd11a1a352c1ba8cb514ae3acc7a490c103ae077c3018601176926c663d89b12726265c63886af18bd265e2288996936320042d78c7b08a205ac65a89b119d932d604094691801200663d880118f1328e28f8afc9663371428f8b3098f7169c4008c7b162e14846a64c7b8b4e200428f851d15f9300633e814509ce0e144c884a8954f147467744958b1a1252228c16b08b611424c2cd430a362bea228c16b18f61144000837f088223de22f80ce88a311440b58301073a1c6607781f088a331ec0b580010e32114447b47198d0205ac63d8719130a13cc5b18301154d261649d89fd06d2196c35d80010c5e277c4c282471b962b3c5288cb48e3305ac22b8c7b02d61a04180871909e62e2647b8aa786fe000422080cf180203ac9bd48f786020e74651946905b21ea238cc16b10020c0463d867d028a2fd46519259060200045698441154e033c38c80eb11ee060402885bd1711328e0008aa7073931ee500816a98f331e46db43238646366a622c20d0ba93086307859897bf2f7c1aa4465818614fa228c37f08a211940674be38d4a3fba5efc313029603f41994a7d99fa12d467648018cf605ac000824f14fa3c84622830118422b4c12e85070092200411b4a1b995e16d46614a17943616d450b4bd7a5fa2ec25dfcb9f0b6a2e9253ec16b188a093c33d800106022b4c7e6850700922efc5eb8a7d01ce50b411b4bd78602141c7e68049049e19ec0008c97293e01f42b8837f27ce033a5dfc049049e19ec9cf8081184229f411b4ba3976e16d45ef4b7d976616d45e44ae7978216d45f64a6999ee16d46af4a3194d216d45184a7d804e0c649f84a49849e19ec9e7934682d729240b585a70b62358c2d385b107ad1b4e00084e701022fd4a1b86d324592616000814509ce02044fd8c3d0c9505ae0b58a490b6a2f8c2d8898519e616d43408ba2943f354428f8b00930f148454f48958a3a148458d48218a4227523f6c51d14b905ae52485a70b6205ac36bcb2d088b14846b143d78a422cb20b5c16b149216c41eb8ceb000219ec127939f1842322a1ebc3d702d633ac127867b149216c4645865b062627241a8835519b248f40a58895004e03f42b78a7b088a14846414445930e14845b982691ad10f5e0b5824f0cf62f8c52485b50d02325c36b8cbf15ce0f5c22288228daf093c33d8c970002328c5df89fb0ae24dba0b5ca490b622f8c9e085b5063e05ac36b8cff15ce2f5a36bcceb149216c49e086d70232130c2d88c7b249e320a36bc6d7149216c46758521147d1b5e0b58be319d6093c33d8a490b6216d464b8cbf15ce0f5c2228b7c82d72f8c52485b10b6a05ac67f8ca3149a34042d88cfb149905ae52485b10b6a2f8c6758a7d06c229245f18ceb0b6a16c453e93c1143e14844108a3f0fda1fbc08c81d90dae1e1c8a49235072205ac10b82150572425253ecca314f933ae127867b149216c40008c45161233ac54f939f184133ae6838a490b6233ac26189d499d7341c52485b119d62752689c26922b5341e6228be3149216d43408ae7234534062678d3a99f74f0469d811d102b1a148a4924d0fce15f4319881499d731ec5804a1f943e331c63dc46b023a198c41087e70f4631ec8a44ce99b8614746b14c8b8a422f3a5f1cbe3149216c428f85211aa12f5e69d8bd7149a20746454ccf95da2f3a63dc57d09112f8e52485b1163614745804aed8a3a2f8a524ca4919612ba626f8145010250dc0f58ae904960d3c977826295d3000450c4a498b56292463d8ae89493)) (q (ReplayFast.packedGroup 6 0x5ac340858514191cde2908a908b0b16142da87370ecb135c2658a388e6f16d439b450197d2313c6ad850114c91cde0b592410fce1dbc39b8a9d173a2d0c4ba8bbe8e6f05ac39b83090cbe202c9264737a4821f9c3ae8a0318660474942458582d61a042c286c58d8a2832369c68102691b162da85b70d53132c2688d5b08b6352a2c2c16b0d02283424585b502a6162c0b592410fce1f943ae876f0ebe19742b5870d21821fdc33686a90b0a2efa354d24b26ae0c2494290571df61cdc0e6920f27e919b66018c15173a180c5a5465d8b6e16d40b586810eae313c5c089751935161615e8bb08ad70004955830117c627bc1ce45018612238225dc17b07410e4e2b58392892b000447b448996be16bc5b8439387963a6218fd3d10251075e7bb8f74839307242d5933e83932ef42d78bee82d7075c18f8393039205ac24485ab092a12ec18990db270233146608afd1ace3adc69c44bba5ca2f2a24ac48903ae05ac18f84cf092a0c4c117938119be1e8a24ac4890b560c7c4cb8521153512260eb815302d6122418990db045e383c80b865d26c61a948f18053025203f49529406891305ac0e4831f25ca2fbc2d78bbd08aa333a0ebc31f039205ac4cb81d7092a16ac5e58489147512565e78489147d075e4cb84950b56075c0b5848902d60c7c4cb84950b5616dc25d851d08aa2f8225dca2b177612264fd8488892b265c0b581c9063e12ec2d7849513ee08bc52e449582d6072418f8997097616bc24a8501079a05aa244c001045e1222280c16b0a020c7c0e4899702d612ec2d7849508aa2bb2280c001045e27ec70781230b0912560008bbd092a28b225dc00117de29ac24ac22f13f61226707865d02462ada18fc48902a60c7c2db85ab072607240b589970cda125425d8cc10b56507457e44bb82a61254336811d103a45241088cdf18e51226244831f0b6e16ac0b584bb1c9a4b941e68cee8977122418f85ab132e16dc6778d671ac217cc1c9816b079a16ac51d85b719de020469c84bb1a9a13b42024489863e265c2448455063e265c2d584c38a3a148458b44898b5616dc57543d7823a133c8a4431f82d60c7c72681c9132e0f5c6b185af079a33ca1ebc39303920f5c25a842b8a422c221ebc31f02d639340e483d70b5e10ac1e68d30885705ac72683cd02d63d8410881c91b3e31d21ebc99707ad0c7e24481c9132e185c215831f072635c46b491e51a76130c86086c506e2148c0a9812b136a1aa2244c99708560e4c0e493c102d6047426784890a021d948a44489899e04749e08de91b221edc235914909121f9a215c1c9132e10ac3698d630b5e26523f6c6a514091b4e1eb84550a0316bc0e4890687af07241eb442b932e07241c985011aa235c46b491e5085514060e48f670fda0e4c4cb85010da605ac00085e9079a4c9c5728a051d320504321835504961122369c5af0392344467f8d290bf212ea280c1c919d110ae25d8d3a872710ac0b589d10da60e4c2d585b714e910ae340816b13a20ed421586d30a020e4c2db8a59099e11543d1c5b70b5605ac6938bbb21b632dc62a8c72872705ac0e48501076a274433e87a30c2e2f3c6b88d6923ca0c4c4e48b730726320c134915c8f4705ac0e486d313a21b5c2d7852108aa2bba280c16b13a214042d585b70da629bc3d184cf14e91e8e53785010b6e16ac369816b13a21e8c53ac45519dd1e8e0b589d10f46115469347a3823a197c920933522921f9c319848984221e8c2444a6f82d627441da85010b6e1b4c215868114b311546534a578bd6403a280c6d302d60ed421581c913a229642d785010cc2133c4cac45519e519864108a3e8a0307240b589d1076a10ac3698a590cc216bc28082110c2e265434291490fce04743ae92a91981265618f89948a031b4c0b583b5085607244e88a590b5e297428084cf19be33ca280c6610d0a1f9c3f287c723a629bc6b88d69253e4c34203850114ad29be34287e70f4604749268633091312241df945894bb337c5164a599ac637a4535811d0cbe133c9278ca094af086c6a24995947e29d45378a2d0bf2137c095822320c91b4e0b581c913a2265411786d3199e16ac7b546d382d6265411082110da60ed421589d10cfa000452b85ab135e2cc432f85e915ca28140a3835306e229648a490c1023a17cc6b04a599476147452c4a57839205ac1da842b09aa2654117821113a233a43308a57136a452252bca5d0a3a28fa4cac6d319be05aa26ad47d1aa2135451f43b58cfa196400086910ad217747b08e4d0b0251749938915157e0ed43d9442b828a05ac32c8001085608c4110899509ce192a4cac16b0856088411881450cb2000436984e30c951b4e0e4816b13a21b4c2d585b7154e343a369cce90b5e2fca215c42b01021b4c130824b180110ae0b585e9028a05ac2c1940706e207244e8915909c612bc2158a57132a16bc6888d3126e634224cacde91b5226543fb442b82d6160c328925304960514a0386490cb2000421580cf00fa099456c92ee94af16ac2db8d1b2182349a4e8c67d0b1124561188221005922161d08a350ab51dae1bf834e80373a0400d41c988b607222c4c5672525072622b81c88b03196434885691f450d2e1f98f5e83bb4c4c0ec81dd14b107d626593648393265c2c0816b0bc64c9ca0585bd039207d448a81f32676) (ReplayFast.packedGroup 6 0x33c41588cf6846b04d41c0823500b216dc5e7816b186e04d4580851504220884118851f1aa2159c92584af097e135c28d8d3b147e351433c821b101a3a640a18aa280b3016409a822f0579016609a82a10d0205ac17484af13da148441184a500b10ba639b852105d22aa2150c16b026a08d42db82a085d30ba492542a1930e132c15082e98422145215ec51502690a86925829d8a422aca11ac135128604d49b6822f05421a0415e82a1026a4db414e821102d6116c33c84af0d02312ca0a84c51d9a2f944cd8523026608d458642a1826a4db4117813526da0a74150821102d60ef436786850fce1d743b782e8890330c428f8aaa85d30ba47228a9d16822e644ba8ba0877b0a7409a936d05420844464856702d619e4610865907060dbca288a0b05d22f4c5e38bad0a8e2e82174d24b181e2fec5a4860318750a8609a82a105d21ae41de84cb13710ef609a82e90d724db4108816b034a492c7bb42e9826a0a741b7816b07064db446485e3077a183c17443bd8c56094c2ce42e9a8a23be2158c75b241625d4636429d826a23143088494834b14849814135826a05ac34081a5141a1d5c2da85b70562377c6c58d5b189e26844cf82e90502120466d8377053a0ef43fb4481989e0dac17a851d1b761af446d8be9105a216c53242e982d61a040d28a0d0b6a16dc6ef8135056227ba0d2c1350d02069415ec45b223d0ac62da825f897e132c69b41a58f4606942f3813502d60bec12f8c3314d234dc50d82f906ee0a743bb85ef0d06352a12fc1a50562121c12f8ae6856304d40d287a305f61aa42f382810c4605ac36782f90d0a1f948e9851d05620a7473185ef0c561ae46dc898d13120ef2158c45b19a1097e1b68500834b1e8c09a858b04be0ac40b5868109f20ba438685ff0f7612043bb87f70a460af45bc81cf034a3262240ca1712ee3192174c16b11b10ac63d1825f0562054c2c585ff13ee05ac38682e8856305ac470425f84be05ac4e88b6284bf1e8c0b581350d02097c15884f907061c348c542b18f46097c0b582b10bfe1c340a9858b090117fe66e8ddb170632742b5c26906f912064fb82e98a422b0c3f58ad4856319b4629425f8f4605ac09a86cf0ad60dc44cb816b11c20c244ca924d14d2047c521413589020044174813502d61a043d18a0d0b6e132c2808d5a826b0ba42408011026a0ac411387a31a3e16dc6ef85e704bd0ac60b58681141a1e8c174848102d616dc1588c4f044e473c3f2875f0cb90ef62ff83bc8cbb05ac627865f0b16326c186837b21820d042f782390226487415e8cda856304d417484810022179c113825f85f2239415880df05a2097a09ac2e9090200440b586810cba140409a85b50b6e377a32ec16b0d02197450646838d7218aa32ec48100220ba43d1865b0b1605ac00085b70cba313c113833919360cc40928f43152e0af47908cdb049a0e24a1e465d8902004428082e8877b473c3f78787053a10ec92b93b103860ef2280c65b044e23947a1833085d31a0c1748a6915ce28c432e816b0a02314a32ec16b0b6a30ac280c66506123c72174c6830cba197c341848102d61a043d182e9141a16dc28042e98d8a0ba432f8a3917921cd457d42e98d8a0be42f3862305f60ba45d8829d0bde18ac35c932317450ba692087ef0f0e1f943af91d30fce1d74140848b10e6398c9ca82e88d8b05ac32f8b9d140630cc40e8c028d0705ac340868314d22b9c24384cb0269121e45f816b0b6a34b461585610cca205423f84868d0705ac34086c502a61204140848b02d61a043d1868310c249043f387e50fde1d748e9875f0f0e234c50685b7115a336a469c7a30902218492087ef0f0e1f943af91d30fce1d740a982810916188c46988ad9cc60ba614e843b24ae4ec40e180dd05760ba43aa92b7140a22bc4568b8c940b48cc9fa8e2091a712043d1868310c2330c5eb8873a4821f9c3ae826d15a921860b58c25186616dc62786a982d621ca341c01102d61a0417a82fb10b6283461785b718f912060b584810d06234c5348a31099e1e8c68f85b71bbe2e0c6ed8c530d02327413486a916c650b493e886122b5234e341865d0d06120424587a30b1605ac4f787bb16c60c041c480c1049a4ee23ddc9ef02d61c3446989f708b61eea469cc15140623544698c33189a300c7a486af1d662ee486049ef82d61a0409a85b70eae313c5c08c9b239e48c44ba468382d61a0409a85b50b6e1a0c6298ddb1abe2e0c64e8ddf099609a44e8856b0d530df466e468382d61a0409a85b70b6a1aa40b58681090204d42db85b50b161a0c65889d187060e243088a008d0705ac34081350b6e16d4341870d13a2336c62782bd1935274634189d113de27de0b58681026a16d463f82bd143527be0b58681026a16d43dd84e323151eee3dd82bd264632624e8c16b0d0204d42da88d9986621ce28e845b18911a0e0b58681026a16dc2da8b6310e6356c28e8dba8b0b15c45cd44818b0a29a457388d90d06132c68f8d2d09022daa46ccae711b2347c2db8ddf0a3a116c6df48d982d616d446c465d8f461d94514458582d61a04362858502d61a044e8865d141927460b583828cbb1e8c32e8997995a2df232ec7a306e22654934865c932b05ac18088e12496490410887e526b60972470cc330f6f148455747a382d61a042da8a0c8b0b))) (q (q (ReplayFast.packedGroup 6 0x3d52064c0590191000e06d82b705ce1d543708df7000503261c580c88c7318e42ad48438626269a415c25312361672410c93b062619ec0b783548f4f19ec1a8473586d21bf6189867b17bd17c61b4865b0be10a8e5ed8cf9054634521a4c33306920602363c03300623ec20c6cd1b03191b0e1318ddd073d157e3ce839e8a630e9c2af839e8a5716b42d98c7888571af457943818d8e14aa154d311071207d41d340c981920e0415484af0d1e12ca154c42b0c2a0aa421584f90a6220e22f8c93b0fda19ec9e8453186d21cd429883130cf6093c5ef45318d8a421c2d98d8d14ce04dc62842a9885613e441c8d6f14e62ce408d904f199a0aa45c88ca904fa344a25dcc270b4a3092215ce53097610ac84b86c50c2e346c845853113ce26b409b89e88a63288c60e813719cd12ee21590970d8a0da472982eb12d6191c1988333045a04a40148e2f097612f42f885310b6616b46c44531826e14c22f8d08107d6420a25ec5b311b512ee25d85b3097914c62d987b68977185c25d91c7211510ae84b85310856425c29886c5104217c455981371ca62cec30b8fd1165917c684b85210a6334ec6b88a3f0d8a30dc09b8e530977185c8f2908a8703259c27a897a831b348c69840c9831a064c30a818d0976064c29883810be2148406445f18b663572298c1210c2e3bdc42189388a5309a45ba41ff8a5214840ff452990562c0a25dc19303cf14c459c419386d2216c35e93a709de373c12c8546831b259c4bd86b72562394c30b81e70c2e1b0c25786b702a60da40c684bb1aee0e7c19c81751d5a094c15e85290be2064a0c6c6b706d226d40c645f18be21bf20c6c18d240e0e9a294cb090f4e14a459d46c39ca61b0a295cd851b9a14ac4d146c79af626a44d146c38c2e147c0f3d1f10d6e054c1b4896b0c8e4874199817b02fa05c41d390ed1f1e422c36180d9037e400436381e6936b03341c447a795662bbc5848b2d158e2c04186846b0f4d269e198833300a247da4cbcd610b4a356241cc1211071265687c8259286d261e0bc8e1a8eaf34ac6f683690eae16b439a8de4930b2cd42908d6a92ef485490346d78dae0ce2483cd171a5923c62908b230b4a2caa3a2c7450a424c82474cb0f1309239653288db8b5a298a46ccf3f1525234e74185711571232e0658f4d24ed23261088290917f0dec8e048ad8a422a0244ac51f1a690f2657a8afd07b62b8212fc25f14f908ce1178081079209941198873817a031418243b7876e08bc3288f9e8fab1a4c3ea4867836a48ca430c1d903c120fe27e93c28dff1bfc0944223844626d451f48398c2e469a150c647054120c64f58af7152120b61658250903b06d43d241e195b6078458d47378e6e49fc8c88cd08cc7198c62d47bb80461eea40ac39314b51fde348883e86bb03bc1ae434986923d123f8c5e3251509c633482708b43035c2d047ed862623c23f5c2df19ad1eee00b8ad08f47070c646470182ca1c023bbd287288d003e046800e8e6f2b544e781e116291346026927284d74d7c13584d116dd1cd62b3822f271638c436bc0531c311b16a1d814d062e380a357c24d05da096a050c5ed014243a2340c24d05da09721e7c81f27b60ddc41c86af17f50f1e1e383cf159512d63408d03096a33da354c3130cf6093c1aa865b028e4a045474681897e132c69f466da722372232ecf3f161918461e384048bff2a5c2ff42c984920974130820f059201fc182460f9dc24cc2154c5ed0551131626f84c4898714842614365861a0d922ffcaa5004e22aa1e4c22f07920cd419881230fd90f263288315062e0f249c545bd845e337a2b5d48d14c90aa61b4865b044e0bd47338f430551151e0f58f548a4f08b409289fe899f322c54f44c3898616ac87f44c588e614cc90d436186c234ec2678a4c89872cb42d38b2480b3016422a805d00b2130c2528dd70989130e25285ab0563130c158450383d60622280c36b05ea216a262c5b1183d129644a8a1e8933062407e8186892b0c24603415fa0fe057c7c144879aea0c8a240d2a92042300a222c5090a050ef619e918a84670db4119434b8fe2232a19bc30d1e2d0ba64d385271b05077e47481de857b0a7c08683328543194c18b93c2834b069424041f5818207c20eec315066d017622b805980ba077402c81f483bb16dc02e85af00b22cb42db85af0889072618689c480bb116c4dc85af0b6a017402c86810002179422d8b0d0d26219c7b48c792816478c99385bd062e0edc26984fd03e6077487d80b90695017602c805d03ea116c4dc805d80b216dc2d786d7039201640b582a100ba0be41158f0b1a090ac66518d4c83eb0ac424341c9839201640fa848700b20ac657585ab120d07d622d81f4839307d402c85b70b5e0724265845b1ac5072615881f500b2116c0e442b18b5e16dc02c86d700b20ac42d785b5077a355c15e82e8877b262c1de811f057a2c82158c5af02d60ac2244cbb30a3a2eda243ccef0b5633ca0fac9b900b216bc0fa85af00b23dac02c82a10b5e16dc0b582b119d20af417483bd8cca262c9258685023e1f9c3f78a85158a2b5c3b7878709310ba602c8d61198a12242b58c80857b492c1088830856330d42908ab0854316bc2da8bfe846b36942928d8e826b197c3564059826a250c09a8381046a01645af8bb302d6307415e82112042) (ReplayFast.packedGroup 6 0xe748ff8e85095114de002825900920da413985368abf0174264855f0cf224e22afc005032e0124414805d043e2b3c0938005032e012412c8f230a6f0e749338082832f00141b483391e46065c12e82d70739065e90e800506d20ce402386470ca601740748083024f05f40b784a88153307467b8cf11f7631b200dc12720fd00161b481970c9a0cc4117836900361af40cb864d0662157c002819700ba006c1a380a90d22192432082f12406166449c4197832e436c0cb805d0cfa0c4c00d85370ae60d541b4885b0cb6093c3f687f708a115ce1b4885b108514de02e81970cfa006c35e8537072e26f229bc1970036017429b84e3286d14de33e831321f20da44d3825306a9065e1b4801b1422065c113801b0d7a01741b4853710b60e9c41085730666194c323826e8ae7006c29b8829032e01441b4885b0d7a0e9c410805d043e2b3c361867904dd14de414853700ba006c1b48333032e0c5c5478347045e094c79089388a6f20a498882f106d2006c21586bd00ba0e843a980cf0a6e155c2554197803601742b9921d0c8e194c1b483390d7a065c1d345738c960bc42b9464b86d20ce490e801b0c8e194c35e805d0742065e3a9826e8037065c00d455184d22b22054c3010f3a2d8a002c0a90f421e7412980048037017400d84c98cea25aa144c3c12309006e00d89c90511113670a84748513017400d867d062627f449d90f906d2196c80b844d0d761794a168e9b23f647e45a8864b0aa20a22226c44d0036017418989fd127643e41b4865b202e087c41584510fda18bc0a2825323b619f45a884c9159e0eec4b184a923f60e9a415c05d0cfa0c4c1b490170cb627f45a8893b0bbe1a9c4b191db083a23c232ed1db0751113600d90f900ba0da4354824f004218bc3f6401b80361aec2f28e9b00ba0da4a168b63089a0ccc3298647062e20fc32e88da889b20ac226853e8cbb26d429f401b9fba006c32e92631271197602e83170c8e194c41f852706d20e2632e85fe8037006c1808b6304c60b5e16b83888037017433c8369120e089c10f822d128a0ccc3298651062e20fc461837904a6093400d841d03e9251633c865b065a2b3c4a2812309fa385a483c05d0cf20da419c921d0ca60c5c41f81250bfe241c79f91dc92ef1cfc2564907920e12b2492d21d04c20c54128490782e2128a478c3130cb613f466548db90560ccc3298647259120ae3a991fb0955192e33e83550402192a410c753284205223ecca65078228fa39ac62b08be11343ec45519aaa15447ce44758d2215bc23a457f8afe3ca41f68fc71f621cd40d4902288eb453c23a802c8e6b40c41f6903284e7039c1394573a1f20e22280c5730b3a083c16a819e83eb3aac2eb8389135507a61278734832729cc2d98a66831b07d41ce4063831a241a02ec19306d207a419c865b243a194402e86910c8e43e47ee831500c6106428081e90cb64874328805d0d22191c32987a78bbe1eca280c36903d20ce40c9865b243a1944023805d0d22191c18f83170ca614040d085f19bea2c320f4c19303d214e60758ea683d3064c0f4805c883b025420c85fe83d305ec11788f112720da4113821f04aa01244108fdd0bfe15bc2ef84190a71064e02e83690cb607a420e819304c90a8e29e82a283270174117819306d24d3449c45478bbe206c2ba854f0bad14e6723819104ed064e02e87f7032601742b786910be210744bb89a3073910760c9805d06d20bc420e90f903ba14e412882608a730bc417f8538883b0c04117841d12720bc417f805d0a731fdc48d8ac1124910760c9805d0d6e1fdc9c143998732163c2c8919c873344dc2c6913e8327064c1328527032643e47ee921d152e01746e989c50a8e265a1a6caa31c8d064e02e83690cb6064c0f4c6bb140d064e10f852700ba0da40c98263069a0e6446d8fdd03d217fc01487a71356107430c88f305b205e220ec613049a14e420e80ce8f4f261c6ee439986d2087c1a6822f0a0e24e21a6c6b7212e394c3614193845e064c1a681eb105624e21a6c9d10326094c0c4832d069a0e647aa822f0f4e24e21a6c05d0fee27440c4832d0cb608bc02e8691030e0da41d08f55069a27d40c9911f1aaa26e24e8c19300ba27163fb84f2832701740c983690a4e425c7ee85ff132f246c40d49878c26206a3abc9350ba50a8e15191a48a9f0b5413b434993aa273c2d889d682f3174c2ea8095075103261b486b7074d01761b480c900ba05e4a1682739e460ce202ec05d01920da40bc80e7182505e60bc805d01922d8c180826305ae0da407781f108a6033c1c480210fd905e6a1680c880bb03241b4805d02f205ee35d836904b2261c1d3839f248e3f7456f8a0080bb03241a486bb06d25194a168dcb02f609cc02e896686931aec1b483330c8e490c1a481eb09e6153a1a4c36906920e820bcc33902f2304a2a7d24713890326064854f13a21d5c1b486b712d64e0c323842b1d4e0cc2478c36912f625ac0be86470665153e06489d10eae265c35e80c913a20da4347896b1ca6425c17586450c8e0cc4199822d043e04a436180ff0a9e4c446bb454f8a9e143c47849d18192265c0c9898580b226124cbc0c915fd23c64e888f1132d27466d68d688eaf01643ab49c5a84606124d6c029003204a24d4ce190671268e4da926708cd236e1b4885b09e6)) (q (ReplayFast.packedGroup 6 0x77c2d284d485ef0bdc53685a514e50bde2d8856a82f703240bd42bd874e16944d78a6c82f71afc32d817b12cd09fe19e834883bb017419c833103ba1b5c4d4864d0c8e013403d84591412099413082ed05ee094415e868904fe1a748268a55055d0d261c181f30691116603d8651271603241c1864703e6099413082cb04a21194a1d8459116e1a3419e84b1224246b4879857d0e6d116603d826504c20b2c064864709ee490c22c830488cb24fc94744518a7e11940668380879f010c4588521079d0d2639b90e48543121c6d285171b7d064e165830482f715cc02c405d80ba03ac0bd40bd80c6463a04dc52703250176064838300ba004c01080bd03de04a4228405d81920e0c02e865b01360a8473382270ca619343238317048605241a4918b278612ca1a4c33d116222dc02c85e123d10a8604d805d06920ccc3238e8706920ccc04d80c9070612b44cc833d054212cc8c544ad862e05221a4c349045e1b5ca2c43498136017434780c901360e0c02e865b069220843858559095612cc2b980591162462a1a4c05d08b603241c1809b0e7e22dc19e89ad00ba15141a48015005e01344558647095a12cc406818c895b43cc8488f97128e0684779434988ba04a405280ff06923bcc2598e9d0319108e35a89da8697006c0c6409b80ba155c02e809b06720ccc10f822d062e00b41a58347029a396c79f818c8697026c199831700ba13e40a483330c8e194c72d818d0a6612b204dc05d01360d1ca1d80c907060d2c37981f715a50d2e32d805d01361ad44ce8347287603241c1854d06961e4c0fb86a70846063479f9461238a157a1a5c2eb01920d2a2b9c69116ed157e32988aa8a6f185c02c88b10242463a04dc0c907061cfc04d8059116207dc10e409b80ba196c34885df013514c60fb818c8a4f16dc2da8a6484871ad46e7405d819207cc02e80bd111605ec12184518e0a023c0488e5b067a2374404427f9cce0c5411386af133a09fc34e82ae857b032435f89da80bb017422882bd0666191c064868d00b2149a15ec8350192016415e87f50a4f134c1c1918b18362d3a15ec0c9070601640f9865b0e7e22dc19e89670f260bac51e8617057a08b4094922527a219d425c90f3237e29844e985f31ea10af619886530c8e0c5c9e184b907120af44bf44a786d22c32228c44909fa0bac4dc8c1f0b661292080c23523190176080805d094d112627a84fd0cea490a080c101045a07d41998129020603fc2f841f5952e28840fa43a1a1361824883434b869616a43864379867a0e22080c0c903e60ce419881010ca6191c1c18e190dae011c49583792486283427e84d3074250ec45b833d235a10ae7cb83ed23650e86921883e86f30ce470c804701920e0c0f98379287613d425c88b7067a395c1c4c53d148a46f21bcc3391c32011c06483310ca2191c329810106f2030c0a48e570a7e12b21c0c30528d90de61c080cd06f10e060678a5f04c90de61828264865b4c546ae41f58ca20d4c54b40c983ea032484b832d12cd0da679f8ed900590cb60b580c8864717d46e040c98192149c1b48fdd07110b7637b85ab0b62375211ac23507010b5e309859c855309dc3ab40c9819207d622a800483d30dfc50c418d9d7a148446b40c9800a115c1b481e90666063449d80c9044e20a41168a97043e29ec0fa864712d61944117835300b210ac6c341f5936a19443238353268506360f4893b031a1b1400283690666191c4b580c9044e20a41168a97045e087c16b84f7055226ac0fa827d0c2e112416e82550c2107d620c81f48553094c15442d78ca2191c191837908824d0a154c259133212c440288a0831b0da4064821f044e08b40f4893b066620a454b83170542191c4b586510ca6063453d89b505ae230c5c382a9024d06364b5818d024d0aa60bc869d055106360c6832306590636178818c865b09dc3ab869d13560e8417f92150bfa38ac25643238b3e24041a941e9800a115c0f442738aea05e4906861e83d3032419183690fda03fc081832d212e07a4117897f04e50d4e20c8e46865b196c064822f064619f41968369134e0d5412787ed04a60d4c12a879d00ba1142139c16b085609ca0fac5750ba2175c16a81f4885710ac251cb2f0a423592215c5a51b790c8e19183690a621adc5868e57024d0e9e26a8a7286473f741788449000908d619182e90b4a35d411a42e985d236ac2928d9286470bd42d2832285eb0ba46e242739b6235ba112d3490d09065e6be8a271b6a14946cc40c986d20ce4064800500f63862064c77b04ca4874323896b000a0da406484f70dae1012093c05912cd032687c82f1124a487418b86510c8e194c1b48339251e183c02ece571619001609380c9000a01741b4842b02f6216c27181eb04b2095c1788995067211b47ee8bc50f7905ee7538083008e0ce2093c64d0d2a00141b4921d0666096479194528193001402e836902f6049c87c893b13fa096412a8f23019218bc0419017017a1aa449c4127824e05eea16800506d23c8c139817b0671049e0cb800500ba0da432d8fdd24c638c411286470ca2049c023831e832f065c0028369044e0bd42538f23074e0e7434e92f5136a02845294197800a065c12c8049105201741b4855f0666194c3238a970a6e15cc4da84a30b3212b2251c1770946166679f853e8ae7) (q (ReplayFast.packedGroup 6 0x1f42a3804d045e08b4042805707a9021602e836d009a08b4352895f009a08bc03e854700ba01dc1b68203065208b410f832f0192031402c88b1070610940638479010a03ac12a8ea71e7e2a3c2ce85ef03ba043c0c582750a422c9c59a8ac9156a2a1c2b0833684eb14a4581904103723fb20eec3a302e6143c46e8523166a2c9c5648ab5150e2ce459e856104d23c6a042c0c900ba0db403e854700ee031421e845d077a0212063c05903fd031602c80c5018e14fa026c07d0a8e017403b80590d4a45cc026842103ba38bc02bcf3f03fd013603e854700ee016402b804d03bb0cd43298317292e07fa026c05700ba1a9403e8547019201dc02c88b106da0e0c0268e510859013619586a50a8e0db434c865b009a04944af404d83ba013421641dd999a09f409480fd0206057c19181dc80af01dc02b8335087a191c328934280af017402b809500fa151c03b80590656011c41a812303fe3cfc01682490a01015e04a807d0a8e01dc02c8275066a109402b8a97082e07fa13ac09500ba032403e854700ee01641b6832b04ea048c092857103fe3cfc0168249041e406c12d4275887a1a948b9805911620e0c4d6841f04ee50ec13a4277821a3a7213ac09b02bf057c2ab81f680ef01741b6856f0fbe01dc116835307aa09d4064804304ed0ef612680ce84eb03241c1807d0a8e1f7c506804307d6461a104c3f707d23e4a04fc57f0aae3c5203bc7df0192017403e85470ade1a9470a836d0d32196c10483350ca6191c18a83170f6607d420d8e8b00ee01e4210809e80ef2834021807704ea093413b804b04ca47b404d81491cb509de1c1918484eb010c2b78545070609d4213804b04b64ffc8f6814911ba0ef213ac0430ade38542dd858b0706027c8a08e510b4609dc16a922a80ef2834021856f1c2a0e0c1df809f1ca201dc304890104ae174c2f78275278612cc1f591b284eb12bc2ab88dd0a56430413a4609a4560cc412e452b964e0f045814275a2e22a22104c0c900ba01f42b786a51c2a0db41a98209024604940168275152908262b78835041209342cc8264841320d4104852a8b47157c345915e832315bc0c88eab0bad14ae2cc883504b50c8e2ca8af880fb017434f807d045e0c8c4ce84a50a5626e205ec61701790c8e19181268aeb0e8c4bf432380ba01f4194822d045e0db434c865b064612e65a883d50c860d4a191c95302f3401c586407d80ba01f419180c902f10c8e02c869f133a259a03ec05d06da1a9403e83350cb6191c32986510d3217fc3d9431f963a47bc132409f882a015c04f80cf27fe099203ec0c90aea01f40bcc0430706185c191407d863e017435291db01920db425c8123024a0ea40bc8e5100fa168c1a9802d264e38ba0bcc05d0aea0324352836d063e12e4092812302f2476c1d485cd88a2096a25cc1f3287613d425c8e5706f220d445b437987060de2228d3ff0b310c7e2ba805d06560db434c869f0d4a032432d85cd05d619d497389f5135a333422885790caa0c7c23984d088a320d46668e570c1211444bb46098d4a476c3278acf0552013406085a28b9b049c7b085cc8c03030c5b685ff88362c320bcc8f302f117362ba893882f31a9432e817905b21d5a2bac0c900ba1a7c4ce85750706447c27985c98086462a2d1c6a5233515d6064805d0d3e2674352832b07060db434c8043024e19e432d917313ea03242ba84d3024a113413a82490b32096c728807d158210b22ccc0f10609134e269918a8aeb19e427e817d0b46246c1324573810603a48b84273875209cc049817884134ffc12d40c3819a030c3ab83050412096a2b5c5b30b5229aa2afd15f22360a1c801441d8662445c12e4381883a0cc41c082d904b50ef67c190e520fe51247fc42e98706291c1de8383231622c438682e90b623b1c60c45478d6a267229fc61d01260e0c4d9888d121a26ec4db88b11ce9120e8db83f31f350c8e8c782430a3a120c8f883230cd914a66b58529190902a60548cf28487090c8f291fc815302a45af45278b1e16348a144f1845e24aa26ac57506a728841a944ad89ee0d22225cb6d019a0aa220ec0c10186187a139c617075217342e480c504e50cc6167830485d30ba440c42f58cd61ab478187fc85d329e41bd8bfd18c1090e6b891c71ad9089e17482f4810b167449f826280bb01741988227095a021426a84ef04850286278868c810b0174256854700ba12b419885271cce193432d8a0b0bda194420e808508962db2042c05d0662089c733864d13b612b404285ff10360284309419789e6447c29e819723790cc602e8527066212b473885468087010c290853e8a8f01642ac4331895a107442683310bfe087c2a3455983fe3cfc4a585fe8a9f51d46b7453f903e4f6c1ba837717f5064e0408fd703260982293c05d095a13565868f3f1db217fa256c22d1d690ce604084f1271e3d540778a1c86670994416826086631a4419c8331024a194c32386510665129e2ef8e470a9e1742199c65b083a1e9a16ec6010b6219820bdca7328e629b202ec17b08aa01720e9c2dd03a5057e0af918a83bb29c45098a7313c639d453b417b83ba08b410f817b06660c5c253417b83ba05ec02e938f045a04a45788103074d116660f84a50b4a0ac2080c53d02010e9e4bf8b0c869312c48c5417b80ba115c0bd41df935e) (ReplayFast.packedGroup 6 0x5ec7148185182e2c740a183a9055105ee064805d0d4a478c0268043029a0e0c0f9918b02f622dc15e827e82f74fe40bd864f0be105ee9fc805d009a027c05e83290d32196c0a484770caa128445a414d80520174026809f01920db434c814d09ee020405e832902a305440c08b1d23de18620a8c67f0cb60544327857516190546a208654829b00a402e86a523c6013404f8403018d015e02b8334818f032401484e7010a0e0c061801b1e8e2c32061c2dd02f502f602e836d0d4a0324104409f819200a41c180bd0086027c06180810691030e026809f0cfe02f402e832f06560db434c86a50192196c06181f3199a50ec258815f116e0de4327810d12fd027e05e809f08da456402e8029013e0204666807f01920db4352804d065e1074054409f819201741b686a5009a02f4197809f002e04940af864f0c86385a04fc0bd00ba0cbc195804d0d4a0db406480c7024603142bb809e818f3334094815f01fa040c8a640bd80ba0cbc195804d019200a4352836d0d32196c05e84f70cfe0204061c123024a03140158577018619545b6841b08f90316139815e817b139c6668403066502a603b85d312020972042c3cf067901f62bb8272809b049c026802900ba1a94064838306da196c03e8085043e08b4194844d017a020405440bd805201f420240a989621722042ce15066a0214202407d8ade01743528e15005203241b686990cb601f410f822d0652113427b80810152098c48085d30b2a11e458640a98ade1a94228407d80ba1a9470a804d005203241b68335062e01f4042c07b03e901f62b7831f04ca11940a8818109ed0136093805d065e0cac01486a523c60db434c80c90cb638542b782c9009a1014040807f08da07cc03b807b173612c41744077a7fe0c12026c05d06da0cbc0648029065615bc16486a51c2a1a6432d804d00f602045cd84f6809b15bc70a80c90cb60994130846527fa13dc2e985d7024604942cb8047877200b2014c0c900ba0e0c02680290de6011c03b80bd010a0bac1b686990cb601f419a822d097101f61b686990d4a196c32986470ca2083203bc0470192017401486f3009a0db4506822f018a016469580631a4a2da46148c770ac60722023c0c900ba00a4379804d00fa0e0c1b6869f0d4a01dc023832f043e08b4063922f0c86053430b820300c602a48d7905b090a46fa0a6c2a9018202948038822818f0d1c379838309de02f40638ea70d12030432182a8818f2b4c379838300364fe40a68ba70212143c411404780520324379804d070602f402e80770d3e011c8f9409f81862db406381dc808f01f403b83470192017401486f3009a0e0c1b686a509de027c728814f008e0cd43288315055232ec14f88dd1632271a023ce511022011c2b9409f80fa01dc2778029009a01741b686a50192027c104c3350ca20c540afc2a927fe09da04fce57104501de0148a0d045e24ac02c86148053013403e80c900ba1a7c03b832f045e08b449c809f07aa3cfc01491f3068e010c1c184ef029a02e41a5409f80ba013403b822f12721a7c8f9804d00ee08bc03e893909de14e4064805d009a01dc117809f127201f4277836d068e010c116838312a61534104815f0ad62392104c6a527f20534084850f005249ca04fc05d00ee08bc026869f1272027c8f9418d86460824215409f80ee0134117807d127213bc29c80c900ba0e0c03b836d009a196c34c822f045a0ca425c807d065e24e41a380430a9a13bc2578953013e057c1168953200e063204fc04307064fe40a68109013e143c474918705120f2203bc05d0d3e01dc10588830669083621087b2841701f403b820b05d6017434f8e2f135a13bc8f9408585d60db4042420b80fa01dc1a382eb009a032402e836d0d321a7c32d820d04860cd43298647245e082c27782750aae394419a8317029a010c1c18245163212f2122cb19048909d61218335062e01f403b834700ba1a7c323922f09de0534064804d05d6010c10683830ca6196c34c801b0a9a3dbc287818c848701dc02e869f04ea032402e804d00ee0bac03e8043041a0e0c34f827d0aae0434385922f0c8a143c191824311d10c8e8d58f9107e246b2121c61704120f0412191be84fb013403e8077068e032402e836d07060bac021820d0d3e0c8c917855b0c8a043421f8f550a86144c212943b03ee12f4666943b04fa07dc1224323809a01f403b84ef199a0cca106c07d00ee0d1c175804d019201741c1836d0d3e1a9410683350c8e194418a8317008648bc15484ef01824ffc0a581ef053e09dc72888dd066e0e04191918487032c644e7433796322752191c3c10b4a2bf213bc381099a096a106c07d00ee0134064805d06da1a7c352832b041a09d650a91f2841b09d413b85d512024ef41064277870211042bb8b6c84eb0e0c1a38043018e07743278643245e15342ab84ef021a38242878530848b27843ec855e83bb174c48085cc818f172c063838080ef0134064838300ee14dc062cf610189031e4668935048a083a062c04d00ba0db402b8335010b13547174077809a032402e83830d4a01dc02c8617024222c48d789390b0e194419a91b707da0fa47cd8a15237d01de02684f11271015e02e836d0d4a03243288315055203049ff841d099a0972026c07d00ba1a942a3804d10f62832026c07700b2))))) (q (q (q (ReplayFast.packedGroup 6 0xb4175865b005227241898677018a02f44fd80a102464ac4346869502fa27d461e8046817b00a405e802d03260382062c02d018a00a2070c4f5287d031633b84e5248d02f601481970059015e1ea941a805b00b406880fa805b00a418980d10cb6015c01680bd043e08bc0a181fe817b02f4014802d0cfa015c32d80e301de1a9434c824b018a26b407086ff02a2014c26840e1805a02f4014867d01de092c0688313019207fc77383851c6a03f440a40c582be00a2016c0d100ae02f4016822f045a0cbc0ff855909460cb40628f94805b0344016817a818b03140e5402d805202f4068805713920c4c06485bd03923cfc0708123024a040c4a5802c8207091c2b68139041e096c93e818c81c312cc27c8838818b04a40ea91c528c2148c20384a30a424c6c59a40bd80520344707822f02f501f64d680e10251015e2ef80c90052272406880bd00ae048c092807d1e1a06041a98a8f0206166412e40bd80522724707821f039202f420d84a70c9e190c7b680c482f7128c0ee852102f62ce20eecd5d039716946b741c981a207fa023c69d12c6506c02341978cee1ad4344419380520c4c06486772562028434f89a72821064634f900d070a3d1c71a41518626196c6668150831b11b41a7418580520c4c0778355065e269a0c0c24704960aa20bdcb2f0b4a2c9a0bccf6100b1057e064838513bd054651283bb16f5053606489df281e18ba077c31306a2032470792ef01dd050e79f8579144904e680d92ef129e083a070c015028e0382081c24b27fe0972080c41b292d03be1aa846d04b502f6189865b1cae106c19a821f094e193c3218df518de0e8c05e940681a305ac01440c58836087c25389fb0626196c31384790282501c63780bd8eee2342054cf7f239a027e133818b1b4502162908c3880ff148c03cc5ef0fa101761b08d9480af395c0ff4043950e14845ba40298086115c01440438052116c4dc805d005201e49218647013e0cd41b680c5040608b4064869f133a0bac02b92e700861fd4311838300fe394412c825502fe05dc05e806107b20fac8c283d507663cfc06888dd039602a48b391bb201645e421885a080ff017401480792486191c04f8335045a032434f899d05d6015c97380430fea0e0c352808504a601fc1ea8f3f09d218a424180ef0a4e089a077d1b507e63e62062c02900f2490c323809f066a08b410f80c900ba0db434f899d05d6015c02186430fea0e0c34c86a50cb6204c25c829904a2174c4dc89530c5202140bf8177017a0fac8c240bda0aa43bc84690050fae04e204fc0c900ba1a7c03c899d00ae010c01487f507060cbc0be83330f7601fc4dc4079824e032402e836d005202f404f8043141a015c1c186990d3e1a9432d83a100f2087c11683290972506c4a9845f085a106401680c504b2182c31540c5831a13cc0a18477269e043c58e898e80f3196c19a86530c8e194418a831706a610243d9802d082a01e4303825b11e6501412840bd80ae00a4064805d07060cbc02180bd02de05f406283b71ec23e7c76c805922b2065a062c12700ba015c05e836d1ca2049419586990cb612e40bc40bd80ba0cbc35280bd018a031e9938332818b032402e836d0086015c092832b07061a6432d8a0d024e12e403f40bd819201741b68029065e010c02b812502460cac1c186990d4a196c1d0938104c201641248369032e19e44fa941b0b0902a611385a9090e2ca204fc22f1f3e194419a40578052115c02b40858c562f3430c40578052017434f805708b64e0a03fc07f1f220fcc8d5407f87f20fac7c94057819200a422d838308920214269404d8096020a014c02908aa0174014807f010202a4026836d0d4a0ce40938057065e087c116809f017a06141d1814302120e9a05ec0c900ba0db4014807f04660ce4054808100ae0ca41978699018e054202bc0c900ba0db4054802900fe020419c8127009a1a9402b80530246031403e8600815300a403f8081019201741b680a909da118c0c9832f030a1c1450c824d04c60cc42ce40a980ba1a7c4ce812700ba1a941b680a90bfe0642054c029019201fc02e836d032603c47eb409f957e01f4225407f813e017434f807f05d602f203fc12701de03241c187df010a01fc8c581df12cd01fe03f80290fbe03bc0268401018e13da03fc0c900ba03bc0148085009a0e0c1978ccd1cae04040a6807f09620e2203fc029009a03bc02e832f199a05340298129020603f4195836d0d4a03240af807f22b202a20afd14d02bd053620083328203017401487df009a014c72b812901fa0cbc19580c906da03bc04281f307061a940fb807f080202a48ac810081df049c02e80ef01920e0c352865b029a087c1168329089a12b20a6c0c900ba0134077814d0ade1a9470a802907060cd43298647209a0f1a0a6c56f0d4a38541c186990cb60cac0298ccd173612b2077c0c900850136014805d0d3e1a948f1804d0f8202f64ce8458815303240548335199a1072026c04d013f1154014404d81920e0c0268537009a00a402e86a523c603241b6809f029a02f47288081010a07cc1c180ef07462c6417b827e81df07cc46e918b03be411c8c28485160502f60a6809f019200a41c18043017a0d247148185182e26c458e80ef1c5502f6026809f017a08b410f814d005201741b686a50192) (ReplayFast.packedGroup 6 0x4c7c5c282b104d2093c08981470c3a08a4340403b894a00ec02b865104163a6202bcb0d0d26061c2f48f73041a0ac42fa8667264e00a40eb8e5f1ed219dca4d883d24263ff410882df05ca3d840a380570e2d076e01481d6830f1a7c0b581868343068428e8521160d068644a8af4830f4ac44b341819062288c57081191765043e5898cbb0e8238ac0874127845651743218f610d12049a0a0c1db1ea104e6458818d0e1903b68fa8bc081cb07745f540d1861a2e92066c0cd04ae0e62066c58d1f1d03262dd840e817b13fc29e4095a32e1ccc9d78029012a0ed40014095812a17749934095812a008c84b821f25ca17742b4822d03020aa40a0837f019a4ffc0688c67073a03240d08abf12fe02f204ac5dd0ad2089c5fa80e525ca0aa2011c00100460dfc54a40238d7a2f5414a80ed0046211c5a986a505e200044918ac11889008e01480030046008404a814b280e129a076c67d030e03b44c8826e81db1af442680ed02720e7c20a82ee8273061c09c884d01da2f541cd81eb049611549dc41eb882a38aa0c3c84d01da2f541ce82f1158104e60a281eb09c624640c340ed8cfa0d1c35e829517aa116c07686530c7e194418c81390bba26ac17893fd0bb227cc309893881db1af414a845b0cfa0d4448080ed0496093c1a38a19127107de0fb8b448483486493b42338cd60d049e9923a845f09a444e9276840f2b8c2908ce6840b1e1c3b18775119507d6363806e83db081418e410b8caa081c0858abe83c30184046843125c5076e0f081db10c233520f4c16b031902f6499911f017902160428ab48143177c05041c981da033475541958d7a1de20bdc7072532124c21b88570fa505b67a588a502da342c0b18f4082db22941528f36827f076476540e78cee3a1a05ecd550545013e220861e8007000c05e845508ae425c0b584f7096208bc02740bd82d6425c27c84b3025627e4827404f8e6620e2001c12b009e000c0f480bc80f729441cc404f827e039c05e86bd0006425c1c5829500f6090c1a78cd9009e05b203dc07b0d7a0a541a7814b004e07d209fc003017a039c0f4909707160d3c66c813f02f6090c0b6c33b2076411c80f83a5207d04fe35e829504a5039e05e80030496286205ed09700a305ac4b3404f8e3a4ff2001c04f0492091435e800306fe425c27c8638809f09cc12286bd0006092484b804f072a08cc442404f8d7a39b433d81c9049e096c108823721760054028814b0342396c47189d71da6270c4ec8d9f137d000e139824f0492091484b838b03da0e5c00180df01ce3c8c0418015034213e425980bc800709241bf824503da033c1cb82730cf60724127858b212e0e2c12d804f050208cc09f92ed12fa26642598f8b22ea000c89d413f99b205b40a58109287212cc85f904f048206c40ca813e809f013c11b801500a2068427c84b31d82090213ac45b127109ce124837f212e23dc49c4249949209145ea909704e6020c00a814b04920d3a139c245212e09cc180893884e71af414a8bd50492094e1a7825b0296009c00a82368493092c06784531271091e89b84372279090689d837f07160cec1cb9175056e09046fb8755048e037c07387e2848f44ec8ba82b71f16096c06d82e705023aac85d910a848b425c27d93530256413c121c16b13f108ce84b84f8845f196433d908f049e159c8628f1f188108b60c0876b0551087e972821e844f178c9938f610b024fac55f8e4c843f178c9938301118a110410f8621206a4fbc125946901924ee2027c04f2051087e2b487f0841f15a4517420d8cee1622024c04902ee2c42104cb2904122fb2105c3cb07a62a4a104c11f1abd080e59a811f1ad507de5ba811f150d051e0a388ad16dd07d611b825c83cf14d42098e9483bf1a4c12781df19b225fc33b86570c9e194c62041df849e4bb41a7925b022507765fb85a517e1075612792ec8397014411b41478a3a29fa072c319182100961278f2115f22a4c01280e480af0b4c1688350804b051c97640138026009402b41c9804e0c6412393f083270354702417b9d5a0982054c0a9145e1dd42f7817a80ff487c03f8e62831b06342d884a508ae16d44dc4191a0422cfa0c6c5b50af611543694189861612520c2d1d30ebe09c20bdc803243d057e2ed8f2482a3176c49b414d979248cc61940cd8bba03320a1c48b0cc504e634887b2825f178452740cd819a166a092c1bd1225048e3b78ca48207137c76d40fb8d7a138c95740ef827e2732071c12f031103869e8854a81a3096c064c7a9073903161a291ca817b3b043f140a1883628bc5b684471d2901f637d8e22808f106c72c402d9c9a0162014c02d008e19e406480290626093c1a8888b005a0c4c0648679049e0d4491e86a901dd011e0168047133a19cc51e869f00520c4c12792ed248e03f40b893f0808f00b4064865b00520c4c33d824f06a248f40e4804713f6325c077888b043e11e446940478392032401680290cf60c4c127835125da48f41b880d11392196c62093f10dfa336444d864f0aba15bc01080150d4a1a7c289850f19224bbc2038523014a07bc39a8f9500fa011c670407d8d6217cc0f34047971e37b45388b3505ca1e5a016c0470052053401680290626031402380c9045a01f2016c02d018a00a418980470cea061412580c9068e038c0c88b0c808f)) (q (ReplayFast.packedGroup 6 0x44ca086c421226903fe06e82fc81fb24f49c38c4280cf122c249803d19b241e2029c1270882294a01ec48d0926061c89d400b801644da008c0371239002e01e8fe7001603f483c400b804a014c89d800b226a0fa4248801100c71154103401180a604cc093803d1fce49b42f680251d3e3a84255801123cd00f6029913b001644d41f480250a8a032c22a803d20f2124410384ab0a66154c45d90df00ce42a201ec02508aa002c04b845b00a644ec89a83e9019611b401e8f65227210b406984310bbe10bc2c5806280cf019c39d403d80a644ec005913507d20094065846d1eca3cac36e9299127a44f42a990df01fe00f2005c053227600942a280cb226e10a47f38421227204a40058f651e560584371848d0e5644f42a990df0e760432005c129226e108489c843108523f9c029913b004a151406583ff02c63c8c83c90df0922035400582070352086c0d14129a26e014c080c3ef2275014e89b8025142a153489e8101226a014c0b890790926056a029c4291fce014c012854d227a155c86f80cb15e204a421090a9238a44e40d4850913990406012855721be153489e8a151eca0364123913701960fb401b806f0dba4a640bd8e1320f2122c080400b837e35fc248800b0e4900f601e80cb07ee05f679580d30fe503f607e802910f905be15980ce80174a6438383dd001604ea0b2c17d2851056e7b280cb08523f9c210913907e6056a031c0630c2e44fa0b1c16f017105861f8815b80ea3caa065c0cb21be06940ad8f652276059481d8161024e054c0b181ee82c311540b041a58196437c0a9812725c1058e002812a800700a4001814e82b7032c86f8153024e4b840ad913b02a602e489a812702c640ec0ac9079034a020c00a814b02920d1c89d8485226e0fa40b58cf4834b44ec0a980b9226a058c81d848502b6032c86f8553227a151409383e708c244dc00083ab091a24f43c887950f1a1eac31a84d900b2169c2d882d71ac5058e0ad815308aa20d20adc15302b6032c86f913b02b247fc83c415b82b640ea0b0c0cb21be049c0a981f082bb21fc89b40cb81963d940b0907902ba055489d8a15207505860658f6502a6049c0b0903b02c6069489d41d5824e06960d280150806020a0d2c4032076049c0b38ea70052440c98491350afa052c020848b226e091c1d583eb1c2620c41e241678802012c57c8259277105860658f6502a603f40148b1e82b700a409540cb80d2073c0b3913b0196091c89b81612076056c07e80d902a6052c24580291b4244d47f180370dca384a07fc1b301fd043608690a881ff03fc81d41a3917642a2065d0df01963d920d0c3a320f1063e0d190a8831742a44859078830f05dc83c41479eca0fcc89b40ff835242a407f818e824f03c407582628227070c0df913d20f212742a0410182e2226a065c15302b6058424e889b2075027e24e907880af106c2ef837b00ae17bc3e885d50a46099c91d92e9239501e67b0804988360722023c2690be60d7c5c287750c5a200c72e403586160dd433385f90ac63ac45c287fb0ede1f6c0658469130500960128047183e06344b380490bde027c2528079006a051a03cc025008e307c0c68967013e12942f28b0d0d26395402485ef1ee606940808f6906ee01e403f8aff17c60b7c1c787810ede25d4a4d4101813e12942f292950091027e02485ef1ee62c342fa85f3056202fc57f4049961a1a4c0128047183e06344b380491ed206947b9809f15fe23bc0a3949b0cd60dec5d74049808e307c04f8aff0ac23dcc01281a5243e1fec3fe80790ede051c080836d0022075ca4d81a106124e64a01818b009104067b98025034a487c03c81470cd6011c60f809f15fe0ddc82982670052075c3068ffd04220b7c38b409f804a3dcc58681a500ae526a03cc7fb0eba011c60f8025034a4ab40ed40578cd60dec35687fb0ede472c04f9274808f00940d28f730cd62c343498057008e259c477814729360dec03c86ad0ff61dbc8e5927512ea099c0c58da315fd01e602b8b0d1ee617bc1078aff0be6231425240479ee600940d2804706f6526a023c057161a1a4c03c84a50d763be40bc804700b101e601281a51ee619ac586810124763974356852300f22bfa080c025034a1fec3ae802903ae02a681080a3842205e202bcf73004a06945868f6900ae259c02c85690152526a02bcf6900ae1a7c014812706dd015e01281a50052075c7b98b0d0d261cbc2528057056217d4306821119be16b44dc40578bd23dcc01281a5128645cc0a3821100a30b9498e4049804a06943388b0d08d218c423784711bea144c57f84070b7e1f243e692270ed21e1c3ba8025034a0c2458684ff06d63da4a4d837320423dfc91990a100be0e4410b8213256609ea01dc393122a2052012cb0d0d26061c012872f00a10096028803b183e129484b80571ee62c3476c90971ed250fc01481d70cee526c79f80250422169464382b105be075412785071e8e01240ef40259ee6425c41e949b1ed200a40eb8b0d0146032c652818b04ce368c57f85f304d200940a340a38eea1dbc401878127960e3c15882df1f9900967b98b0d1db219dc344869d212e3da40c382af0e2e028c16f8ffd0cce19a415881a1271e353c01240579ee62c3476c84a50ca60c1c18d88d90202526c41e949715fe101c20985f30ac2) (q (ReplayFast.packedGroup 6 0x81c0a583e902ee44ea007c05320f201b48978259220602d4056805b226a025c0e180832272002c81d80cb024e024c89482bf058207f4899913f001e1e3c48d872b0122023c2a28fbf03c9024e029907900da44bc02d9135012e002c81d80cb0126248c89f9137016e03f489d89551fce39a437c887e816f002c81d81b313ca3f9a036c12705720ad415d9133225244fc049878e80a702d415980832272016c89a83ad001640ec02080970866070c04680cb01ea50ac64987091dfa01b47b2815b1fce02dc029912e816f07e4041913904b2440c0fe9129052e032413c405385720ad415d91332252014c89f406da41e1b8c0b8405b816e016c06690a900da13fc93d406da26e016c7b2800b2076020c89c806d0dba1e2479640cd9eca002c81d80832272111404b405ba26e02e40bb913b07de016a05ec48d226d016e06680bd227603fc8548091016e016c4818f6480b7020c89c80970866070c005903b0196049c02d803301b201bc36e86e325321e24494872b056607940678441227e44dc1d7891f288a14942fd841081ff02f489d8097010644e4005903b019603dc284896d04f63d9438d80b9256e05dc83c87d3226d02f606680970386032c2a480ff03ca035405e40ff8e4e1bac214800b026640ea066c00b207606cc05e4097810644e404b8431226d0296005903b227612140e780cb20f2060c07a80df12823f9a04bc09722760494066913f020a44cc0e08097227644f40419139011a002c81d8127014a3d9401980d902ba044a052c0cd227e0414899913d024e03fc08680a502bb007415f410d80c244da07fc0d501ba3f9c897808f1245029689e80cd227e111c08291330382020c89c808d024e4c04962879b0dd61d6439280ff1fce023c02280a50502033c16786f5225d03fe0e0800b2076032c0d9866f01fe078c140912f071624fa066c1052266070404b913b010644e4046800b2076032c2f782c7021a3f9c01c80d503660574089913700c20ebc359873d019a1c9407f912e8227016c089415d812e44ec092c3ef226d044e938891c821b04342149134821b025c89d83f5012e44ec086878b25320572086c08322720eb4005903b090a01041e1401180b60fdc06c92710021041689e8127087e294c89480972276020c89c9137075e00041f78a51146a44fc7ef9131073244bc73f86251cdd02f62148fe6812f025c89b80bd07d644d205ec127012e020c89c913708523f9c05e81a902cd02f61f98f64812f44f4005903b0196025c05e8f650066036403786df0dd610a409940bd824e025c0b38177016f020c89c8429030e3f9a04bc097010644e489b83af086204141ef854d016e036406e912f1236033205bc43f010644e489b8431075e02dc89a854d017a1b7c005903b0082018404680cb024e01bc7b2810d26020acc089808f019d044e093843f0106025c2a68b8b08cd04360de81bf0315041605b8083227244dc1d784310f22153405ecefd010644e405e840c816f44dc0419139001602dc81d409787fa025a05bc48b093a247c05b9078812f020c89c91370862018404680cb024e44d421f84031eca0364217931900020e6436e811302de1e6a041c09721be049404140b7a42250aa04fc1d520f1025e0868083012e05fc21e8557080611249034097820a025c7b280d31eca122c21091350106002c81d80cb226e3f8c0fa86dd25321c1c70980b7048e4fd404f41058842020c093817d1fc6049c0058083084240ec08290a9035a05f47b29135008206920bec17f25c1041621091350106002c81d80cb020a41e407a8443227a44dc12381638fa6124c388879907d6384a094c7d309261c443cc8e12820b04144994083810604362128fe6810744ec005903b0196020c86f81a1227a04348548421226a121447c82c320f1043604190df001640ec0d9810d0e06058a086c7290251020e89d800b2076020c7b280d302fa42a40d68701021905f60418f65019644ec89b83f11e561b8c3d586df0f1a1b7494c840702fa44f4005903b0a1610843689135091612141d581db07c1020e086913722760774041907907d2075a041d13b001640ec065812702e6020c02588252269077689b913b001640ec06583e7084244d424281d720f205cc0ee913d091a24f43c8879525121eac75184dd215205ac9fc41dd82e60d744bd8a4102d601640c68e4d1471075e89b83ab001640ec24280cb0922075c83883e1016e4fd438487110f1a1eb40edc6350b4e13720ebc485007225c43c841a1801640ec01c913b019603540e181b30a9238120becf6501a644e489d8f65001640ec01980cb084a10847f3913507ee01bc0be86dd035a1c1c854894d034101d603a806e835305dc0c341a5819605f20c3c00b2076032c83c81bf1cd2155437487890a2e3cb489b415b801640eca1594850e110496210842502b644d47f386ed0dde1bac04380d5256e1cac092818721510496005903b019603dc39d85170249061e005903b030e142c29d848b093a068ea159078830f44dc0308127227a091c0e1930105662b020b8c00b00da40ea0b1c00b2076069c07b80cb2276310c086415b801640ec21281339cd23f9a094c127158210f4005903b0e361d44094912f14aa0b347054129837a049c5608129227e44dc0de808900c210e4427412981960b3c16d912f01fe) (ReplayFast.packedGroup 6 0x404084810f0a3e0432087c08901162424725892e821b0224045810d1c9624843ea8896821b224c3ea80248213040406a90a1020b013c484410181aa03e4046808b0ee61f2c3a785c710aa04240828521020223b2084d45f1342147c3ea898c820b013c45941018a422544044808b0bd645cc07fc21116a903e6044808d011620dc42c885f0202179c3b987cb0e9e171c428885522e6517c1088b55105d0356046808b01f2147c42c80d5020103e607c80fe8203035c044808b106e392c41d40f9811a022c2e187cd0eea02240808e4b01f220da080c0d901ca035c47389212142108c44b40f9811a022c2e187cb0ffe1f343ba872301b2039404480871c964df401288bd08464e9c44980af03b203e207fc85901fb14844ac40f9823206ea079cdfb0b1e23ea077c08701162d5c9cb87a481af009406b80d881cf148441340e5a522164a06bc97b09d6001427780e5113e205c422811901ae23b2072c97b09d60014290882f12f613bc29088070a42047406b883681b32194290896481af369c85040d59e22170a069c08d010e327c7f440cd8a4225a2065c4df0049026e04d8ad2819338e471d86a6818730fc0a18d9881830304985403d938200f4555811d151502f6083914e816f16942d48aba80f700a45e1401d818600a400e811d00f6153ca3d818d0b56355a05ac5b1094502be5078521138502a691380a8815b17cc1bb937d061219ac3fd88030eba1f1c3ed8787246616fc1d880f9072211fc0da83e281570dec9b040a58cca4dc2051c1c52899027e7d5834c8133028c98e409797ba024e047809182d61852047c1970049011e1bd80468107020c10a82e50526023c0dc8326811f1d743c081b70f49020e10a874d0e5a489c3c2881d064d010610a8561061609a49548b550f7e1d843ad80410e5a1f2c9059061051a17042e28ca501ae06b41638435038e4b3a038c0d3013201c203dc16b28f501d62d585af157501ce02c84a280df0d1c012406d89d625ea033c18110a60f6c4e54063a7f6160a030c6671ff9016e32c8e1e809f116c01240458d72009201ec11b02322e62015c65914ad00869d58024803300ac00c8236803b4efc07240158ff24aa2008c3771ff9003e24f94408017030416794868007000c0089137001e437c0419139001640ec06580150a8a155c2a9913b227a007401081731eca05841f88fe7123e10a43ca91350f563a3a010c00f21be020c89c800b2076032c09381ef029e05249fc821b020e42a4701850901dd007600790df002a049c00e81ef001624ec2ab80e7048640ea00ec00f21be00542ab913b0006004489b8173028a3d941f88062802b000c00790df0022020c89c9137075e002c81d80cb024e47fc0f88f6502ea00cc89d816107e23f9c05784290f1a1b0489a4003a26e122c001913b091a44f41ec9137000644ec246913d001e154c86f40038916003c86f80110016049c4998175004204240838003021d004689b800f21be049c83c8011002a124c248913d227605fc2fe4015802241e40419139226e00f448f804f0e123bf479684ff003a44f428490a9001e437c1f3925f002a3a14080401da26e020c89c83af086241e401e83e5009e1c2477e840f0b763cb427f858b0022049c030801d2252016c5259133031e162c00790df001640ec065835b03323f9c022902905f6185a030d137010644e41d7843120f200f41cc83e480b7003c38590de809f020c89c913720f200f41d7843107ca002c81d80f50196049c3e98b3728ce44f48549133012201ea01ec00b207603d40419139075e10c406581270f221e5477e920f081e04f43e98b3728ce0cec89e90a92266024452887431fbd004683c9137010644e4005903b01963d94019803d028e004448f403d807a3d9483c91370916124c89e83f3226e003c86f80832272032c36884ff08523cb47f3879f0dc23caa01ec00b20763d94019907901ea020c89c91370862003c86f80cb226a3f8c094803d227a122c36884ff1e5a1e7c3708072807b010470980118f2a1e6490786e701564fd2007c00b2076003c7f38e690dd6018489b400f80da0044007805b012e070c0419139001640ec89b804f03c200f495b80671fc500f6007800b2076016c89a8041012e070c04191390196013c0f092dd0dc201bc48f803d1ec9018600780832272025c21981c3011a0184027930080db020c89c805b226a0eb404b800b207642a4284827b0e3e06743be406792aa019c0d1404f8022016c89a80832272025c219800b2076032c06a80d91fce3d944aa907901ea058a008c00f010644e402d9135012e10cc0e1808d001640ec89d80111eca013c854806d09fe01d493d80a480eb020c89c805b226a025c005903b090a0eb406583e709b644da036d13b010644e404b805b226a10cc1d680bd0f5e1e8a027c0f7034e14246bc8de304f5003e007804f1eca44dc01ec09700161234249803d013e44ea029c001019d013e02d913507f2016c89a8097226e032c005903b008202b403786dd0566020c89c8433085e05ec2c5907900da44bc1cc8629009d003e056800b2076016c89a8041010644e4065800f1eca44dc7f18074801f020c89c805b226a0eb404b800b2076032c00783e7080644dc343913a801f014c83c805b226a025c2918083001640ec00780f301ee42a493d91370816)))) (q (q (ReplayFast.packedGroup 6 0x2e4c05b8c728093013c55d403ba12e007e30a8059003e2e4c30a80910319007e048804f00762aec02482e50c2a00a45ee81790422018c401801f192a2f0403f838c80c70e2c3c38763204203b499c40498c2a00a401d8bdd157605e4108822b167e2dac3068625263900ee30a802900760a0403a87e523a600945ee80630bba15a402491730142208a024c2110092492c1c640638ad217740318823145e25cc0558441146e088428a40758ad218542ee806300522f743328685005a05e4993802500ea02a43fe882301574ebc4ab84791c4a12d203ac691175606542108e58807718540148bdd0cca15a4055868500ea51745ac8b650ad2517425785dd275e1964348803b13ba09ac5b08679017a03844ad40ab80522f743f3875d01560844115819081571f948e987e70ede18542ee802917ba2aec8b980ab018a16ac5b240c592561f9c3ae80c5159a09b401040c58ad21f9c3b7836b06ae04bc13391cb122102ae5e08b9f018a02aa07eccd30229022e7e0808b0e1e3fca071c49901c503ee0c688e88043008407d808f199103ee0b58021809e331c07d8cc5004216b465740fb81f233240278cc7004216dc65740f98a8e0092010c0f91992008401293a90c861ec207cc0b100430084664818d1985008607c8021198903e60278cc70b4a330a070c65901c102b65e0837b173d001e00380ac81e7001c64940ef800e318a073c007260d0276003809c81cb001c96240d9800e1b2206bc0070fc103560038b8c8113022477640d399c633944588c6b16ba39d467040cd8a6603ea059ce4126ad02c61e6802c814f465c02c408d9ce20092045cfc10fd60a1c887408986b238e2043c633092d01063358fa480570104003c08d02d602cc48780fd011600ac04391cd0ee2489c046876d019a19943b39433014e001c05880890b4e16c49568c8e8113022c046802b010e47343b880a91349021e043808d0112022c014889116aa08440c68f6111a902ce06980b30112022c015808d0cbe0d8c2f780cd0ff63cd43f38781010e490497593ed05be18942a488df119e176c34140b38112022c015808d0cbe0d8c0668767010e16ec00380b3016250cc079876c81a70094066802b117a1fec90f878108b64ec43128908819b00a4066821101a50336046816b0ede1d7401580890199034e07280ee819b03347bf90a101a9033644990211179021e02c808c8057021c04680d7031a269407c80cd010e00ac01480d90ff6035c046818d12f201642ed815110aa16bc5c98e3308aa17bc634898c819b0334046808703d22682043c0cd01a600a4459808d02d605e446f82110456021c44440d381f2023446280e500b205ac0168151084210a442a943501a503960bc808c819b02340b5818d005603340738978810f021c0458108819b188c046816b031a16dc2d588550052033402c808701163d84108894301ca025c082887681cb02342d58dd710a9033606688ae81ab00a4448402b811a035c0c680e5005200ac4578891112622e42678087011603543b987750e5a200c45f885512861454464886c819b023426785b7005a0f3444c402b8052039406b808d031a00ac04680890116033442a80590b56268448480ff1ec1033604681010cbe490402c856f021a033447e88d50ee21dd4186837b0ed2200c35682710bde4a3c4b7410d811a0224043808b128614541088b55117a21c4082c0a90e9a0a42080c0890116269448780ff0a290396046816b01f20394462808d00b205e40168151286a10a442a841b01a5039604680f9031a115c5c980590b5e176c49b8854805700ac07240ef80521dbc06681e9011903663b78fdb01de428406c40ef8ede23b48508fda81cb041401487e70ede428402784ce81b3146447a402b81f2035c3f3808d031a1dbc01588d5134a23f406ac08901160d9a015c0d501ca00ac01240d5811a06343f3876f0112035406c88d511020d9447e40d98f8e022c9a288550bd2375c00292a70eba1d2c06c80ef10dd0366043808b052103563f380d900521dbc06a40d98fce1dbc06c802910da428443840efa04221b206cc0ef00520362077c7e70ede428407388f50fce1d2c0458087052208443b790a1011a063447e86230ad2145405040e78a32146c42240d9811a06343f3874b010e022c45788c90ad2188c28a889f0a32028445340d782d6023206aca9d21422412066d0a5115d023606a808d019a039c43c408d804a023406c80d70a4239c440b40d781ae023406c8089010e076408c80ef03761c849138eff08b6065c46f40d780520234290889e811b0234419808f01b1023606b883b019a209c080808c82131ce4810410185ca013c42f408d819a209c014882f06120364046808701160a2c108821510a23d8442c828f0e921f142e2855d0ac6160c42a869d1339033606681011096146442241018a3614844a440d581ae03e2066c0d510d2035406640fd805222e206ac0d701aa03e641d8521122d035606a88370a4223b206ac0d501f203f401280890116392c3ba8803279621542b780d9068e0404424866906c617bc90041018112022c725877510060dd406c89f10a4201fc40b93a7118d03f6044808b1c961dd440193cb10aa03542f080d901ca009435a83471302228c33488eb06c503e6027885f0a42257206ac0d501f203f406a80f901ae) (ReplayFast.packedGroup 6 0x5dc32c86a30d36195c350801d08da0322017c58d0945005e00580170102006600980010d421a6c3158018802f004c00086a10d3618ac00586590d46195c7768e4f0806285400b809b0192055473b4013804a115432c86a1001603ac220845b002618ec31b86571272167c16c80ce8017013c005401f8b4a02d200cc6590cae4c1449c400b8016000413240178cae155c00b817509f9005e32b892d0aae1b6c279400b8016000432c86a30d42196c7038ee300aa005c100942f1dca0fcc00383fd0032162c2c68f311dea110416c94350c3605ac00f84271e760ab200fceed1c0e000476780db0c76195c350865b1dd2175c14d8e270062315c25b821d155a038a00ccee500023b3c06d8ee30842007c7648ee8802f0004131400b801600047678e071dea159436e929910fe3b92005c00104c6110432c863b0d42196c10082d9002e42ec14d84250bae002c30d401784020efc00086590d461a6c350865b28f2005c11b85cf039600bc7678e071c4e3ae40648019050a06e4038401780021a8c35089270559002e2c580011d9e381c7728ee9006e1bc2000c0170016000432c863b0c6e195c2cf86291271005e00b80408017005c005804184ae381a005d3050016000400386590cae24e443582f9094616d45bf401f9dc610a471340178002001c00c80010016001c00b865707f60fcc78984f90852054c03e8e2c803301a4023400b8002001c32c865b0502002c00c8259261e011a005c00b003e000400380410852011e0238fa71c21011e1f583f31c19010671683f31be5007e12b801f084a389a00fc6370c76167c00086590cae1a8449c862910d61744039400b80160a040208001000e005c32c863b0c6e195c00f8f0507f20fd47088f1304ae13cc2cf82748083000400383f30002001c1f783eb002e196431d86370cae196c078801f1c1a3a44784825709e605942ab859f1d4a38f473e859103661cc200fc0010f764ff2005c001000e196431d86370cae002c00f83f30f76010412b804b0b3e027c49c8059094618a443540419c020a1c6fe400b8002001c00583eb003f3a4c1438ec280173a441438ebe80030004005844f0049002e00f863b0d420094231846100162ccc03b8058801700942308463003e2ccc31d86370c7e195c350830505560cc403b8ed50016010200fc2f114320bfc1788301002e196431e801f15821b2c28682351de1007e4919304802f007c00b804905e20bfc02380011daa18ec31b904d033e4a3a023c047002d0126180801f802e18ec00f82f306065034029401f803e005c439863b0c6e03c449193e50609007e024801f05da0e1a00fc0490cb2195c00f4049a91e005a023c63b0c6e167a020c351116204847804017802e196432b8041000224e402386570cb20074351869b0d42196c09580c88083009400b80010cb2195c49c80410092196432b89390c6e18fc50c82cd05960d42024c4df091618dc31e8e170111010632b80410946005c32c81d30cce24e426f800105be18ec3508ae908c651bc7468a5523d62ccc2e98de718363ff4069404789ce51bc1774041802e19642618f30802f000402080e9002e18ec32b86a105e63b940018591094601643058ac10ba1010600b86570082128c00185911dc9010600b82f305f218ec35080590c52174c7558260804f138c012401784ae010400b84e7000e381c1f98ee4802f0c0412b82cb0d461a6c350865b1c0e011c1288017004e04b406481491c9e055c1c1833d1dbd011e17c8657060205ac2518ee50b1a24fc77a404185960c0c000946f019d007e09c8ede800f007c003403b8a420082003c0072911007e07c801e800f0d5c01d80070052011a01dc03b000e00a45cf403b800e013c55d85f5117e01043fe880300521da43c3803b27da06ac5484007809e025c488837b0612001c3338abb0bea22fc02087fb0ffa1d743b787c70ed2408493b8ca500be0d041a1803f035e03dc0fe823b038a208c27f80a303361c6c2b183d101b20ec46d94007800e025a023c093172d001e0038b93009e02da003c667009e2aec2fa800705ca0042003c04f157600a402386d9100622fc5cf804f1576011c36c8803117e001c62e4047803e00ec003804715a60124037820680930c2419d86f30fb9011e046801e800f0c2400f804f1576001c4b586430b060844190875b23a622fc488403b803e00a45d580ad173e13241038eef091239c45694007803e001c55d86970d4a1cba003c02900ea001c0238007172e00ec0038bab17824bdc17285ed167d011e2ef8a9c800f011c2f6800716d600ec65e80751856012455d86f32665012635286970e5e007a003c03b0d3a001c02880491819014601d80070bca2aec2ef8cb90be615842f68b59061219ac95687610eb61f2c8e986cd0b7e1aac2348505080e148c2868cb2800f1a5c00f86a5000e1cbc55d40078bda014443a85df16ce15842f98075168e0c2400340758d3a0122031d3cb040a200a028c69d042a0b940288c8717f20126958801e800f4df41bb860d00921fec401821704261d743c38841000d01269be93d31c4100ee352804f1576007c729803b0bd22e4c9a685a51a4100ee024803b008f17a45c9403b807615ec02380750975011e2f680630c4601d405b804680eb394c00f4047861a349c0238b6480c7007c729804f0bd2)) (q (ReplayFast.packedGroup 6 0x1f42b08043000a01840158044800b00a4023802c80030094034845b001a002c2f491730ace014c74c800125b601d41088029007e003c203800500a21484022837b002d00164c28e5d23861fec002806f0eba0104192400f80d217a4012845b001a002c2b3805303ce4d0c3228f6d1d324b6c0148693001e1434a308a95049a4e6c2ce80310aa61534167836f16a601dc05c816c80a7116c03c40478a42016201dc03b008d00fe0298521007d0036006852100b9003e10d8e7b0a26003c28840018a660002005c02508aa002c00340018d2611cc098867900021432028c05300aa0dec024404186160c240284005800a010203ec005065901de002821c80eb00140614043800a010a039c005094501c6002808480df00145d44069800a07fa032c00513f10186002886280bf001469e405d800a2ce202cc00517a101560028c3880a700146b94051800a3022024c0051909011e0028adc808b0014564403f800a2cf2016c005154100660028b0a802f001455a4015800a2c0a006c0051add00264b080058012029c0024009804a00240028059001a0254016845b00a6001c2db829c8013001402c800d012a0024108802d00320122006c005002a116c024816b02f2084400b803f0019006602a924a801b2d6c5a688870c1a02644cd8019271a10ec15d81cd001900fe00b802d009200140bc8211002a197c1eb816b08b615142908adb15662174306809913360064925938d08760aec17181cd091e011200bc017000900560168005009205ac0048211007e302c92584cb002a016201fc051000a05ac004823104420844024802925521d8c3f78059275e017434280470d9e00fc2db865303da040c003405d800a0164016805589960052028c059000a05ac00482110092116c62c90210ec61fbc01692b5002900b6016800508b635c400bc01700b100b6002845b00a2008402c8023001200b421081c880a702c4002405180b2001422d8051002a05ac2db8c3680a3012405487fd243e17bc65584210059002666f8008809702042768502809300a40f48801014e05ac02c856900521d14107873312e60b547558008808f05ac112404581ce146c077400582d6009422a8004808307dc2948ba9023e154410140378bda00da000c001021500fe0008474806f000480740318002479a017c1b1157a0474546402b805608ba004c179000b0634002800911c100160038005005e00c40c68765006e1f9c3ae880b029a48cc3db4037a48222a2018c0fb031a00c401280cd04bd00c6002802f006200dc332818d13161a1410487e71ce61d7407e40378a4603ec23d805880630634470402f800a00bc0c680070b6e2fa2017c005031a001c02c81510b5e2f9a00ec5ad000d006618483770da9005e2db80158e66001a009c5b3000d00461728c86801b037406a400986760634263800906760634460400986760634014801d00b216ec00685db00120b7c0088013002a08e400b85ef03a2183200bc5db008a18aa00ac30905be188c1bb866500320bd403285ef01ba18ac00b86b91311004e19d8059031a0074014800d00120b7c5f3804502bd00461bb82bb056e0bd418480d08013188c1bb85bb0676063433290cd00224ec42f787830fd21da48e78009058a4d5c5f3802f000e4ad45e4400988760ddc33286050f9e4adc6fb87b90b72135c25f8013039a04ec0048311047e4882009c33f06860c3c11f400d86760634014801d06ee01643328015219a00449d887810f061dfc3ae87e90ed2474c8e780130bee00c405281cd001900c654c851b00fe2f62006c3770cca0c2498e923326ae029402f818503f6056401f80f50019004e19d818d0052004a006c00d01e5005619d818d00520ddc3328031006e005431282e5026a2a0c5a1880324661e1c0da8390806f0cec0c68cb0806300a419d818d00260cec02c8281031a00a400e83770b76199400a8625026a1fec3fe88030ede1da43c38ec507222b0c4338ba4805f148c3c187e9239e12bc76b877f23a60cec0c6845500fe0a8200ec0250b5e1154003401986120ddc332806504664d5c2a486d9265d00563ad875d23a61e0462386ac80271c3402c84cf193606240098b810bc20062009cc4f099e336c386865f002a3ff400980b2802b1c3466d84cf1936313c0c48015133e197c02c85bb05c20b8c00b8013026a484c3fd82830245004e11c80590e1a336c2678c9b189e00546e8856f0c0617bc9e280131b161d6c25f87c30901005e17a8065046610ec30281c30f6a039200ac65f00b216ec00b82df05c6007401780bb002a4d5a00ccc4f133e336c02c80190062005e030838f0b1e005a018c65f05be007415a802f05ea0194119843b01ba070c06a402f8472163c12e82112425007665293cd0ee208443b4935904b9006632f85bb1ba215bc00c801d194a09041be87710eea1dbc3b488030f024d5c05286ad24a209c41c882b702b203d421d809c803b16ec13385d30bde484c47f82f48033197c7fe8c870eda433421d81fd0e8d005e3c1876926ad004e2678d8b189e06240c2400b8b5a16dc25140018c7a195c31b800b0026005c257801901024c1400e80190016004c00086a10d3618ac04080170cae017477a86251d9d007624584a906b211b47218e3f274600ba00bc01300021a6c350862b002e3bb4009800b260a) (q (ReplayFast.packedGroup 5 0xa400280131015000e00180248013003401480270021001601487190256002c8164003805600340108029001208640078019005a15140018031003608f40338f87230e00cc933801521ce251c08f8004803700a40068021025624c400d9267002900c60018009001e003400c8021005a00a4841907f00ce499c00a89308007003401080290012214c007802d006a000c2c8800d004200b42a28031210500d606f802911e6095412b808b054e223a018c0df230e3fec9338039002a439c0aa81b3037e064a004c029001a0084095802d0011003e014800d004204ac01680090432003c01e402f80320092006c02f0049002e005800c8003490c000402f8d1e0002016c4eb000100862778000803f1384000401d8cea000200bc00b0609005600581ee800f1a240004005800239c400580010052008c01080052756118400b8007173208f409f8bca800f0004005802300520014230801727560084003802d1475001622d8004800f07649968119101e2fea002c00b0052007c33480210046005c00e8b99047a0ddc09b81d9000a00547f581170a5a14bc3c1877f0e261da48e9816906860cfc90f8007061e0b1406b401d8002008c01480170d6a0074016899d147500b6005802100c602ba00ec00b004600a400b8021265a00ac00e8c348057151c00040178016008400b8bce8047023c000401f8002009435a80192562002c69f8021185a007c996807a803f00047388a3280330d1c0004017947e4cb461b40118016088c00b400b804a0004008800a802f00a40f98141025640b2005c06d0052005c095800980124124825800b1e7203ac02640098012412a007c37b001d005e0008011002e116c0148e5310a60074111401780520444036804b00c900560438992802313bc4bd400f805e02ba006c73700260502003c06b000d002e1f9800680130fac00340058982001a000c04f001a002c03e801f00d2003c4c2803f000200940048693006e00ec002830b017e2e542f7826727aa148c23d400f8016003c004400b809e003400089430015003e01f804f001a17cc01280690d26000401b800500fa00ec1ba800f002a08143e6880327761ab420386690436017a007c02500d21a4c00080370076001401f803500e60dd403e85610616013c00685210b66001c262801908d619a438a87fd1cb90026024852100890006012800108b60032000c005000201f40218215007e01a40128009130a003c290804500ae01c401180110075003e00489850086000403e8005007e01a401280150092015c0388023010600ea004c043000201f4002803f0ac217cc0078521001200ac024400f8002) (ReplayFast.packedGroup 2 0x23001a00540028003000200740a74005801a004c013801f000e032c0028008800f000c00680130936009c065801f003a003c06081490bd2041c008800700161a5402d861880270034009801580420092009c14f0005003e017800d001e000a008c22b0a2a031a007c177029d002e0788016800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34142 : (runProg 6 (evenMask 217) (s34142,get4 s34142 0) p34142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34142 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R (R Z7000 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4803 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,(R Z5424 u93 93),Z1859,Z1859⟩,⟨Z2842,Z5982,Z2842,Z2842⟩⟩,⟨⟨(R u84 Z187 84),Z4231,(R (R Z7249 u28 28) u92 92),(R u84 Z187 84)⟩,⟨Z1076,(R Z4930 u78 78),Z1076,Z1076⟩,⟨(R u46 Z2147 46),(R (R Z5546 u93 93) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3071,Z6328,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4402 u93 93),Z7485,(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R (R Z5018 u78 78) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2297 46),Z5678,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3413,Z6598,Z3413,Z3413⟩⟩,⟨⟨(R Z593 u92 92),Z4640,Z7719,(R Z593 u92 92)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5300,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2607 u116 116),Z5796,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3615,Z6830,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4042,Z7059,(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R Z4837 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5446,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2877 u127 127),Z6052,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4276 u106 106),(R Z7300 u99 99),(R u102 Z289 102)⟩,⟨Z1115,(R Z4950 u78 78),Z1115,Z1115⟩,⟨Z2234,(R Z5578 u93 93),Z2234,Z2234⟩,⟨(R u126 Z3204 126),(R (R Z6412 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z462,Z4443,Z7535,Z462⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5042 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5698,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3454,Z6672,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4683,(R (R Z7756 u28 28) u92 92),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R Z1655 u92 92),(R (R Z5330 u93 93) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5821,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3670,Z6860,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u78 78),Z7109,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z4866 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5480 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2954 121),Z6146,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4320,(R (R Z7361 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,(R Z5610 u106 106),Z2251,Z2251⟩,⟨Z3317,Z6464,Z3317,Z3317⟩⟩,⟨⟨Z522,(R Z4510 u127 127),Z7597,Z522⟩,⟨(R Z1363 u28 28),(R Z5198 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5761 u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3521,Z6749,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z4736 u78 78),Z7795,(R u7 Z713 7)⟩,⟨Z1726,(R Z5362 u127 127),Z1726,Z1726⟩,⟨(R (R Z2741 u54 54) u61 61),Z5843,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3795,Z6920,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4112 u78 78),(R Z7155 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z4888 u127 127),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u104 Z2073 104),(R Z5512 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3020 57),Z6236,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4360,Z7419,(R u71 Z362 71)⟩,⟨Z1184,(R (R Z4992 u78 78) u106 106),Z1184,Z1184⟩,⟨Z2274,Z5648,Z2274,Z2274⟩,⟨Z3353,(R (R Z6536 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z557,(R Z4581 u106 106),(R Z7653 u99 99),Z557⟩,⟨(R (R Z1470 u30 30) u61 61),Z5249,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z5779 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R (R Z6796 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z777,Z4781,Z777,Z777⟩,⟨Z1789,Z5398,Z1789,Z1789⟩,⟨(R u126 Z2807 126),(R Z5862 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3841,(R (R Z6949 u28 28) u92 92),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u78 78),Z7005,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4812 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z5429 u93 93),Z1885,Z1885⟩,⟨Z2852,(R (R Z5992 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4243,(R (R Z7254 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z4936 u78 78) u127 127),Z1088,Z1088⟩,⟨(R Z2160 u58 58),(R Z5553 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6356,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4411 u93 93),Z7503,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5026 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z5684,Z2310,Z2310⟩,⟨Z3424,Z6614,Z3424,Z3424⟩⟩,⟨⟨(R Z598 u92 92),Z4649,(R (R Z7735 u28 28) u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5305,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2612 u116 116),Z5802,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3620,(R (R Z6842 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4056 u78 78),Z7070,(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4843,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5452,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2914 104),(R (R Z6064 u28 28) u92 92),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z303 7),Z4284,(R (R Z7322 u28 28) u92 92),(R u7 Z303 7)⟩,⟨Z1124,(R Z4954 u78 78),Z1124,Z1124⟩,⟨(R Z2239 u99 99),(R Z5584 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3231,(R Z6422 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4452,(R (R Z7568 u28 28) u92 92),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,(R (R Z5046 u78 78) u127 127),Z1319,Z1319⟩,⟨Z2407,Z5702,Z2407,Z2407⟩,⟨Z3471,Z6713,Z3471,Z3471⟩⟩,⟨⟨Z654,Z4696,(R (R Z7767 u28 28) u92 92),Z654⟩,⟨Z1659,(R Z5338 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2669 52),Z5829,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3725,Z6871,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4087 u78 78),(R (R Z7129 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),Z4870,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5488,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u121 Z2958 121),Z6176,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4332 u106 106),Z7367,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z4977 u78 78) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,(R Z5615 u106 106),Z2255,Z2255⟩,⟨Z3321,Z6480,Z3321,Z3321⟩⟩,⟨⟨(R Z540 u79 79),(R Z4559 u106 106),(R Z7615 u99 99),(R Z540 u79 79)⟩,⟨Z1379,(R Z5212 u106 106),Z1379,Z1379⟩,⟨Z2461,(R (R Z5767 u106 106) u127 127),Z2461,Z2461⟩,⟨Z3527,Z6758,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4741 u78 78) u106 106),(R Z7831 u99 99),(R u7 Z720 7)⟩,⟨Z1741,(R Z5376 u106 106),Z1741,Z1741⟩,⟨Z2746,(R Z5849 u127 127),Z2746,Z2746⟩,⟨Z3805,(R Z6925 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4119 u78 78) u127 127),Z7179,Z141⟩,⟨Z1032,(R Z4893 u127 127),Z1032,Z1032⟩,⟨Z2083,(R Z5517 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z6268 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4372 u93 93),(R (R Z7447 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),(R Z4996 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2278,(R Z5664 u106 106),Z2278,Z2278⟩,⟨Z3372,(R (R Z6546 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4587 u106 106) u127 127),Z7659,(R Z571 u28 28)⟩,⟨(R u126 Z1539 126),Z5256,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2538 121),(R Z5783 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z6810,Z3575,Z3575⟩⟩,⟨⟨Z801,Z4786,Z801,Z801⟩,⟨Z1820,Z5405,Z1820,Z1820⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5867 u127 127),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3860,Z6965,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,Z7038,(R u65 Z19 65)⟩,⟨Z864,(R Z4822 u93 93),Z864,Z864⟩,⟨Z1897,Z5434,Z1897,Z1897⟩,⟨Z2858,(R Z6002 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4255,Z7261,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4940 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,(R Z5561 u93 93),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6370,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4420 u93 93) u127 127),Z7513,Z440⟩,⟨(R u57 Z1251 57),(R Z5034 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2345 u110 110),Z5690,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3430,(R Z6632 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z605,Z4660,(R (R (R Z7741 u28 28) u92 92) u99 99),Z605⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5310,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),Z5808,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3644,Z6848,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4060 u78 78),Z7074,(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R Z4848 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1990 7),(R Z5466 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6080,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4296,Z7334,(R u7 Z309 7)⟩,⟨Z1128,(R Z4961 u78 78),Z1128,Z1128⟩,⟨Z2243,Z5589,Z2243,Z2243⟩,⟨(R (R Z3235 u61 61) u64 64),Z6440,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4460,Z7587,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1336 u92 92),(R (R Z5050 u78 78) u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2423,(R Z5706 u127 127),Z2423,Z2423⟩,⟨Z3498,Z6722,Z3498,Z3498⟩⟩,⟨⟨(R u46 Z661 46),Z4712,(R Z7776 u99 99),(R u46 Z661 46)⟩,⟨(R u1 Z1677 1),Z5346,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2677 52),Z5835,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3753,(R (R Z6891 u28 28) u92 92),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4099 u78 78),(R (R Z7134 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z969,Z4876,Z969,Z969⟩,⟨(R u104 Z2062 104),Z5497,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2962 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4344,(R Z7382 u99 99),Z334⟩,⟨(R u71 Z1167 71),(R Z4983 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,Z5632,Z2259,Z2259⟩,⟨Z3326,(R (R Z6496 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z545 u79 79),(R Z4567 u106 106),Z7634,(R Z545 u79 79)⟩,⟨(R Z1389 u92 92),(R Z5223 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u104 Z2488 104),(R Z5771 u106 106),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3545,Z6766,Z3545,Z3545⟩⟩,⟨⟨Z759,(R Z4746 u78 78),Z759,Z759⟩,⟨Z1754,(R Z5380 u106 106),Z1754,Z1754⟩,⟨Z2766,Z5854,Z2766,Z2766⟩,⟨Z3823,Z6934,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4199 u93 93),Z7196,(R Z164 u20 20)⟩,⟨Z1046,Z4899,Z1046,Z1046⟩,⟨(R u57 Z2099 57),(R Z5525 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z6300,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4388 u93 93),Z7455,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1213 84),(R Z5000 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2288,(R Z5668 u106 106),Z2288,Z2288⟩,⟨Z3378,(R (R Z6558 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z576,Z4602,(R (R Z7688 u28 28) u92 92),Z576⟩,⟨Z1553,(R Z5272 u106 106),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R (R Z5787 u106 106) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z6817,Z3593,Z3593⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4791,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1827,Z5410,Z1827,Z1827⟩,⟨Z2826,(R Z5872 u127 127),Z2826,Z2826⟩,⟨Z3866,Z6981,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u106 106),Z7049,(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R Z4828 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1903 102),Z5440,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2873 u127 127),Z6028,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z268,Z4267,Z7296,Z268⟩,⟨Z1107,(R Z4946 u78 78),Z1107,Z1107⟩,⟨Z2213,(R Z5566 u93 93),Z2213,Z2213⟩,⟨(R u126 Z3199 126),Z6400,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z452,(R Z4432 u106 106),(R (R Z7527 u28 28) u92 92),Z452⟩,⟨(R u121 Z1276 121),(R Z5038 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5694,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3443,(R Z6650 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z620,Z4668,(R (R (R Z7750 u28 28) u92 92) u99 99),Z620⟩,⟨Z1641,(R Z5317 u106 106),Z1641,Z1641⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5816 u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3651,Z6853,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4068 u78 78) u93 93),Z7091,(R u1 Z40 1)⟩,⟨Z917,(R Z4862 u106 106),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z5471 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R (R Z6130 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4311 u127 127),(R (R Z7353 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z4966 u78 78) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,Z5594,Z2247,Z2247⟩,⟨(R u126 Z3304 126),(R (R Z6454 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z514,(R Z4476 u106 106),(R (R Z7591 u28 28) u92 92),Z514⟩,⟨(R Z1340 u92 92),(R Z5054 u78 78),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2438,(R Z5756 u106 106),Z2438,Z2438⟩,⟨Z3505,(R (R Z6738 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u46 Z670 46),(R Z4728 u127 127),Z7783,(R u46 Z670 46)⟩,⟨(R u65 Z1703 65),Z5357,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5839,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3763,Z6897,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4107 u78 78),Z7141,Z88⟩,⟨(R u84 Z1008 84),Z4884,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5507 u127 127),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6212,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4350,Z7396,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z4987 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2263,(R Z5637 u127 127),Z2263,Z2263⟩,⟨Z3339,Z6512,Z3339,Z3339⟩⟩,⟨⟨Z550,(R Z4575 u106 106),(R (R Z7646 u28 28) u92 92),Z550⟩,⟨Z1393,Z5235,Z1393,Z1393⟩,⟨(R u104 Z2500 104),(R Z5775 u106 106),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3550,Z6771,Z3550,Z3550⟩⟩,⟨⟨Z770,(R (R Z4750 u78 78) u127 127),Z770,Z770⟩,⟨Z1771,Z5391,Z1771,Z1771⟩,⟨Z2771,Z5858,Z2771,Z2771⟩,⟨Z3833,Z6938,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4215 u106 106),(R (R Z7217 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1072,(R Z4921 u78 78),Z1072,Z1072⟩,⟨(R u121 Z2126 121),(R (R Z5531 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R (R Z6312 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4394 u93 93),(R Z7468 u99 99),(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),(R (R Z5014 u78 78) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2292 u106 106),Z5672,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3386,(R Z6576 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z583,Z4627,Z7702,Z583⟩,⟨Z1563,Z5287,Z1563,Z1563⟩,⟨Z2556,Z5792,Z2556,Z2556⟩,⟨Z3609,Z6823,Z3609,Z3609⟩⟩,⟨⟨Z811,Z4797,Z811,Z811⟩,⟨(R u52 Z1834 52),(R Z5419 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2836,Z5968,Z2836,Z2836⟩,⟨Z3881,(R (R Z6992 u28 28) u92 92),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,Z7001,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4807,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1862 104),(R Z5425 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2843,Z5984,Z2843,Z2843⟩⟩,⟨⟨Z189,Z4236,(R (R (R Z7250 u28 28) u92 92) u99 99),Z189⟩,⟨Z1077,(R Z4931 u78 78),Z1077,Z1077⟩,⟨(R u46 Z2149 46),(R (R Z5548 u93 93) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u52 Z3079 52),Z6340,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4404 u93 93),(R (R Z7491 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R (R Z5019 u78 78) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2299 46),(R Z5679 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3415,Z6600,Z3415,Z3415⟩⟩,⟨⟨(R Z595 u92 92),Z4644,Z7731,(R Z595 u92 92)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5302 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2608 u116 116),Z5797,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3616,(R (R Z6839 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4044,Z7060,(R u65 Z29 65)⟩,⟨Z897,(R Z4839 u106 106),Z897,Z897⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5447,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2878,Z6056,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z292 102),Z4279,Z7303,(R u102 Z292 102)⟩,⟨Z1116,(R (R Z4951 u78 78) u127 127),Z1116,Z1116⟩,⟨(R Z2236 u99 99),(R (R Z5580 u93 93) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3206 126),Z6416,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z469,Z4444,(R Z7546 u99 99),Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5043 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z5699,Z2401,Z2401⟩,⟨Z3458,Z6692,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4688,(R (R Z7758 u28 28) u92 92),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1656,(R Z5332 u93 93),Z1656,Z1656⟩,⟨(R Z2665 u99 99),(R Z5822 u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3708,(R Z6865 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4082 u78 78) u106 106),Z7114,(R u1 Z45 1)⟩,⟨Z943,(R (R Z4867 u106 106) u127 127),Z943,Z943⟩,⟨(R u71 Z2018 71),Z5483,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6166,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4324,(R Z7363 u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R Z4973 u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,(R Z5611 u106 106),Z2252,Z2252⟩,⟨Z3318,(R Z6466 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z523,(R Z4512 u127 127),(R Z7598 u99 99),Z523⟩,⟨(R Z1364 u28 28),Z5202,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5762 u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3522,Z6752,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4737 u78 78) u93 93),(R Z7799 u99 99),(R u7 Z714 7)⟩,⟨(R Z1734 u38 38),(R Z5373 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5844,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3800,(R (R Z6922 u28 28) u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4113 u78 78),Z7159,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4889,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u104 Z2074 104),(R Z5513 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3021 57),Z6244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,Z7430,(R u71 Z363 71)⟩,⟨Z1196,(R Z4993 u78 78),Z1196,Z1196⟩,⟨Z2275,Z5650,Z2275,Z2275⟩,⟨Z3355,(R (R Z6538 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z559,(R Z4582 u106 106),Z7654,Z559⟩,⟨(R (R Z1471 u30 30) u61 61),Z5251,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z5780 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z6806,Z3570,Z3570⟩⟩,⟨⟨Z779,Z4782,Z779,Z779⟩,⟨Z1790,Z5400,Z1790,Z1790⟩,⟨(R u126 Z2809 126),Z5863,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3854,Z6950,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3986,Z7006,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4813 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R (R Z5430 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2854,Z5996,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4244,(R (R Z7256 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4937 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2189,(R Z5556 u93 93),Z2189,Z2189⟩,⟨(R Z3120 u92 92),Z6360,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4412 u93 93),Z7508,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5027 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z5686 u127 127),Z2336,Z2336⟩,⟨Z3425,Z6616,Z3425,Z3425⟩⟩,⟨⟨Z599,Z4650,(R (R Z7737 u28 28) u92 92),Z599⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨Z2613,Z5804,Z2613,Z2613⟩,⟨Z3632,(R (R Z6844 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4057 u78 78),Z7071,(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4844,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5453 u127 127),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2926 u116 116),Z6068,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4286,Z7323,(R u7 Z304 7)⟩,⟨Z1125,(R (R Z4956 u78 78) u106 106),Z1125,Z1125⟩,⟨(R Z2240 u99 99),(R (R Z5585 u93 93) u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6424 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4456,(R Z7571 u99 99),(R (R Z489 u78 78) u106 106)⟩,⟨Z1320,(R Z5047 u78 78),Z1320,Z1320⟩,⟨Z2413,Z5703,Z2413,Z2413⟩,⟨Z3472,Z6715,Z3472,Z3472⟩⟩,⟨⟨(R u46 Z656 46),Z4704,(R Z7769 u99 99),(R u46 Z656 46)⟩,⟨(R u1 Z1663 1),Z5340,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2671 52),(R Z5831 u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3729,Z6878,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4091 u78 78),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z4871,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5492,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u121 Z2959 121),Z6184,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4340,Z7369,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R (R Z5616 u106 106) u127 127),Z2256,Z2256⟩,⟨Z3322,Z6484,Z3322,Z3322⟩⟩,⟨⟨(R Z541 u79 79),(R Z4560 u106 106),Z7622,(R Z541 u79 79)⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨(R u46 Z2467 46),(R Z5768 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3528,Z6760,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z4742 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1744 102),(R Z5377 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2757,Z5850,Z2757,Z2757⟩,⟨Z3806,Z6926,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4120 u78 78) u127 127),Z7184,Z159⟩,⟨Z1034,Z4895,Z1034,Z1034⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4376 u93 93),(R (R Z7449 u28 28) u92 92),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1207 u20 20),(R Z4997 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2285,(R Z5665 u106 106),Z2285,Z2285⟩,⟨Z3373,(R (R Z6548 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4588 u106 106) u127 127),(R Z7672 u99 99),(R Z572 u28 28)⟩,⟨(R u126 Z1541 126),(R Z5257 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z5784 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z6812,Z3579,Z3579⟩⟩,⟨⟨Z803,Z4787,Z803,Z803⟩,⟨(R u52 Z1821 52),Z5406,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2816 126),(R Z5868 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,(R (R Z6972 u28 28) u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4004,(R (R Z7043 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z873,(R Z4824 u93 93),Z873,Z873⟩,⟨(R u102 Z1899 102),Z5435,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2863,(R Z6004 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4259 u93 93),Z7279,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4942 u78 78) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2207,(R Z5562 u93 93),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6374 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z441,Z4422,Z7518,Z441⟩,⟨(R u121 Z1265 121),(R (R Z5035 u78 78) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2346 u110 110),Z5691,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3434,(R Z6638 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z606,Z4662,(R (R Z7742 u28 28) u92 92),Z606⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5311 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z5810 u127 127),Z2632,Z2632⟩,⟨Z3645,(R Z6849 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4063 u78 78),(R Z7075 u99 99),(R u1 Z37 1)⟩,⟨Z908,(R Z4859 u106 106),Z908,Z908⟩,⟨(R u7 Z1992 7),(R Z5467 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6092,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4303,Z7339,(R u7 Z310 7)⟩,⟨Z1129,(R Z4963 u78 78),Z1129,Z1129⟩,⟨Z2244,Z5590,Z2244,Z2244⟩,⟨(R u126 Z3301 126),Z6446,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z493,Z4464,(R (R Z7588 u28 28) u92 92),Z493⟩,⟨(R Z1337 u92 92),(R Z5051 u78 78),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2428,(R Z5707 u127 127),Z2428,Z2428⟩,⟨Z3500,Z6731,Z3500,Z3500⟩⟩,⟨⟨Z663,Z4716,(R Z7778 u99 99),Z663⟩,⟨(R u65 Z1692 65),(R Z5353 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2678 52),(R Z5836 u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3754,Z6892,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4100 u78 78),(R (R Z7136 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z4879,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2064 104),(R Z5498 u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2963 121),Z6200,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4345,Z7384,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z4984 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,Z5634,Z2260,Z2260⟩,⟨Z3328,Z6500,Z3328,Z3328⟩⟩,⟨⟨Z546,(R Z4568 u106 106),Z7639,Z546⟩,⟨(R Z1390 u92 92),(R Z5227 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u104 Z2489 104),(R Z5772 u106 106),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,Z6767,Z3546,Z3546⟩⟩,⟨⟨Z761,(R Z4747 u78 78),Z761,Z761⟩,⟨(R u102 Z1757 102),(R (R Z5381 u106 106) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2767,Z5855,Z2767,Z2767⟩,⟨Z3824,Z6935,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4200 u93 93),Z7198,(R Z165 u20 20)⟩,⟨Z1049,Z4901,Z1049,Z1049⟩,⟨(R u121 Z2121 121),(R Z5527 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z6304,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4390 u93 93),Z7457,Z387⟩,⟨(R u84 Z1215 84),(R (R Z5001 u78 78) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2289 u106 106),(R Z5669 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3382,(R (R Z6560 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z577,Z4616,(R (R Z7691 u28 28) u92 92),Z577⟩,⟨Z1554,(R Z5274 u106 106),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R (R Z5788 u106 106) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R (R Z6819 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4793,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u52 Z1828 52),(R Z5411 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2827,Z5954,Z2827,Z2827⟩,⟨Z3868,(R (R Z6982 u28 28) u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,Z7055,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4832,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1905 102),Z5441,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2874,Z6040,Z2874,Z2874⟩⟩,⟨⟨(R Z269 u38 38),Z4268,(R (R Z7297 u28 28) u92 92),(R Z269 u38 38)⟩,⟨Z1108,(R Z4947 u78 78),Z1108,Z1108⟩,⟨Z2219,(R Z5574 u93 93),Z2219,Z2219⟩,⟨(R u126 Z3200 126),Z6404,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,Z4436,Z7531,Z453⟩,⟨(R u121 Z1277 121),(R Z5039 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5695,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3445,(R Z6652 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z4670 u127 127),(R (R (R Z7751 u28 28) u92 92) u99 99),Z621⟩,⟨Z1646,Z5319,Z1646,Z1646⟩,⟨(R Z2661 u116 116),Z5817,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3661,Z6855,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4071 u78 78),(R (R Z7097 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z935,(R Z4863 u106 106),Z935,Z935⟩,⟨(R u7 Z1997 7),(R (R Z5472 u106 106) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R (R Z6132 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4312 u127 127),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z4967 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,Z5596,Z2248,Z2248⟩,⟨(R u126 Z3305 126),(R (R Z6456 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z515,Z4484,(R (R Z7593 u28 28) u92 92),Z515⟩,⟨Z1341,(R (R Z5055 u78 78) u127 127),Z1341,Z1341⟩,⟨(R Z2449 u79 79),(R Z5758 u106 106),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3506,(R Z6741 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z673 u30 30),(R Z4732 u127 127),Z7784,(R Z673 u30 30)⟩,⟨(R u65 Z1704 65),Z5358,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z5840,Z2719,Z2719⟩,⟨Z3776,Z6901,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4108 u78 78),Z7144,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4885,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5508 u127 127),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6220,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4352,Z7405,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z4988 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2264,Z5640,Z2264,Z2264⟩,⟨Z3341,Z6524,Z3341,Z3341⟩⟩,⟨⟨Z551,(R Z4576 u106 106),(R (R Z7648 u28 28) u92 92),Z551⟩,⟨Z1461,Z5244,Z1461,Z1461⟩,⟨(R Z2503 u110 110),(R Z5776 u106 106),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3563,Z6776,Z3563,Z3563⟩⟩,⟨⟨Z771,Z4768,Z771,Z771⟩,⟨Z1773,Z5395,Z1773,Z1773⟩,⟨(R u126 Z2800 126),(R Z5859 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3835,(R Z6939 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4216 u106 106),Z7234,(R u84 Z183 84)⟩,⟨(R Z1073 u93 93),(R (R Z4923 u78 78) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2128 121),(R (R Z5543 u93 93) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6316,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4396 u93 93),(R Z7470 u99 99),(R u1 Z398 1)⟩,⟨Z1223,(R (R Z5015 u78 78) u106 106),Z1223,Z1223⟩,⟨Z2293,Z5673,Z2293,Z2293⟩,⟨Z3388,Z6580,Z3388,Z3388⟩⟩,⟨⟨Z585,Z4630,Z7708,Z585⟩,⟨Z1566,(R Z5291 u127 127),Z1566,Z1566⟩,⟨Z2560,Z5793,Z2560,Z2560⟩,⟨Z3610,Z6826,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R Z4798 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1838 52),(R (R Z5421 u93 93) u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2838,Z5972,Z2838,Z2838⟩,⟨Z3882,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3974 u78 78),(R Z7002 u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4808,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5426 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2848,Z5988,Z2848,Z2848⟩⟩,⟨⟨Z194,Z4240,(R (R Z7251 u28 28) u92 92),Z194⟩,⟨Z1079,(R Z4932 u78 78),Z1079,Z1079⟩,⟨Z2151,(R (R Z5549 u93 93) u106 106),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6348,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4407 u93 93),Z7492,(R u65 Z424 65)⟩,⟨Z1232,(R (R (R Z5020 u78 78) u106 106) u127 127),Z1232,Z1232⟩,⟨(R u46 Z2300 46),Z5680,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3417,(R Z6602 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z596 u92 92),(R Z4646 u127 127),(R (R Z7733 u28 28) u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5303,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2610 u116 116),Z5799,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3617,(R (R Z6840 u28 28) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u127 127),(R Z7061 u99 99),(R u65 Z30 65)⟩,⟨Z899,Z4840,Z899,Z899⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5448,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u52 Z2885 52),Z6060,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z294 u78 78),Z4280,Z7314,(R Z294 u78 78)⟩,⟨Z1119,(R (R Z4952 u78 78) u93 93),Z1119,Z1119⟩,⟨(R Z2237 u99 99),(R Z5581 u93 93),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3208 126),Z6418,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z480,Z4448,Z7553,Z480⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5044 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,Z5700,Z2402,Z2402⟩,⟨Z3469,Z6700,Z3469,Z3469⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4691 u127 127),(R (R Z7763 u28 28) u92 92),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1657 u92 92),(R Z5334 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u52 Z2667 52),(R Z5827 u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3716,(R Z6866 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4083 u78 78) u106 106),Z7124,(R u65 Z62 65)⟩,⟨(R u84 Z944 84),Z4868,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2019 71),Z5486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6168,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4330 u106 106),Z7364,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z4974 u78 78) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,(R Z5612 u106 106),Z2253,Z2253⟩,⟨Z3319,(R Z6468 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z529,(R Z4554 u106 106),Z7602,Z529⟩,⟨(R Z1365 u28 28),Z5206,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z5765 u106 106),Z2454,Z2454⟩,⟨Z3524,(R (R Z6754 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4738 u78 78),(R Z7822 u99 99),(R u7 Z716 7)⟩,⟨Z1736,(R Z5374 u106 106),Z1736,Z1736⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3801,Z6923,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4115 u78 78),Z7169,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4891,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u104 Z2075 104),(R Z5515 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3022 57),Z6248,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4368 u127 127),(R (R Z7444 u28 28) u92 92),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1197,(R Z4994 u78 78),Z1197,Z1197⟩,⟨Z2276,(R Z5652 u127 127),Z2276,Z2276⟩,⟨Z3357,(R (R (R Z6542 u28 28) u92 92) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z561,(R Z4583 u106 106),Z7656,Z561⟩,⟨(R (R Z1472 u30 30) u61 61),Z5253,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z5781 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R (R Z6808 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z780,Z4784,Z780,Z780⟩,⟨Z1791,Z5401,Z1791,Z1791⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5864,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3858,Z6955,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3988,(R Z7016 u99 99),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4814 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u38 38),Z5431,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z5998,Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R Z7258 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4938 u78 78) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2194,(R (R Z5558 u93 93) u127 127),Z2194,Z2194⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6364 u28 28) u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u93 93),Z7511,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5029 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),Z5687,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3427,Z6620,Z3427,Z3427⟩⟩,⟨⟨Z602,Z4651,(R (R Z7738 u28 28) u92 92),Z602⟩,⟨Z1614,Z5307,Z1614,Z1614⟩,⟨(R u52 Z2619 52),Z5805,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3633,(R (R Z6845 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u78 78),(R (R Z7072 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z4846,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5464 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2939 57),(R Z6074 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4289,Z7328,(R u7 Z305 7)⟩,⟨Z1126,(R Z4959 u78 78),Z1126,Z1126⟩,⟨(R Z2241 u99 99),(R (R Z5586 u93 93) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6428,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4457,Z7577,(R Z490 u106 106)⟩,⟨Z1322,(R Z5048 u78 78),Z1322,Z1322⟩,⟨Z2418,(R Z5704 u127 127),Z2418,Z2418⟩,⟨Z3488,Z6716,Z3488,Z3488⟩⟩,⟨⟨Z657,(R Z4706 u127 127),Z7772,Z657⟩,⟨(R u1 Z1666 1),(R Z5342 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2672 52),Z5832,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3732,Z6882,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u78 78),(R (R Z7131 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4873,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5495,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u121 Z2960 121),Z6188,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4342,Z7371,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z4979 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2257,(R Z5624 u127 127),Z2257,Z2257⟩,⟨Z3323,Z6492,Z3323,Z3323⟩⟩,⟨⟨Z543,(R Z4562 u106 106),Z7631,Z543⟩,⟨Z1386,Z5219,Z1386,Z1386⟩,⟨(R u104 Z2485 104),(R Z5769 u106 106),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3530,Z6761,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),(R Z4743 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1750 102),(R Z5378 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2758,(R Z5851 u127 127),Z2758,Z2758⟩,⟨Z3809,Z6928,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4191,(R (R Z7192 u28 28) u92 92),(R Z162 u20 20)⟩,⟨Z1041,Z4896,Z1041,Z1041⟩,⟨(R u57 Z2091 57),(R (R Z5522 u93 93) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),Z6284,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4383 u93 93) u106 106),(R (R Z7452 u28 28) u92 92),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z4998 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2286,(R Z5666 u106 106),Z2286,Z2286⟩,⟨Z3375,(R (R Z6554 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z573,Z4594,Z7674,Z573⟩,⟨(R u126 Z1544 126),(R Z5268 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R (R Z5785 u106 106) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z6814,Z3589,Z3589⟩⟩,⟨⟨Z804,(R Z4789 u106 106),Z804,Z804⟩,⟨Z1822,(R Z5407 u127 127),Z1822,Z1822⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5869,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3863,Z6973,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u106 106),Z7044,(R u65 Z21 65)⟩,⟨Z882,(R (R Z4825 u93 93) u127 127),Z882,Z882⟩,⟨(R u102 Z1900 102),Z5437,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2864,Z6008,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4260 u93 93),Z7294,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z4944 u78 78),Z1103,Z1103⟩,⟨Z2210,(R Z5564 u93 93),Z2210,Z2210⟩,⟨(R u126 Z3195 126),(R Z6376 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,Z4424,(R (R Z7522 u28 28) u92 92),Z446⟩,⟨(R u121 Z1270 121),(R Z5036 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R Z5692 u127 127),Z2347,Z2347⟩,⟨Z3437,(R Z6640 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z609,Z4664,(R (R Z7744 u28 28) u92 92),Z609⟩,⟨Z1634,(R Z5313 u93 93),Z1634,Z1634⟩,⟨Z2652,Z5814,Z2652,Z2652⟩,⟨Z3647,Z6850,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4064 u78 78),Z7076,(R u1 Z38 1)⟩,⟨Z910,(R Z4860 u106 106),Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z5468 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6100,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4304,Z7342,(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R Z4964 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z5591,Z2245,Z2245⟩,⟨(R u126 Z3302 126),Z6448,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z496,(R Z4468 u127 127),(R (R Z7589 u28 28) u92 92),Z496⟩,⟨(R Z1338 u92 92),(R Z5052 u78 78),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2429,(R Z5754 u106 106),Z2429,Z2429⟩,⟨Z3501,Z6732,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z665 46),(R Z4720 u127 127),(R Z7779 u99 99),(R u46 Z665 46)⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2680 52),(R Z5837 u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3756,(R Z6894 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4103 u78 78),(R Z7138 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4882 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5502 u127 127),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z2964 121),Z6204,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4347,Z7387,(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z4985 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,Z5635,Z2261,Z2261⟩,⟨Z3333,Z6504,Z3333,Z3333⟩⟩,⟨⟨Z547,(R Z4570 u106 106),Z7642,Z547⟩,⟨(R Z1391 u92 92),(R Z5230 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u104 Z2497 104),(R (R Z5773 u106 106) u127 127),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3547,(R (R Z6769 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z762,(R Z4748 u78 78),Z762,Z762⟩,⟨(R Z1762 u106 106),Z5384,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,(R Z5856 u127 127),Z2769,Z2769⟩,⟨Z3825,(R (R Z6936 u28 28) u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4205,Z7209,(R Z166 u20 20)⟩,⟨Z1062,(R Z4902 u127 127),Z1062,Z1062⟩,⟨(R u121 Z2123 121),(R Z5529 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z6308,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4391 u93 93),Z7460,(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R (R Z5012 u78 78) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2290 u106 106),(R Z5670 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3384,(R (R Z6566 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z579,Z4622,(R (R Z7693 u28 28) u92 92),Z579⟩,⟨Z1557,(R Z5275 u106 106),Z1557,Z1557⟩,⟨(R u121 Z2550 121),Z5790,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,Z6820,Z3596,Z3596⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4794,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u52 Z1832 52),Z5413,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2830,Z5956,Z2830,Z2830⟩,⟨Z3875,Z6983,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,Z7056,(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z4834,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1909,(R Z5444 u106 106),Z1909,Z1909⟩,⟨(R Z2875 u127 127),Z6044,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4274 u106 106),Z7298,(R Z270 u38 38)⟩,⟨Z1110,(R Z4948 u78 78),Z1110,Z1110⟩,⟨Z2222,(R (R Z5576 u93 93) u127 127),Z2222,Z2222⟩,⟨(R u126 Z3201 126),Z6408,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,Z4440,(R Z7532 u99 99),Z456⟩,⟨(R Z1282 u93 93),(R Z5040 u78 78),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5696,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3446,Z6660,Z3446,Z3446⟩⟩,⟨⟨Z623,(R Z4672 u127 127),(R (R (R Z7753 u28 28) u92 92) u99 99),Z623⟩,⟨(R Z1653 u92 92),Z5321,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5818,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3663,(R Z6856 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4072 u78 78),Z7103,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4864 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5473,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2952 121),Z6138,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4315 u93 93),(R (R Z7356 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4969 u78 78) u93 93) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2249,(R Z5597 u127 127),Z2249,Z2249⟩,⟨(R u126 Z3306 126),Z6460,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z517,Z4486,(R (R Z7594 u28 28) u92 92),Z517⟩,⟨Z1358,(R (R Z5056 u78 78) u127 127),Z1358,Z1358⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5759 u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3517,Z6744,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z4734 u78 78),Z7791,(R u7 Z707 7)⟩,⟨(R Z1706 u99 99),Z5360,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2735,Z5841,Z2735,Z2735⟩,⟨Z3780,Z6911,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4109 u78 78),Z7148,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4886,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5509 u93 93),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3018,Z6224,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4356,Z7407,(R u7 Z342 7)⟩,⟨Z1177,(R Z4989 u78 78),Z1177,Z1177⟩,⟨Z2266,(R Z5642 u127 127),Z2266,Z2266⟩,⟨Z3351,Z6532,Z3351,Z3351⟩⟩,⟨⟨Z553,(R Z4579 u106 106),(R (R Z7651 u28 28) u92 92),Z553⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨Z2507,(R Z5777 u106 106),Z2507,Z2507⟩,⟨Z3564,(R (R Z6783 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z774,Z4772,Z774,Z774⟩,⟨Z1787,(R Z5396 u127 127),Z1787,Z1787⟩,⟨(R u126 Z2803 126),Z5860,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3837,Z6940,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4224,Z7244,(R u84 Z184 84)⟩,⟨(R Z1074 u93 93),(R Z4925 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2131 u106 106),(R (R Z5544 u93 93) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3060 121),Z6318,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),Z7475,(R u65 Z415 65)⟩,⟨Z1224,(R (R Z5016 u78 78) u106 106),Z1224,Z1224⟩,⟨(R Z2294 u106 106),Z5674,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3390,Z6588,Z3390,Z3390⟩⟩,⟨⟨Z587,Z4632,(R Z7714 u99 99),Z587⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨(R u52 Z2576 52),Z5794,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3613,Z6828,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R Z4799 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1855 104),(R Z5422 u93 93),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2839,Z5974,Z2839,Z2839⟩,⟨Z3883,(R (R Z6995 u28 28) u92 92),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3975 u78 78),Z7003,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4811,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5428 u93 93),Z1871,Z1871⟩,⟨Z2850,(R (R Z5990 u28 28) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4241,(R (R Z7253 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4935 u78 78),Z1082,Z1082⟩,⟨(R u46 Z2154 46),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3118 u116 116),Z6352,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4408 u93 93),(R (R Z7502 u28 28) u92 92),(R u65 Z427 65)⟩,⟨Z1235,(R Z5022 u78 78),Z1235,Z1235⟩,⟨(R u46 Z2304 46),Z5682,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3422,(R Z6604 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z597 u92 92),(R Z4648 u127 127),(R (R (R Z7734 u28 28) u92 92) u99 99),(R Z597 u92 92)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5304,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2611,Z5800,Z2611,Z2611⟩,⟨Z3619,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4055 u78 78),Z7064,(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z4842,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1957 102),Z5449,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2913,(R (R Z6062 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z302 7),Z4283,Z7316,(R u7 Z302 7)⟩,⟨Z1123,(R Z4953 u78 78),Z1123,Z1123⟩,⟨Z2238,(R (R Z5583 u93 93) u127 127),Z2238,Z2238⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6420,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4450,Z7561,(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5045 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z5701 u127 127),Z2404,Z2404⟩,⟨Z3470,Z6708,Z3470,Z3470⟩⟩,⟨⟨Z653,(R Z4692 u127 127),(R (R Z7765 u28 28) u92 92),Z653⟩,⟨(R Z1658 u92 92),(R Z5336 u93 93),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u52 Z2668 52),Z5828,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3722,Z6870,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4084 u78 78) u106 106),(R (R Z7128 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z4869,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),(R Z5487 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6172,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4331 u106 106),Z7366,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z4976 u78 78) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z5614 u106 106),Z2254,Z2254⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨Z535,(R Z4558 u106 106),(R Z7612 u99 99),Z535⟩,⟨(R Z1366 u28 28),Z5210,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2458 46),(R Z5766 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3525,Z6756,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R Z4739 u78 78),(R Z7827 u99 99),(R u7 Z719 7)⟩,⟨(R u102 Z1739 102),(R Z5375 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2745 u61 61),Z5847,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,Z6924,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4116 u78 78),Z7173,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4892,Z1023,Z1023⟩,⟨(R u104 Z2081 104),(R Z5516 u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z3029 57),(R (R Z6256 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4371 u93 93),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R Z4995 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2277,(R Z5663 u106 106),Z2277,Z2277⟩,⟨Z3359,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z564,(R Z4584 u106 106),Z7657,Z564⟩,⟨(R Z1473 u61 61),Z5254,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z6809,Z3574,Z3574⟩⟩,⟨⟨Z783,(R Z4785 u93 93),Z783,Z783⟩,⟨Z1818,Z5403,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z5866,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3859,(R (R Z6961 u28 28) u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3992,Z7037,(R u1 Z18 1)⟩,⟨Z859,(R (R Z4816 u93 93) u106 106),Z859,Z859⟩,⟨(R Z1894 u38 38),(R Z5433 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2857,Z6000,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4252 u127 127),Z7259,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4939 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,(R Z5560 u93 93),Z2196,Z2196⟩,⟨(R (R Z3123 u92 92) u116 116),Z6368,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z436,(R (R Z4419 u93 93) u127 127),(R (R Z7512 u28 28) u92 92),Z436⟩,⟨(R u57 Z1250 57),(R Z5030 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2344 u110 110),Z5688,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3428,Z6628,Z3428,Z3428⟩⟩,⟨⟨Z603,Z4654,(R (R Z7740 u28 28) u92 92),Z603⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5308,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2620 52),(R Z5806 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3642,(R (R Z6847 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R Z4059 u78 78),Z7073,Z35⟩,⟨(R u84 Z905 84),Z4847,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1977,(R Z5465 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z6076 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4291,(R (R Z7333 u28 28) u92 92),(R u7 Z306 7)⟩,⟨Z1127,(R Z4960 u78 78),Z1127,Z1127⟩,⟨Z2242,(R Z5588 u106 106),Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z6436,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4459,(R (R Z7578 u28 28) u92 92),(R (R Z491 u78 78) u106 106)⟩,⟨Z1331,(R Z5049 u78 78),Z1331,Z1331⟩,⟨Z2420,Z5705,Z2420,Z2420⟩,⟨Z3491,(R (R Z6721 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u46 Z659 46),(R Z4708 u127 127),Z7775,(R u46 Z659 46)⟩,⟨(R u1 Z1672 1),Z5344,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2674 52),(R Z5834 u127 127),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3752,Z6889,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4096 u78 78),(R (R Z7133 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z4874,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2061 104),Z5496,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2961 121),(R (R Z6194 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4343,(R Z7379 u99 99),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1165 71),(R (R Z4981 u78 78) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,(R Z5631 u127 127),Z2258,Z2258⟩,⟨Z3325,(R (R Z6494 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z544 u79 79),(R Z4564 u106 106),(R (R Z7633 u28 28) u92 92),(R Z544 u79 79)⟩,⟨(R Z1388 u92 92),(R Z5222 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2487,(R Z5770 u106 106),Z2487,Z2487⟩,⟨Z3531,Z6764,Z3531,Z3531⟩⟩,⟨⟨Z758,(R Z4745 u78 78),Z758,Z758⟩,⟨(R u102 Z1751 102),(R Z5379 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2761,(R Z5852 u127 127),Z2761,Z2761⟩,⟨Z3821,Z6931,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z163,Z4195,Z7193,Z163⟩,⟨Z1044,Z4898,Z1044,Z1044⟩,⟨(R u57 Z2097 57),(R Z5524 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z6292,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4384 u93 93) u106 106),(R Z7454 u99 99),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1212,(R Z4999 u78 78),Z1212,Z1212⟩,⟨Z2287,(R Z5667 u106 106),Z2287,Z2287⟩,⟨Z3376,(R (R Z6556 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z574,Z4599,Z7682,Z574⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5270 u106 106),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2544 121),(R Z5786 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z6815,Z3591,Z3591⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4790,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u52 Z1826 52),Z5409,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2825,(R Z5871 u127 127),Z2825,Z2825⟩,⟨Z3864,Z6978,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u106 106),(R Z7046 u99 99),(R u65 Z22 65)⟩,⟨Z884,Z4826,Z884,Z884⟩,⟨(R u102 Z1902 102),Z5438,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2872 u127 127),Z6020,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z247,Z4263,Z7295,Z247⟩,⟨Z1105,(R Z4945 u78 78),Z1105,Z1105⟩,⟨Z2212,(R (R Z5565 u93 93) u127 127),Z2212,Z2212⟩,⟨(R u126 Z3197 126),Z6392,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z447,(R Z4431 u106 106),(R (R Z7525 u28 28) u92 92),Z447⟩,⟨(R u121 Z1271 121),(R Z5037 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5693,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R Z6644 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z615,Z4666,(R (R (R Z7748 u28 28) u92 92) u99 99),Z615⟩,⟨Z1640,Z5315,Z1640,Z1640⟩,⟨Z2657,(R Z5815 u127 127),Z2657,Z2657⟩,⟨Z3649,Z6852,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4067 u78 78) u93 93),Z7078,(R u1 Z39 1)⟩,⟨Z915,(R Z4861 u106 106),Z915,Z915⟩,⟨(R u7 Z1995 7),(R Z5470 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6120,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4308,Z7349,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z4965 u78 78) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z5593,Z2246,Z2246⟩,⟨(R u126 Z3303 126),Z6452,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z503,(R Z4474 u106 106),(R (R (R Z7590 u28 28) u92 92) u99 99),Z503⟩,⟨Z1339,(R (R Z5053 u78 78) u127 127),Z1339,Z1339⟩,⟨Z2432,(R Z5755 u106 106),Z2432,Z2432⟩,⟨Z3503,Z6733,Z3503,Z3503⟩⟩,⟨⟨(R u46 Z667 46),Z4724,(R Z7781 u99 99),(R u46 Z667 46)⟩,⟨(R u65 Z1695 65),Z5356,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2683 52),Z5838,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3757,Z6895,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z87,(R Z4104 u78 78),Z7139,Z87⟩,⟨(R u84 Z1002 84),Z4883,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5505 u127 127),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6208 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4348,Z7394,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z4986 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,Z5636,Z2262,Z2262⟩,⟨Z3337,(R Z6508 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4571 u106 106),(R (R Z7643 u28 28) u92 92),Z548⟩,⟨(R Z1392 u92 92),(R (R Z5234 u93 93) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u104 Z2498 104),(R Z5774 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3548,Z6770,Z3548,Z3548⟩⟩,⟨⟨Z764,(R Z4749 u78 78),Z764,Z764⟩,⟨Z1768,Z5387,Z1768,Z1768⟩,⟨Z2770,Z5857,Z2770,Z2770⟩,⟨Z3830,Z6937,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4207,Z7211,(R u84 Z179 84)⟩,⟨(R Z1070 u93 93),(R Z4903 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2125 121),(R Z5530 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R (R Z6310 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4392 u93 93),Z7464,(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R (R Z5013 u78 78) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2291 u106 106),(R (R Z5671 u106 106) u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3385,(R (R Z6568 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z581,Z4624,Z7701,Z581⟩,⟨Z1560,Z5280,Z1560,Z1560⟩,⟨(R u121 Z2551 121),Z5791,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3608,(R Z6822 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R Z809 u79 79),Z4796,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1833,Z5415,Z1833,Z1833⟩,⟨Z2834,Z5964,Z2834,Z2834⟩,⟨Z3880,Z6988,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R (R Z7058 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z4835,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1923,Z5445,Z1923,Z1923⟩,⟨(R Z2876 u127 127),Z6048,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4275 u106 106),Z7299,(R u102 Z286 102)⟩,⟨Z1114,(R Z4949 u78 78),Z1114,Z1114⟩,⟨Z2228,(R Z5577 u93 93),Z2228,Z2228⟩,⟨(R u126 Z3203 126),(R (R Z6410 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z459,Z4442,Z7533,Z459⟩,⟨Z1288,(R (R Z5041 u78 78) u127 127),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5697 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3449,Z6664,Z3449,Z3449⟩⟩,⟨⟨Z625,Z4681,(R (R Z7755 u28 28) u92 92),Z625⟩,⟨(R Z1654 u92 92),(R Z5328 u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5820,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3665,Z6859,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4074 u78 78),(R (R Z7108 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4865 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5479,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2953 121),(R Z6142 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4316 u93 93),(R (R Z7358 u28 28) u92 92),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R Z5609 u106 106),Z2250,Z2250⟩,⟨(R Z3315 u127 127),Z6462,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z519,Z4508,(R (R Z7596 u28 28) u92 92),Z519⟩,⟨(R Z1362 u28 28),Z5196,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5760 u106 106) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3519,Z6748,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4735 u78 78),Z7793,(R u7 Z710 7)⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5842 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3783,Z6919,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4111 u78 78),(R Z7154 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4887,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5511 u93 93) u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z3019 57),Z6232,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4359,(R (R Z7413 u28 28) u92 92),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z4990 u78 78) u127 127),Z1182,Z1182⟩,⟨Z2273,(R Z5646 u127 127),Z2273,Z2273⟩,⟨Z3352,(R (R Z6534 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z555,(R Z4580 u106 106),Z7652,Z555⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5248 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z5778 u106 106) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z6789,Z3566,Z3566⟩⟩,⟨⟨Z775,(R Z4774 u106 106),Z775,Z775⟩,⟨Z1788,Z5397,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5861 u127 127),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3840,Z6942,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4228,(R (R Z7248 u28 28) u92 92),(R u84 Z186 84)⟩,⟨(R Z1075 u93 93),(R (R Z4927 u78 78) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 Z2143 46),(R (R Z5545 u93 93) u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z3069 u127 127),(R Z6324 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4400 u93 93),Z7476,(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R (R Z5017 u78 78) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,Z5677,Z2295,Z2295⟩,⟨Z3412,Z6592,Z3412,Z3412⟩⟩,⟨⟨Z590,Z4636,(R Z7715 u99 99),Z590⟩,⟨Z1584,Z5298,Z1584,Z1584⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5795 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3614,(R (R Z6829 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),Z4800,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1857 104),(R Z5423 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2840,Z5980,Z2840,Z2840⟩,⟨Z3884,(R (R Z6997 u28 28) u92 92),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34142 ok34142)
