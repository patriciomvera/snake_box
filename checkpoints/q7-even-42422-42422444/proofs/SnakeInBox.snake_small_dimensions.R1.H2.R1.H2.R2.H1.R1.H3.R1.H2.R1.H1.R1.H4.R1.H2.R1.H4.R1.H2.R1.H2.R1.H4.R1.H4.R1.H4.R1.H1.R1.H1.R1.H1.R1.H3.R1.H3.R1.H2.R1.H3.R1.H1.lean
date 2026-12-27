import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s22749 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080963975456096310) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1144034160575987764) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832738507) (lf 828753600028393480) (lf 14832738507) (lf 14832738507)) (lf 9372026984762097385646)) (node (node (lf 352267) (lf 125351036878876) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 9150503900445091135552) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 87970996813846) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1720444884563640382)) (node (node (lf 14161191059) (lf 1008900880973791272) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 1103489669972656136) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 13557497930) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 981871590588432522) (lf 8265105209906579554348) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167502018) (lf 1103490771363348516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876195) (lf 3416479))) (node (node (node (lf 1204363) (lf 1008916276754251848) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7822320307239519846454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695947) (lf 104462731952136) (lf 1695947) (lf 1695947)) (lf 2007219)) (node (node (lf 918813498284261508) (lf 112155286781980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132504104607917) (lf 8265105225299742343240) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 118757591285786) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 1237015) (lf 105557411708968) (lf 1237015) (lf 1237015)) (node (lf 1144019320927797406) (lf 1103500665357533196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832853197) (lf 122059079008326) (lf 14832853197) (lf 14832853197)) (lf 3342663)) (node (node (lf 6375596059) (lf 1026920777309929524) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1103490772168654896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1099004218327990436) (lf 9060171804))) (node (node (node (lf 4630814725) (lf 1035951068658057312) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 9371972910223507357750) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16174915785) (lf 7305631306099873546252) (lf 16174915785) (lf 16174915785)) (lf 8523800679)) (node (node (lf 1433739) (lf 1035937872303685660) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 9150548947436481200212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 96768163708966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293453)) (node (node (lf 10805764245) (lf 1117010363385823272) (lf 10805764245) (lf 10805764245)) (node (lf 13356277955) (lf 1103469879702585366) (lf 13356277955) (lf 13356277955)) (lf 123710025162959) (lf 3440987)) (node (node (lf 53330676293663) (lf 954868679756480564) (lf 53330676293663) (lf 53330676293663)) (node (lf 40136939708425) (lf 1103500669249847366) (lf 40136939708425) (lf 40136939708425)) (lf 9076870067985174806694) (lf 117656804573224))) (node (node (node (lf 1122439) (lf 94561892663324) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 1144030862041055290) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107603027) (lf 122055186694156) (lf 6107603027) (lf 6107603027)) (lf 9372063017957162926262)) (node (node (lf 10805715085) (lf 1008926169741606940) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 9150612004428334268512) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 118758665027626) (lf 119311441764553) (lf 119311441764553)) (lf 3195163)) (node (node (lf 14563942537) (lf 8412535047308448284716) (lf 14563942537) (lf 14563942537)) (node (lf 97926090784102505085681668) (lf 1103490770692259866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9371954918370892693662) (lf 3375473)) (node (node (lf 2885984291) (lf 963886874261880884) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 7231790284410349322248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194343) (lf 123154362794036)))) (node (node (node (node (lf 286739) (lf 116557561364538) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 1144037459110920244) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738501) (lf 91268592222216) (lf 14832738501) (lf 14832738501)) (lf 202317723713584)) (node (node (lf 1400971) (lf 139646432870428) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 8265105220901695832128) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 12349259798) (lf 121510599237829) (lf 121510599237829)) (lf 140204310257855)) (node (node (lf 12013756563) (lf 3892740136) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 1103503963624030216) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350219) (lf 15973417070) (lf 122610379350219) (lf 122610379350219)) (lf 3359031)) (node (node (lf 15944730714125) (lf 8412724198492798189612) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 134702523793446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15504007363) (lf 3473791))) (node (node (node (lf 1597587) (lf 1026932874287022156) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8265096208204882935862) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 7969903241739952013320) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 253969) (lf 123151745237020) (lf 253969) (lf 253969)) (node (lf 1080961229026328720) (lf 9371954905720602493000) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 107762877497376) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 10256777044239291965446) (lf 1026926274868150312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691389089) (lf 1103469879568367636) (lf 106115691389089) (lf 106115691389089)) (lf 1008927827197329612) (lf 3391821)) (node (node (lf 10805829787) (lf 105557411708980) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 134703463465030) (lf 118211393167559) (lf 118211393167559)) (lf 65427854647335) (lf 116557292929052))) (node (node (node (lf 13221568645) (lf 1080990363735162982) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 963875879145439290) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16175079625) (lf 7305658327697637818380) (lf 16175079625) (lf 16175079625)) (lf 7986798647)) (node (node (lf 1695879) (lf 963886874261880860) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 9150593983432754987092) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 104464745218086) (lf 48934106603593) (lf 48934106603593)) (lf 3260687)) (node (node (lf 12416458903) (lf 1117018059967332392) (lf 12416458903) (lf 12416458903)) (node (lf 13624729795) (lf 1103486372377247766) (lf 13624729795) (lf 13624729795)) (lf 140202833862815) (lf 3408225)) (node (node (lf 10625756950164884652048) (lf 1026926274868150324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490512069) (lf 16443441240) (lf 13490512069) (lf 13490512069)) (lf 15235375275) (lf 126452897726504))) (node (node (node (lf 1122313) (lf 1026915279751708700) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1117010363385823290) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 7010483405318030360596) (lf 14295916739) (lf 14295916739)) (lf 206716307161176)) (node (node (lf 11879456905) (lf 1117015860944044060) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 8855473108646722584676) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 7453367408067613327408) (lf 136903762043081) (lf 136903762043081)) (lf 3211553)) (node (node (lf 972865490509791368) (lf 7822284272944942678060) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111747289283) (lf 1103473178908606496) (lf 117111747289283) (lf 117111747289283)) (lf 1585320401457315872) (lf 3359091)) (node (node (lf 11208532131) (lf 1035944469373550644) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 7305586267904576503816) (lf 13758980291) (lf 13758980291)) (lf 140203907735783) (lf 126453166161972)))) (node (node (node (node (lf 1106053) (lf 900825487650652224) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 1117019159478976564) (lf 125355869642884) (lf 125355869642884)) (node (lf 990904631520952460) (lf 7453277314084833198088) (lf 990904631520952460) (lf 990904631520952460)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 963870381587218460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446953) (lf 9371972915721065496640) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406036) (lf 118757322850326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204243140798)) (node (node (lf 46732801187861) (lf 125351036878888) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 1103466580496564236) (lf 140200686117047) (lf 140200686117047)) (node (lf 120410684874907) (lf 118760007204926) (lf 120410684874907) (lf 120410684874907)) (lf 3309887)) (node (node (lf 1946329101) (lf 9150611975841031946284) (lf 1946329101) (lf 1946329101)) (node (lf 56629748359235) (lf 1103492970520854566) (lf 56629748359235) (lf 56629748359235)) (lf 1876069) (lf 116557292929035))) (node (node (node (lf 872488965) (lf 1035944471588290644) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 9371900852629469298742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 130851011411976) (lf 16040714439) (lf 16040714439)) (lf 2040053)) (node (node (lf 647215) (lf 136347495383068) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 8265096220299510841420) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 828755800930730020) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 14429642899) (lf 1026930672914726952) (lf 14429642899) (lf 14429642899)) (node (lf 106115624272048) (lf 134702523645972) (lf 106115624272048) (lf 106115624272048)) (lf 69825498701911) (lf 3490133)) (node (node (lf 10671579287) (lf 117653516009524) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 1103489673596534846) (lf 127008023109831) (lf 127008023109831)) (lf 127008828350631) (lf 136348502523932))) (node (node (node (lf 11074183301) (lf 3892641820) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1144019866924613690) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069697327304) (lf 828759097855049740) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 16712130775)) (node (node (lf 7600842271574581133446) (lf 1035944469373550620) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 9372062998708729348180) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 7969885243834116915238) (lf 66526426882121) (lf 66526426882121)) (lf 3227925)) (node (node (lf 14564139159) (lf 864785690750517292) (lf 14564139159) (lf 14564139159)) (node (lf 8338874188302428700867) (lf 1103503964563554326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140202699612367) (lf 3391845)) (node (node (lf 15100813471) (lf 954873077803057204) (lf 15100813471) (lf 15100813471)) (node (lf 13490512009) (lf 5903588682303826657288) (lf 13490512009) (lf 13490512009)) (lf 15168258218) (lf 94567328596012))) (node (node (node (lf 9740205152082650513412) (lf 3892740124) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 1144039658134208570) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 12349243412) (lf 14430134419) (lf 14430134419)) (lf 136905708437688)) (node (node (lf 1450129) (lf 1144040757645852700) (lf 1450129) (lf 1450129)) (node (lf 483357) (lf 1103464381204840456) (lf 483357) (lf 483357)) (node (lf 15101272277) (lf 12752191550) (lf 15101272277) (lf 15101272277)) (lf 3227943)) (node (node (lf 972878685320413320) (lf 9150485875051465343020) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125907840344261) (lf 1103489671583268896) (lf 125907840344261) (lf 125907840344261)) (lf 15101321377) (lf 3408249)) (node (node (lf 11476983971) (lf 1008923970718318644) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 7231844327605877866504) (lf 14698504387) (lf 14698504387)) (lf 140203907735727) (lf 139647037456436)))) (node (node (node (node (lf 1597573) (lf 1144019867529101376) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1026920777309962294) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 972878683709308936) (lf 7449731147) (lf 7449731147)) (lf 1666396739890462770)) (node (node (lf 95117487743109) (lf 1116992771199516700) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 8265096218100487585864) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 7305631313796454940698) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 10182981059645083369476) (lf 100059450884136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200551833759) (lf 1103478675124649996) (lf 140200551833759) (lf 140200551833759)) (node (lf 990912328639266970) (lf 122058944790596) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211591)) (node (node (lf 4228128799) (lf 100059450884148) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 1103500667370799146) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 195719848296484) (lf 3489890315))) (node (node (node (lf 1409392645) (lf 1035945571099918422) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 8265123229802647207990) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101190345) (lf 7010456379322219577356) (lf 15101190345) (lf 15101190345)) (lf 8523817079)) (node (node (lf 1302673) (lf 1144019866924613660) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 9150593979034708475980) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 96768029491236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765)) (node (node (lf 100615985488019) (lf 1008922871206674472) (lf 100615985488019) (lf 100615985488019)) (node (lf 1597507) (lf 1103500665894404116) (lf 1597507) (lf 1597507)) (lf 105785658223678075989245982) (lf 3277145)) (node (node (lf 14966579351) (lf 126450682773556) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093574) (lf 1103500669115629636) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1108016365720846502) (lf 9060122664))) (node (node (node (lf 73735) (lf 125351036780572) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 1144024264971190330) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069697294480) (lf 7305793435686459179020) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 17114783927)) (node (node (lf 2214731785) (lf 1026938369496236060) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 8486529212276024311894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 122056931524646) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 12416360585) (lf 1026915279751774252) (lf 12416360585) (lf 12416360585)) (node (lf 46734412161093) (lf 1103472078994309146) (lf 46734412161093) (lf 46734412161093)) (lf 9371954918371161194702) (lf 3539303)) (node (node (lf 123708011454609) (lf 1035937872303685684) (lf 123708011454609) (lf 123708011454609)) (node (lf 972888033719779464) (lf 7453115184498247565320) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856897103) (lf 3892740107))) (node (node (node (lf 13490069641) (lf 116553870114844) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 8265042170506912530496) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 7969885233938512265236) (lf 48933972369429) (lf 48933972369429)) (lf 1999068)) (node (node (lf 1812127763) (lf 819749693805658152) (lf 1812127763) (lf 1812127763)) (node (lf 434221) (lf 1103475376321282056) (lf 434221) (lf 434221)) (node (lf 16711950553) (lf 13154844740) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 120407194820755) (lf 8412670155297269645356) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377247941) (lf 16442982432) (lf 125908377247941) (lf 125908377247941)) (lf 1013431976714764448) (lf 3506553)) (node (node (lf 1351717) (lf 1117010363385823284) (lf 1351717) (lf 1351717)) (node (lf 182524098199620) (lf 828752500516749320) (lf 182524098199620) (lf 182524098199620)) (lf 17114718415) (lf 1008906381149601846))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1026943867054456884) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 7231871349203642138632) (lf 13758980237) (lf 13758980237)) (lf 1974385)) (node (node (lf 614411) (lf 126450682724380) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 7896161332227578953792) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 7305658333195195957270) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1720444884563509310)) (node (node (lf 10403111059) (lf 1116987273641295912) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956091) (lf 1103490769484300296) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275530) (lf 999917876880851032) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 18143888236565) (lf 8412679162496524402732) (lf 18143888236565) (lf 18143888236565)) (node (lf 7822338331541218279556) (lf 1103500666968145956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369789635) (lf 3359103))) (node (node (node (lf 1335435) (lf 1026930675263766600) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 8265042165009354391606) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695943) (lf 7453367386077380771848) (lf 1695943) (lf 1695943)) (lf 2023651)) (node (node (lf 7527046280383705464964) (lf 116553870163996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 9150548940839411433544) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 91270202834976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 131948912001064) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 16442818572) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 118760812511306) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 4228112407) (lf 1035927976698888244) (lf 4228112407) (lf 4228112407)) (node (lf 113812943986883) (lf 1103500667773452336) (lf 113812943986883) (lf 113812943986883)) (lf 134155788124324) (lf 3892543499))) (node (node (node (lf 9463472261) (lf 1117015861950873696) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 9371981917422762115126) (lf 11745468587) (lf 11745468587)) (node (lf 16175079629) (lf 828752500785184780) (lf 16175079629) (lf 16175079629)) (lf 8523800663)) (node (node (lf 1695883) (lf 1117002666804314140) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 9371909876321398472788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 999900283486847014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 10134659209) (lf 1008926169741606952) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 1103472078725873686) (lf 13624713411) (lf 13624713411)) (lf 140202833862871) (lf 3318163)) (node (node (lf 53330676293661) (lf 963875879145439284) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 1103503967784779846) (lf 48933166964745) (lf 48933166964745)) (lf 16040878283) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 864785690750451740) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 1008923970718318650) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 828747003763834900) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 11879456909) (lf 1035947767908483100) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 9150621011627589025888) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 122057199960106) (lf 136903762043093) (lf 136903762043093)) (lf 3277083)) (node (node (lf 14564139169) (lf 9150404810258172526636) (lf 14564139169) (lf 14564139169)) (node (lf 97926681115941660810297348) (lf 1103500666297057306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1843297) (lf 3441009)) (node (node (lf 2886000675) (lf 981901273039798324) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 7305577260705321746440) (lf 113813212455107) (lf 113813212455107)) (lf 17114734831) (lf 125353654517812)))) (node (node (node (node (lf 548883) (lf 123154362794042) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1035953265466703924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931085) (lf 7453250292487068925960) (lf 13758931085) (lf 13758931085)) (lf 24696987696)) (node (node (lf 1663115) (lf 100059450884124) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 9150548936441364922432) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 7305793441184017317910) (lf 121510599237781) (lf 121510599237781)) (lf 140203773386943)) (node (node (lf 14161240211) (lf 105557411659816) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608588390430) (lf 16442785800) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 121510733439179) (lf 7305793463174249873470) (lf 121510733439179) (lf 121510733439179)) (lf 3424567)) (node (node (lf 1946378261) (lf 8486511174787770613804) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172896167501956) (lf 1103486373450989606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15504007331) (lf 3506559))) (node (node (node (lf 1597603) (lf 963886877550231636) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 8486457137089800208438) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 8191327221019652587528) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 385041) (lf 125351036928028) (lf 385041) (lf 385041)) (node (lf 1080969475564880016) (lf 9150611991234194735176) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110881991) (lf 108862389141536) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 1144019866924613672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691323553) (lf 1103472078591655956) (lf 106115691323553) (lf 106115691323553)) (lf 1826911) (lf 3375445)) (node (node (lf 10805829783) (lf 109955995090996) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 134704671424600) (lf 127008023060679) (lf 127008023060679)) (lf 13208400242012121219142) (lf 117656804573212))) (node (node (node (lf 10000375941) (lf 1117019160754192486) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1026926274868150330) (lf 1417261) (lf 1417261)) (node (lf 15101141137) (lf 91268860657676) (lf 15101141137) (lf 15101141137)) (lf 7986667575)) (node (node (lf 1433759) (lf 981901273039798300) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 9371954912317672259668) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 7969876236634862157862) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 14563942551) (lf 1144039658134208552) (lf 14563942551) (lf 14563942551)) (node (lf 15235342531) (lf 1103489670912180246) (lf 15235342531) (lf 15235342531)) (lf 122610245099727) (lf 3440993)) (node (node (lf 10625756967207516225552) (lf 1035933474257109044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125765) (lf 16443490398) (lf 119310502125765) (lf 119310502125765)) (lf 15973761226) (lf 131950724382760))) (node (node (node (lf 9740061023700435124228) (lf 1116987273641295900) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 1144031961552699450) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 91269397528596) (lf 14295916691) (lf 14295916691)) (lf 25233924184)) (node (node (lf 1187977) (lf 1144037459110920220) (lf 1187977) (lf 1187977)) (node (lf 532539) (lf 9372063014101892137072) (lf 532539) (lf 532539)) (node (lf 14564384969) (lf 108863462883376) (lf 14564384969) (lf 14564384969)) (lf 3244321)) (node (node (lf 972878685320429716) (lf 8265006130714777223212) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907840311491) (lf 1103475377931894816) (lf 125907840311491) (lf 125907840311491)) (lf 193520556769312) (lf 3391859)) (node (node (lf 11476967587) (lf 1117009263874179124) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 82472499068936) (lf 14698520779) (lf 14698520779)) (lf 132507192058063) (lf 131950724382772)))) (node (node (node (node (lf 1138821) (lf 963875882433953856) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1144040757645852724) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 96766150443016) (lf 1695823) (lf 1695823)) (lf 974931)) (node (node (lf 81000833945388945089052676) (lf 1008906378532012060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 9372062987713613070400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 122055857782806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140203706269886)) (node (node (lf 46732801122309) (lf 131948911951912) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200686117039) (lf 1103469879031496716) (lf 140200686117039) (lf 140200686117039)) (node (lf 999920078253867210) (lf 108864805060676) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 1302559) (lf 9371972904725949218860) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1103500667102363686) (lf 47834058006599) (lf 47834058006599)) (lf 55531981545509) (lf 117656804573195))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 8265105215404137693238) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (lf 2007269)) (node (node (lf 81605370723245044590002182) (lf 139646432919580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 9150539935839179931724) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 93469494558756) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 12282224791) (lf 954875276826345512) (lf 12282224791) (lf 12282224791)) (node (lf 106115624272032) (lf 1103486372243030036) (lf 106115624272032) (lf 106115624272032)) (lf 69825498701903) (lf 3359063)) (node (node (lf 12819095707) (lf 119852807700532) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 1103500668712976446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407143297191) (lf 139646432673799))) (node (node (node (lf 13221666949) (lf 105557411561500) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 954873077803057210) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008919579920498832) (lf 7231916387398939181068) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16712130743)) (node (node (lf 1140957193) (lf 1117009263874179100) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 8412724221582542372950) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 108862791794726) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 10805747849) (lf 954857684640104492) (lf 10805747849) (lf 10805747849)) (node (lf 1613893) (lf 16442900502) (lf 1613893) (lf 1613893)) (lf 140202699612319) (lf 3424613)) (node (node (lf 12953329809) (lf 963880277192015924) (lf 12953329809) (lf 12953329809)) (node (lf 14564270277) (lf 6124949611188743929864) (lf 14564270277) (lf 14564270277)) (lf 130857051963562) (lf 100064618266676))) (node (node (node (lf 9740205152083120300038) (lf 105557411659804) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 1117019159478976570) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 7305793440084505690132) (lf 14698569923) (lf 14698569923)) (lf 1121531563521802424)) (node (node (lf 1204243) (lf 1144046255204073500) (lf 1204243) (lf 1204243)) (node (lf 532533) (lf 1103469878763061256) (lf 532533) (lf 532533)) (node (lf 14564368585) (lf 891820490707484740) (lf 14564368585) (lf 14564368585)) (lf 3260711)) (node (node (lf 50031738724379) (lf 9371846803936382615596) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 1103490771094913056) (lf 125908377215173) (lf 125908377215173)) (lf 15101305049) (lf 3424633)) (node (node (lf 12013854883) (lf 1026938369496236084) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 7453205256490795139080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718439) (lf 900819990092513334)))) (node (node (node (node (lf 1204359) (lf 918844284206678088) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 1116992771199549494) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 999900281473581064) (lf 6375989319) (lf 6375989319)) (lf 2023669)) (node (node (lf 112711552868493) (lf 1144014369366392860) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 8486457146985404858440) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 91269800181786) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 14295408787) (lf 864791188308672552) (lf 14295408787) (lf 14295408787)) (node (lf 864796144030826654) (lf 134702523580428) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999919527894007962) (lf 130855037943876) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 6375612447) (lf 954863182198259764) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 16443064362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 125909316706469) (lf 9328558108))) (node (node (node (lf 2483134469) (lf 1117010364392734806) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 8412724203990356328502) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174932169) (lf 7305604284502109274124) (lf 16174932169) (lf 16174932169)) (lf 8121147495)) (node (node (lf 1433745) (lf 954873077803057180) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 9150611993433217990732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 12349374500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149)) (node (node (lf 118209782145171) (lf 1026937269984591912) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 1103503964429336596) (lf 4765294659) (lf 4765294659)) (lf 123710025195735) (lf 3342681)) (node (node (lf 14966841503) (lf 131948912001076) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 1103503967650562116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071983720075411622) (lf 9328558120))) (node (node (node (lf 188423) (lf 136347495235612) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 963886874261880890) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069563076752) (lf 107761535320076) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16577781975)) (node (node (lf 3288473609) (lf 1035945568885194780) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 9150611998930776129622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 828759099868315690) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293463)) (node (node (lf 14563844233) (lf 1116987273641361452) (lf 14563844233) (lf 14563844233)) (node (lf 55530505183301) (lf 134702523695130) (lf 55530505183301) (lf 55530505183301)) (lf 8265145767599913156766) (lf 3162479)) (node (node (lf 1008911880453079184) (lf 1117002666804314164) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 7969624018563054534664) (lf 1663051) (lf 1663051)) (lf 69826438291535) (lf 9328607284))) (node (node (node (lf 900799099506311300) (lf 117653515960348) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 9150485886046581620800) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 108861583835156) (lf 46734814781461) (lf 46734814781461)) (lf 2089087)) (node (node (lf 10134659219) (lf 864785690750451752) (lf 10134659219) (lf 10134659219)) (node (lf 434205) (lf 1103478674856214536) (lf 434205) (lf 434205)) (node (lf 16711885001) (lf 972886383511928902) (lf 16711885001) (lf 16711885001)) (lf 3244331)) (node (node (lf 86871821664394) (lf 8855392013067104190508) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 134702523777060) (lf 117111747289221) (lf 117111747289221)) (lf 1859683) (lf 3539321)) (node (node (lf 29140078370853) (lf 1144031961552699444) (lf 29140078370853) (lf 29140078370853)) (node (lf 182524098199564) (lf 7453223270889304653832) (lf 182524098199564) (lf 182524098199564)) (lf 17114718383) (lf 1026920779927552054))))) (node (node (node (node (node (lf 548869) (lf 1116992772475125814) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 1035951066443415604) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849541) (lf 7453232278088559411208) (lf 121509793849541) (lf 121509793849541)) (lf 24696987758)) (node (node (lf 1155211) (lf 131948911951900) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 8265096213702441074752) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 91269531746326) (lf 119311307530437) (lf 119311307530437)) (lf 140204310388959)) (node (node (lf 12013723795) (lf 1144008871808172072) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 1103492968507588616) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275482) (lf 14497022040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309873)) (node (node (lf 18143888236557) (lf 8486466138791496826924) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412634141899923931268) (lf 16443015204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369789603) (lf 3383707))) (node (node (node (lf 1597579) (lf 1035937874518523976) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 9150485880549023481910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 8191237149027105013768) (lf 1827023) (lf 1827023)) (lf 2023635)) (node (node (lf 918828891648401546) (lf 117653516009500) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607889) (lf 9371909869724328706120) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 96767761055776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251)) (node (node (lf 10256777031044682629126) (lf 136347495383080) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 1103464382010146836) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 122060286967896) (lf 15101305037) (lf 15101305037)) (lf 3162443)) (node (node (lf 6375596055) (lf 1116992771199516724) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 16443113520) (lf 118210990497987) (lf 118210990497987)) (lf 1892455) (lf 9328607260))) (node (node (node (lf 10000343173) (lf 1144037459715145824) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 9372062982216054931510) (lf 11611234467) (lf 11611234467)) (node (lf 15101173905) (lf 90169349013516) (lf 15101173905) (lf 15101173905)) (lf 8523800631)) (node (node (lf 1302663) (lf 1144024264971190300) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 8412724220483030745172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 12349390886) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 12416376981) (lf 1026943867054456872) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 1103473178237517846) (lf 14161584323) (lf 14161584323)) (lf 123710025162911) (lf 3342687)) (node (node (lf 53330676293649) (lf 981890277923356724) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 16443293766) (lf 48933166948361) (lf 48933166948361)) (lf 16040878251) (lf 125353386082344))) (node (node (node (lf 1368199) (lf 954857684640038940) (lf 1368199) (lf 1368199)) (node (lf 96768634421388) (lf 1035945568885194810) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430150867) (lf 7010456383720266088468) (lf 14430150867) (lf 14430150867)) (lf 206716307161176)) (node (node (lf 1187981) (lf 1026943867054456860) (lf 1187981) (lf 1187981)) (node (lf 16711688377) (lf 9371981940512506298464) (lf 16711688377) (lf 16711688377)) (node (lf 14564384981) (lf 12349472816) (lf 14564384981) (lf 14564384981)) (lf 3293467)) (node (node (lf 14564139145) (lf 1008900880973905964) (lf 14564139145) (lf 14564139145)) (node (lf 117111478853827) (lf 16442933274) (lf 117111478853827) (lf 117111478853827)) (lf 53332690018337) (lf 3457393)) (node (node (lf 3422871587) (lf 1008922871206674484) (lf 3422871587) (lf 3422871587)) (node (lf 13893214411) (lf 7969660047360073564168) (lf 13893214411) (lf 13893214411)) (lf 16175194319) (lf 126452897726516)))) (node (node (node (node (lf 548899) (lf 126450682773515) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 1117018059967332404) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832738445) (lf 828759097586614280) (lf 14832738445) (lf 14832738445)) (lf 16175194289)) (node (node (lf 1155085) (lf 864791188308672540) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 107762206408726) (lf 121510330671253) (lf 121510330671253)) (lf 140204243271902)) (node (node (lf 7748434236364146507923) (lf 117653515960360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372719) (lf 1103512759717183496) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733373595) (lf 7969876249829001691198) (lf 121510733373595) (lf 121510733373595)) (lf 3522871)) (node (node (lf 18143888187405) (lf 9150593961442522431532) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1103489671985922086) (lf 1630279) (lf 1630279)) (lf 1859779) (lf 9059926027))) (node (node (node (lf 7158066364012550996100) (lf 1008922873824018516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 8855392018564662329398) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 118756383326216) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 647185) (lf 126450682773532) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 9372062992111659581512) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 828753601907441700) (lf 122610110881943) (lf 122610110881943)) (lf 3178761)) (node (node (lf 10671546515) (lf 918844280247222312) (lf 10671546515) (lf 10671546515)) (node (lf 106115288670369) (lf 1103473178103300116) (lf 106115288670369) (lf 106115288670369)) (lf 53332690034775) (lf 3391829)) (node (node (lf 12819112095) (lf 112155286782004) (lf 12819112095) (lf 12819112095)) (node (lf 118211393151171) (lf 134705074077790) (lf 118211393151171) (lf 118211393151171)) (lf 13208400238163494748198) (lf 125353386082332))) (node (node (node (lf 11074117765) (lf 94560953106460) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1035933474257109050) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174882961) (lf 828755799320117260) (lf 16174882961) (lf 16174882961)) (lf 17114800375)) (node (node (lf 1695903) (lf 1008922871206674460) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 9150611997831264501844) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 8191237165519779430438) (lf 53332287348809) (lf 53332287348809)) (lf 3178773)) (node (node (lf 12416376969) (lf 819749693805723692) (lf 12416376969) (lf 12416376969)) (node (lf 14161633475) (lf 1103490770423824406) (lf 14161633475) (lf 14161633475)) (lf 140202699612375) (lf 3490145)) (node (node (lf 10625756967207516209168) (lf 1116998268757737524) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 110514274869385) (lf 16443621486) (lf 110514274869385) (lf 110514274869385)) (lf 15973761194) (lf 136348770959400))) (node (node (node (lf 9740205138888510980100) (lf 1144008871808172060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 1117015860944044090) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 96766955749396) (lf 14698602707) (lf 14698602707)) (lf 136905775325369)) (node (node (lf 11879587985) (lf 1117018059967332380) (lf 11879587985) (lf 11879587985)) (node (lf 483381) (lf 1103458883646619656) (lf 483381) (lf 483381)) (node (lf 16711885015) (lf 118759067680816) (lf 16711885015) (lf 16711885015)) (lf 3277089)) (node (node (lf 972878684649324680) (lf 8412580083304722071596) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377182403) (lf 134702523744288) (lf 125908377182403) (lf 125908377182403)) (lf 15101321437) (lf 3252619)) (node (node (lf 12013838499) (lf 1144030862041055284) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 5903651732698609958920) (lf 13893198019) (lf 13893198019)) (lf 132507192058031) (lf 136348502523956)))) (node (node (node (node (lf 1204357) (lf 1008911878707740736) (lf 1204357) (lf 1204357)) (node (lf 25841275035683) (lf 1144050653250650164) (lf 25841275035683) (lf 25841275035683)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 81000834017446539126980612) (lf 1026920777309929500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 9150503904843137646664) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 828750302701420570) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 10182836931262867980292) (lf 136347495333928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117023) (lf 1103472078054785036) (lf 140200686117023) (lf 140200686117023)) (node (lf 999920078253867162) (lf 8191327254005001420868) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195205)) (node (node (lf 2214846491) (lf 9371981911925203976236) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 16443031590) (lf 56630151028807) (lf 56630151028807)) (lf 195719848542276) (lf 9060024348))) (node (node (node (lf 2483101701) (lf 1008923973335646294) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150548930943806783542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214409) (lf 7010429357724455305228) (lf 13893214409) (lf 13893214409)) (lf 2007253)) (node (node (lf 1187979) (lf 963875879145439260) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 8265105227498765598796) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 828759099465662500) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 14429708439) (lf 1026932871938015272) (lf 14429708439) (lf 14429708439)) (node (lf 106115624206496) (lf 1103489670777962516) (lf 106115624206496) (lf 106115624206496)) (lf 69825364451415) (lf 3424599)) (node (node (lf 14966579355) (lf 123151745237044) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 16443228222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135805189808295) (lf 139646432673803))) (node (node (node (lf 13221798021) (lf 117653515862044) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 963880277192015930) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080977173958426768) (lf 96766418878476) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 17114783975)) (node (node (lf 2214731789) (lf 1144030862041055260) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 9150593984532266614870) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 111061815083046) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 12416458901) (lf 963864884029063212) (lf 12416458901) (lf 12416458901)) (node (lf 46734143692867) (lf 1103512760656707606) (lf 46734143692867) (lf 46734143692867)) (lf 140202699579599) (lf 3506533)) (node (node (lf 15100813457) (lf 981894675969933364) (lf 15100813457) (lf 15100813457)) (node (lf 13490495625) (lf 6493884492663606050824) (lf 13490495625) (lf 13490495625)) (lf 1957999) (lf 100064886702132))) (node (node (node (lf 9731907717) (lf 109955995041820) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 1144050653250650170) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7969876226739257507860) (lf 14698569875) (lf 14698569875)) (lf 136905573990584)) (node (node (lf 1543675923) (lf 1144050653250650140) (lf 1543675923) (lf 1543675923)) (node (lf 532525) (lf 1103472077786349576) (lf 532525) (lf 532525)) (node (lf 16711885013) (lf 972885284000301124) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 7896161321232462676012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 1103500666699710496) (lf 117111478853765) (lf 117111478853765)) (lf 15101304993) (lf 3449251)) (node (node (lf 15235080355) (lf 1035945568885194804) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 87970057289736) (lf 1679437) (lf 1679437)) (lf 16040911055) (lf 954863185621057590)))) (node (node (node (node (lf 1335431) (lf 954873081225707592) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 8412580088802280210486) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731143) (lf 12349145096) (lf 7449731143) (lf 7449731143)) (lf 2007267)) (node (node (lf 112711552835717) (lf 105557411708956) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607919) (lf 9150539933640156676168) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 12349292570) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 14295408773) (lf 1026920777309929512) (lf 14295408773) (lf 14295408773)) (node (lf 1144019871287591070) (lf 1103489670241091596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305051) (lf 111063962566726) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 2080595991) (lf 963870381587218484) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 1103486374122078256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 134155788370116) (lf 100064618266652))) (node (node (node (lf 2483200005) (lf 1144031962157006934) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 9150593966940080570422) (lf 26940786647049) (lf 26940786647049)) (node (lf 16175079631) (lf 828750301761896460) (lf 16175079631) (lf 16175079631)) (lf 8121147479)) (node (node (lf 1695889) (lf 981894675969933340) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 8265105231896812109908) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 93469628776486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301)) (node (node (lf 118209782210711) (lf 1117009263874179112) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033730115) (lf 16442884116) (lf 5033730115) (lf 5033730115)) (lf 140202833862875) (lf 3359067)) (node (node (lf 8191210140627843104918) (lf 136347495383092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 16443277380) (lf 1646665) (lf 1646665)) (lf 1108012517094375590) (lf 109960223064104))) (node (node (node (lf 319495) (lf 139646432772124) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1008922871206674490) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 108861046964236) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 3288604689) (lf 1117010363385823260) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 9371981935014948159574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987481672) (lf 96768432144426) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326231)) (node (node (lf 14564139157) (lf 1144008871808237612) (lf 14564139157) (lf 14564139157)) (node (lf 55531042054213) (lf 1103486372645683226) (lf 55531042054213) (lf 55531042054213)) (lf 9371954918371161194654) (lf 3285391)) (node (node (lf 1335331) (lf 1144024264971190324) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8190984947447971807240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503521126143398363182) (lf 109960223064116))) (node (node (node (lf 106507) (lf 119852807651356) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 7822338327135587500096) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 118757188632596) (lf 48933972254741) (lf 48933972254741)) (lf 69826438225983)) (node (node (lf 10403094675) (lf 954857684640038952) (lf 10403094675) (lf 10403094675)) (node (lf 368669) (lf 134702523547656) (lf 368669) (lf 368669)) (node (lf 9150593986187843240136) (lf 999907981276201030) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3309867)) (node (node (lf 119857371897994) (lf 9150539918246993887276) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907840311429) (lf 1103486373316771876) (lf 125907840311429) (lf 125907840311429)) (lf 6913040483) (lf 3187075)) (node (node (lf 55528357437477) (lf 1008926169741606964) (lf 55528357437477) (lf 55528357437477)) (node (lf 182524098150412) (lf 90169080578056) (lf 182524098150412) (lf 182524098150412)) (lf 140203773452495) (lf 1035927978913873974))))) (node (node (node (node (node (lf 286731) (lf 1144014369970962486) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 1117015860944044084) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 7969741112153366380552) (lf 112713566560397) (lf 112713566560397)) (lf 202317723713584)) (node (node (lf 1269899) (lf 136347495333916) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 999900282413105174) (lf 117112149942421) (lf 117112149942421)) (lf 140204310388927)) (node (node (lf 14161207443) (lf 100059182432296) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 1103500665089097736) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558295504352788506) (lf 14899675230) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 2214830107) (lf 8486484153190006341676) (lf 2214830107) (lf 2214830107)) (node (lf 8412670170696942895236) (lf 1103475378334548006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892579) (lf 3441023))) (node (node (node (lf 1335443) (lf 954875280248963148) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 7896161326730020814902) (lf 100617059360931) (lf 100617059360931)) (node (lf 1958095) (lf 108860778528776) (lf 1958095) (lf 1958095)) (lf 2023603)) (node (node (lf 918828891447050372) (lf 119852807700508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864788446912544912) (lf 9150593976835685220424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 12349341728) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 139646432919592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691389105) (lf 1103466581033435156) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 130856380121176) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 6375858207) (lf 1144014369366392884) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 134702926594110) (lf 127007083520195) (lf 127007083520195)) (lf 61029808136231) (lf 109960223064092))) (node (node (node (lf 11074084997) (lf 1035953267949748324) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 954868679756480570) (lf 11745452195) (lf 11745452195)) (node (lf 16174915729) (lf 7231871351402665394188) (lf 16174915729) (lf 16174915729)) (lf 7986798679)) (node (node (lf 1433735) (lf 1117004865827602460) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 8486511196778003169364) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1071957877524906022) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 10805764233) (lf 1117015860944044072) (lf 10805764233) (lf 10805764233)) (node (lf 15235326147) (lf 134702523662358) (lf 15235326147) (lf 15235326147)) (lf 140202833862863) (lf 3375457)) (node (node (lf 10625612834976808796176) (lf 1008911876090232884) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1477229061188665412) (lf 16443326538) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 16040681643) (lf 125353654517800))) (node (node (node (lf 1630343) (lf 1008900880973791260) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1080981565829988410) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 828750302298767380) (lf 14698586323) (lf 14698586323)) (lf 25233924214)) (node (node (lf 10805715081) (lf 1035951066443415580) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 9372063005305799114848) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272279) (lf 104465416306736) (lf 15101272279) (lf 15101272279)) (lf 3178785)) (node (node (lf 828750302433935496) (lf 1144008871808286764) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125907571876035) (lf 1103472079396962336) (lf 125907571876035) (lf 125907571876035)) (lf 193520556818520) (lf 3482023)) (node (node (lf 6644097059) (lf 1026937269984591924) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 81372987424776) (lf 120410282221763) (lf 120410282221763)) (lf 16175194287) (lf 126450682724363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959418) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1144039658134208564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 7231916385199915925512) (lf 121509793800333) (lf 121509793800333)) (lf 16175186096)) (node (node (lf 42334217805837) (lf 954863182198259740) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 9150611986836148224064) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 108861718052886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204243271870)) (node (node (lf 1220629) (lf 123151745187880) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 1103463281961631756) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 108864402407486) (lf 122610245001371) (lf 122610245001371)) (lf 3162431)) (node (node (lf 2214830101) (lf 9371954890327439704108) (lf 2214830101) (lf 2214830101)) (node (lf 47833655337027) (lf 1103490771497566246) (lf 47833655337027) (lf 47833655337027)) (lf 1859747) (lf 112159246352395))) (node (node (node (lf 1089541) (lf 1026937272333533268) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 9150539923744552026166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 122054918258696) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450)) (node (node (lf 385055) (lf 131948912001052) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 7896161338824648720460) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 91270471270436) (lf 135804250415303) (lf 135804250415303)) (lf 3211529)) (node (node (lf 12282159251) (lf 954873077803057192) (lf 12282159251) (lf 12282159251)) (node (lf 869299194036617376) (lf 1103475377126588436) (lf 869299194036617376) (lf 869299194036617376)) (lf 69825498701915) (lf 3424597)) (node (node (lf 14966595743) (lf 116553870164020) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 2007224) (lf 127008023044291) (lf 127008023044291)) (lf 131407143526599) (lf 126452897726492))) (node (node (node (lf 13221601413) (lf 3489988636) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1116998268757737530) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079569) (lf 93467883945996) (lf 16175079569) (lf 16175079569)) (lf 16712130791)) (node (node (lf 1695919) (lf 1026937269984591900) (lf 1695919) (lf 1695919)) (node (lf 135802102669463) (lf 9371981933915436531796) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 107763280150566) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 14563860617) (lf 94561892728876) (lf 14563860617) (lf 14563860617)) (node (lf 15235375299) (lf 1103500666028621846) (lf 15235375299) (lf 15235375299)) (lf 122610245099679) (lf 3514795)) (node (node (lf 12953329823) (lf 1144019866924613684) (lf 12953329823) (lf 12953329823)) (node (lf 14564270279) (lf 5682227753418909384712) (lf 14564270279) (lf 14564270279)) (lf 15973564586) (lf 94567328546860))) (node (node (node (lf 79791760605864921497911300) (lf 100059182432284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1117018059967332410) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 972878684514615316) (lf 14430134467) (lf 14430134467)) (lf 136905708437720)) (node (node (lf 1319057) (lf 1144039658134208540) (lf 1319057) (lf 1319057)) (node (lf 483373) (lf 1103463281693196296) (lf 483373) (lf 483373)) (node (lf 123709622493385) (lf 122057602613296) (lf 123709622493385) (lf 123709622493385)) (lf 3162407)) (node (node (lf 972878685320429704) (lf 9150449846254446313516) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111747322053) (lf 1103486373048336416) (lf 117111747322053) (lf 117111747322053)) (lf 15101321433) (lf 3375481)) (node (node (lf 15235063971) (lf 981902372551442484) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 7969687068957837836296) (lf 14698537163) (lf 14698537163)) (lf 140203907735759) (lf 136348770959412)))) (node (node (node (node (lf 1335429) (lf 1035933476472012864) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 954863182198292534) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 81000834017453136196747268) (lf 1035927976698888220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91882494649641645491159056) (lf 7896161336625625464904) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834291348) (lf 7010483408616565243930) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 139646432870440) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200551833775) (lf 1103473177566429196) (lf 140200551833775) (lf 140200551833775)) (node (lf 999920078253801626) (lf 118760409858116) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162439)) (node (node (lf 2214846487) (lf 9372062976718496792620) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 134702523826218) (lf 56630687899719) (lf 56630687899719)) (lf 195719848542244) (lf 9060122652))) (node (node (node (lf 4630585349) (lf 1026938371845161046) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 9371909859828724056118) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174932173) (lf 828747003226963980) (lf 16174932173) (lf 16174932173)) (lf 2023543)) (node (node (lf 1187975) (lf 1116998268757737500) (lf 1187975) (lf 1187975)) (node (lf 100067571941522) (lf 9150548943038434689100) (lf 100067571941522) (lf 100067571941522)) (node (lf 122609976533143) (lf 7231916400593078714404) (lf 122609976533143) (lf 122609976533143)) (lf 3326217)) (node (node (lf 14429905047) (lf 963886874261880872) (lf 14429905047) (lf 14429905047)) (node (lf 106115221553312) (lf 1103490770289606676) (lf 106115221553312) (lf 106115221553312)) (lf 105784551419033653416149022) (lf 3178841)) (node (node (lf 12819095703) (lf 125351036928052) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 1103490773510832196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108016365720846534) (lf 94567328481320))) (node (node (node (lf 1105927) (lf 123151745089564) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1008916274136809530) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069697327248) (lf 12349177868) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 17114783959)) (node (node (lf 3288473613) (lf 1008923970718318620) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 9371954913417183887446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 118758396592166) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 14563942549) (lf 1008900880973856812) (lf 14563942549) (lf 14563942549)) (node (lf 55530236715075) (lf 1103469879971020826) (lf 55530236715075) (lf 55530236715075)) (lf 140202699579551) (lf 3457383)) (node (node (lf 15101075617) (lf 1008916274136809524) (lf 15101075617) (lf 15101075617)) (node (lf 14564270217) (lf 7231754255613330292744) (lf 14564270217) (lf 14564270217)) (lf 69826572574823) (lf 9060171828))) (node (node (node (lf 13490004101) (lf 112155286732828) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 7822320312737077985344) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369477) (lf 107762072190996) (lf 48933972369477) (lf 48933972369477)) (lf 2007261)) (node (node (lf 1812111379) (lf 94561490010152) (lf 1812111379) (lf 1812111379)) (node (lf 532509) (lf 1103473177297993736) (lf 532509) (lf 532509)) (node (lf 15101272265) (lf 999906881764573252) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 8265096202707324796972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 1103503965234642976) (lf 125907571875973) (lf 125907571875973)) (lf 15101272225) (lf 3473785)) (node (node (lf 15235113123) (lf 1080981565829988404) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 963870384875814966)))) (node (node (node (node (lf 1597575) (lf 963880280480464968) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 9150449851752004452406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 7969849198544423469064) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 774698310208405636) (lf 109955995090972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 9371900862525073948744) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 7305793443383040573466) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 116558232961156) (lf 1144014369366392872) (lf 116558232961156) (lf 116558232961156)) (node (lf 9371810785588483047582) (lf 1103490769752735756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832853205) (lf 118760544075846) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 4228112411) (lf 1008906378532012084) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1103489672657010736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 134155788370084) (lf 3892543495))) (node (node (node (lf 4630683653) (lf 1144031962425442390) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 9371954895824997842998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101173961) (lf 7010483400919983849484) (lf 15101173961) (lf 15101173961)) (lf 8121147447)) (node (node (lf 1302667) (lf 1008916274136809500) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 8412679184486756958292) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 828759099599880230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 7896026205551422750854) (lf 1008923970718318632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 1103512760522489876) (lf 5033746499) (lf 5033746499)) (lf 123710025195679) (lf 3391835)) (node (node (lf 1318945) (lf 139646432919604) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1103512763743715396) (lf 48933166964805) (lf 48933166964805)) (lf 1108016365720617126) (lf 116557292929064))) (node (node (node (lf 581639) (lf 94561490010140) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 1117009263874179130) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839167571) (lf 118756651761676) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 9731940489) (lf 1144031961552699420) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8486511200076538052698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 12349423658) (lf 123709622509781) (lf 123709622509781)) (lf 3162395)) (node (node (lf 12416458889) (lf 7896026213243641315372) (lf 12416458889) (lf 12416458889)) (node (lf 55531042086981) (lf 1103489671180615706) (lf 55531042086981) (lf 55531042086981)) (lf 9371954918371161129118) (lf 3309935)) (node (node (lf 2617548835) (lf 963882476215304244) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 76974940848136) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 110621361578709332299202606) (lf 117656804573236))) (node (node (node (lf 221195) (lf 123151745187868) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 8412634137495366893632) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 122055723565076) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1720444884563640414)) (node (node (lf 12013707411) (lf 963864884028997672) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1103486371437723656) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 13289062470) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 119857170497674) (lf 9371900847131911159852) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182341) (lf 1103489671851704356) (lf 125908377182341) (lf 125908377182341)) (lf 15504023779) (lf 3219847)) (node (node (lf 55528894308389) (lf 1035947767908483124) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980293) (lf 6494001586253917896712) (lf 13758980293) (lf 13758980293)) (lf 140203773452463) (lf 1035927979182309430))))))
set_option maxRecDepth 524288 in
private def p22749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b42361c77d0d851a563be86948e9b1df43ad47258efa1c923a2c74f0e991cc63a787308e871d9c3ab47238ece1c8a30cc7850c311c4e38987448e771c4c39d47398e861d7a38ac75d0e711bb63ae86ec8d331dfc34c469d8efe1c5230cc7690c31003e34e800e8d371a6c00746998d32003a34ac695001d37a606c80591bd1367e02e8d9e9b7303e402d8db89c4f06547134dd980ca37626bdc0891af535060338d409a7f03ac69f4d5981de35621f9c08b07e5029e04280a681470214051459f8c66167a116c065045908d6032823484630194118422f80ca08ba119c0650465092604482489a7b022469e44918c6a12421dac067076904fe031813e81430214050409f810a027a052c0850149168e31985a28b4318cc2d044978c6a125a249c6350925123e31a848e892b18d424a407b80c201ea338c6310ce119ce318867282f7021c0bd417f810e05fa1dbc067076d0ee603383b88767019c1d94e2d8c9e35fa6b2c3491ac938ae0238d529a5b01946964de99bd201aa714c24b040d389e03f80f7030605d238fc58d005919be06d871e89d313a4328866e9c4b09b406e83250525378e0cf805d057e378a6afc5711abd0eee03383ba9c47178c3494e2181de1152388c7430e211b7e3be86de9c3f03d40914e1d80520e2270dc087036a382270cc029002a0f541c34e1783fe34ea70ac1ab01a1384e01583889c2307a41064e0f875612fa364c061008e01ea059c6c9016538360788e0b88460342704c0f11c0f109406846a38d460252702c88b060e2272701c7170d591bbe37780b29b3f09c46cf47198e321c9e3bf87269c03022413d80d08cfb0a8c06845398cfa14e26e0c0b31b8204926ffc06504fa03426fec1d706691bd615f86f49bf700c404a4df98d621bea363c0b30d8e1ac403746cb8d9602ca6fbc059024937d618081c68d871b0c059476b8f021dac30c4919860624626f9c059047200d40354dc78d621c0a6d4c0d9047609ac37a45df832602e4065867d0bbe0c2c301832305551bd602c8dc70e861bd410f8009000636a26e3c0590d6a1b6c6e346ef8dde088a6d9c00f016636cc34c46fd8e861bf26f8c1eb04c11c8638987209bdf0bb444f46a38d4602ca6f6c04d04b237ae0f582068d8b1b140594de99b7a071a6f3c05901a602440368de58d621af26f1c0f9024508fe174823e9bc3118c29685049b2f01946cb431d84fe0c726efc46108fd3776040823e8d831bf43a186c09bb7038c12d82a69bb309f41164dd78e7e1412354c6a90e61365e13e8d9688b7116c2b44dd58c72199a39fc7810e7d1dce3ba87728e5b1e043964dd38c8614c43414dd183660c823c1c7850f063642367c6cf0efe1aba6e7c42701a13736219855e9b970bb44304dbf85da2572378c76d0de136f637586b18eda1ac238fc05d047600cc03546bb8efe1aea37cc77f0df11bbe6df86f08d471b0c3be86b8852b035c12982948d431c8405986a30d951a5e37786f50d2e1a84356871f1b79372636380b29b7b36f4037471b8eda1c6a6e3c06b0002048a6e2c09105261c0635d877f0e01370e045842101a11a7e34f80b28daf1db436b4dc18dae36fe3b686c68d3f1a7c36447058d421c126dec00507351b4e3be86d29b77016c01a80d91b3b01ac0598d9d0d591b8e1448065059208b236cc75d0dc51a7e34f86d9024536966d286ee9b7306740914db785120b6a6dac77d0ddd1b863bf86e08e2f1df438b4db38efe1b126d8c32b063936be37381c89b5b03740e380b31b3a1b9a0bec08702f936ae05c82a68de71b643ae86f29b53048c0358da78da636963be86ac9b471ba46d0c77f0d9d084635086f48413082400b82109b3f078c10f46ff852602cc37f8d9d8efa1b0a6cdc0b901760c826ccc0650512365e0f4822c8ecb019414481e9045d1a9e35387649a9701246a54181810e0602340c6390d0136562f4868e8e1b197c170813705660b62355c4d91af10dbe31a836f0a4e123a0fac6ab0e1907ce0f981f50c5d1aa635487789b2704dc16d4d918c721a0a383c7810e0d363e32383970945363631c86689b17359c0164d898c8a1a0a384c7850e11361e23084809b0b148433c4d838ca213b46bf472f8eea1cba6c0c0ef066d082e028820a8e7b1e1439e4d7f8c6219ba352c6a50e160b0a399c7850e6535f6152829d01a135ee14282489af319946bbc56708b71dcc3ba874a88a3114405e845a8b3b18cc2ce4d75899235ce22f847e9ae30054014838289830d24260470f8efa1c3a6b7c067076a196c1d94d6d8e3a35ae3ae86d89ad3030c064802c9acf07b40f7862e9acb019c21483b29ac710cc0684d618c4618a425e4d5f884a35760d7855a9ab702dc06281da8ceb18c433a4d598ae2355e21284589aab032c0ed4d5380c203a403d4d5185021802260c08b08520fca25dc4c10c4a12ea6a7c5750cf135362b686789a87022c1a18d428abb108c03383c906820ed22acc55d019a156269fc4231a7d352e03080eb07aa01ea6a4c1af0ae2351e212855e9a8b018421183d10769350e1ff842107e5350621183d1076534fe1e884589a7b07c41244d3b8cce165c69cc7710ea31e043a84d378c3e34d629286789a6710e422580d08d03199c340876f1a631e143c14d2f89b219aa235c46908d600b2696c1f1050608d2695c4630a0534a62668397078d) (q (ReplayFast.packedGroup 6 0x3bf6044828501a13bee11d8c4a9de70a2411646cf878a11f403686cf022d3bbe34c86ae9b83016c6e04dd38cba18ba663c26903c209341204861819e02f4117801700f51e260d88103027d1d86255842f07710e2e214838a863706cc142831a8e5f15e427b845486df1934329872f06de0bc417687611df6218443f47618c9a194c397836f05d60bc417686510c9e189443982ef05da0bc442f82e505e20bb4444888310f621bc29883091ba61e243c586a70e8a1d8419b8331037e073c0e98ef30ad20c8443c84c5099a0a14249849110ea149c7844761851e0a84782888486df193466382fb0ec20dbc4594cc78c9a194c3978f0110c226fc1b789b490c30b9427c81d702d60ccc19b81b704fe0c823b0cf0105f63bf4454436f86de0bec17c886106de0bec78082e50c9e3bbc32986510c9a22942988761066e0cc40df82ff1de63bfa3b0c88b05420a6445788510466175c10d8cc3198e10cc6a8436f9e020b94327872f1dde194c328864d0c6e18944d8853110e20bf44a7836f06620a8478389bb0ec2175c77c436f90e20bf44a7853105fe374c3c4878b0d4e1d147838337037e073c0e985691de60c8426284cd135e0a144d5849306de3c26130837501413c1e14782a113763c162eb86069e07186c33c4f019e020bdc17988709e0326a417d889c9df334c433f472f8e5e3be478089a905ee21c2780c72f1df20bec179889c92cf26fc17c89669df30b94397810f0ca2193478082fb114a22cc77e88a91df23bfe77f88a29dfb0b9477e4f0185ca1cbc08786510c9a26fc4d88f01135e3be477e89b49e030b9477f472f9df60b943978eff89ea19d2397cefb05ca0bb4178810f0ca61944326888910f621bc43c83090e5e21fc77ec4f90ce93bee17682f105d621ca77cc72f098e14c477a82ff0e5a0ccc3a481bf0ad13bde2be85969deb117c26384808e5f117c3974ef3898e14c46e985690e8a1e2a778c2f111051cbe2638dd309021cbc3c34eef93720bec4564eed8a3a19e2775c523091d3ba623685149dcf18a42ce4ee588ce123a771c0e508ad0e2e1a483b487030e0400c838a9dc31a9c3054edf86860e0a76ec52f0ad13b6e28f846709213b6639687510b2a185423f4ed788be1cb423f4ed588ce1252769c1370cbe130a768c65f05b13b3e23284929d9b14c42678568868b18a42cf859d00aa0d141c14ecb88ca1242764c3790b413b1e32f813705b13b162c085ca9d8714841f585129d83197c09b84e509793afe1b9859c9d7b16140164ebb8ee219a275cc5211d6f18cc33c4eb58b0a160c0164eb3837e15aa33ec29b0cf93ac62f880d09d5f0a8419a480d8b02167a3f3c7e705da2032756c08300fa0fea755c425089e03426e8c2851ba1001e6e480070441106604184190d853aa604280e101a13a9e290851887970d041e583b29d4b071c72580909d47013c0504ea180a2083272cc0ef1cb13a7e1cd8e9d9c0601ba74dc1af01de381a74cc03900b6035474a875f1d2f1b4c35c4e95831a0242749c63304193a462c385ca9d1f010c0504e8d8a9611b42894e8b8362040c0bd4e898cae1a3a743c0911c960722742c1a3057e048a3bfc0db047609c40f1877e9d0711b428e853b0a2537de13881e31bed3a060bd817d0216144a73fc5730cf11c7e2c7871e9cfb149c73dc6350cf139e611c8d9e9cef0afc6f186f3043d39d621183b49ce70f3c1dc4e718bde1a32737c27f01da0cac1534e6d84960822735c52d039139a6140868e9ccf077c6f98da5043d399603181b701a1398e32b85430d2139862fc868c9b5f1b4c6d74e5f8b02167272ec5e30b9d38560318e149cb7033c2294d4f81da353c2294e598ae2076a72bc27f037638226b1c1bb1ac5395630085870ba1394e270846506dd394619d83989c9f17940684e4d8392024c725c6bb0dd139162198e449ac70a346b14e498b021742723c6d10d7939163458e369bcf1ac436886d71bce01b2721c03100d53906015820c9c7f108c1d94e3d8846114a71dc0e5081a028271cc341070538de14686009c6b11f408b477f849e00c43bf4e339ace083a718c43106820ed2717c4230775387e32b868c9c1b1a2c146831e9bf703e40ca86bd0d7e1b5c3768123038e0af4191831a8efb02443be86bc8147039420580a29bf30d041c34df781221b041204de7822e13240924dc59bf201ba6ddc52503b536a61a383450c5d1e166d38db88f03195c2a1868c8eff090437d877d8d6201aa3bac7450acd1db606b803b04a61db216ec0ef08a50456176811485af0b5c31382dc8bbf107c2ef476d80fa3712351c07d0d451bbe02e86ee8d2f017c34b4769832e36ea11fc081047d14e620f85388ecf01f46f3475f832e387a3aec0671c191d6e0cb8df68eaf065c6d4475380fa37ea037c05900dd01ae02c806a80e30164038406d80b201b2039c05900e505d603f8174843f017410f409580fa025204bc07d012d0906040824082ef01fc0bb439d80be0e721cdc05f0735024603e809087bf020c1ef439980be0e621d0c05f07410e7e02f839e844b0174112422180ba0882111c05d044504ae02d812a824b016c092412780b6049a094c05b0251048e02d812287bb020c1ee409380fa024a1f0c08307c113a631884e88e6b1dd439a470b8eea1c2a3a7c7750ea51ca63c087288d371db434d46d18eda) (ReplayFast.packedGroup 6 0x1cf42828183022a389a328c6570ca11e4e28f86788f171e2c5e8818917d91e2e0c68183179d1dd60498e47022d1d1e00680031d3d13ee150833689eb07fc5fb41c1838213ec27a8d7e8ce719cc26384d3103d19ce41084c9106919b626684d30f821efc328c06700c6119425f44f58192031432884f489f7070469284fb00c6324a27dc4fb093e193e0338d2089f713ec17280630382019c25d864b90260bcc3ef44fb838213ec0318067097601946818cfd190e330c24f86730c9e194c321c8390fee086c3e044fb819203143398f1f09eb19342b041c5819202dc6c2845283830714262806700ca13ec27a84ed0f160b9433682e302ba058c3de81c10c861f142df864b0baa20f441a86450ee9192e325806700ca16fc2ea874710320bcc3f847478eea205417987e08c87019c03287f90fee201c3fe86430b7e159c2ea8ef90e8d07062d281c104361fe43fa88110fed1e2e06281c5019213b42b0878b09ea131433886370c9e1e4c3d38397108220c42b387490e5a3bd43d781110fc91e9e27a84fb098a207441085670e921cb477a87a702221f723c9c0c501921584032883d106a20e42b387471a6219fc2d38cd88f17019c67e47758cfe1d2e3ba878a8e1708dc609464980ce01942f485be8947102433c439590160bb43f04305847608e465a41c58c9a19c427684f509f6193426280c9016e019c03282e505c605740b187f30f920706032806103822094420883110721ff422f864b0ace1d243a5872d0e6a11fc25183c118110706033806500c6205c40f88350f261fdc40987df0c920abc6518c8519a631ac2b381c5038203d41ca874b1b821c2c18282c0902f205c410881d102320442b3481780ce01941cb8cd29023117c3a587351b1e204417987dc8fe71ef440b87c504361fcc3fc87f71eba1fd240bc0c9016e019c03287c98b7e17a422c47c5902e0bcc3f247c380ce01947af47bd80ce01943e187c10f7a1efc22f85670e921d2c39687351aea363c1ae87c90f8a3d7e2bf85bc9ebb117c6c785670e661d1a7adc017045917262e385c90b6d1a5e34b82209eb30cec1df83989eaf09dc1104f5588620ed22e9c5870ba53296652823b19453d4e2fa85870b6d1bf61a183f28dcb196434746c18a9a0602004c1f304590006174824f0dca05d400080090d811b9637286d90dfa1afc11f800301211b0613486c08257067407c812a869f0d3c3174f4781be01ea799c4df1e663c940a08f469ea3018c03081d702d13d363b887510b293bde2f48edf8caa1a32717c4651c3b197c3174cbd9c5e0f6264dc6170575318e09b865f18c62122425c65906221a42424c46d0a260e2c261484786b61652402c1ad1df920061ae8ed88fff0fac20847fb8afe16723eac59f0b3a015476f47cf8b02090c2e647cd8cbe12e2281c52f0a051f2e1b3837700591f1e00a8e1c8ec71d8c7a68c648ec71d8c3e34607851e181a3e3c7d518c91d8e632876305da1fa23b1c21b0fde1d8c33880c118ca1d8c011822d017e19341908089010e32f464d82e919911d8e0608023045a1f3c79c87ef0ec620043e58f4f10911d8e3e7808b010a02243e687631c9217443e3826104c6173c2bd828f03f21754303874f0b2d1d8e3ff87cf0ec6199c3b88751011602140448e490ba2211c131857b03f2165a3b1c0c1004608b43e787ef1e9e20140458085011239243fd826104c60a3c0fc86071dee1d3e3a78762900b022c04485d50b9d1f360608023045a1fbc42588050f9a3d3e10d8cc49e9b0bb43dd47db821e0aea3e7c7cf0fb61f427a5ccdf18ae093c6724f4983ae0cca6cac6551b2931361298c4c8f9f0bbc3e74f4788ca150c32b84bc9e8b075c19b4f3f811602247248085004a004c7a24f378e6211fa633c5e10c1d318e27584bc9867319c631818518653cbe28e8f2e8fdf0b943f78f371e7e31927a2c411087e0e1a79fcf3f0f9f0bb43e74f3f8faa3cf479f828f0c7e3d0e3338ee19dc21dda7a0c08500260224011820d04c53cfe79c82ed0fd53cf6042808904c13cee277848e9e73021404482a104c13cde17787db85f21f6a79ac65b1c1d3cce29184df1d953cc618486808fff18fc31d87fe9e5f022c043853d0a2d138e27186511afd203e04580870a3e3cba3f7c7ef101d3cbe23385189e5b021404482629e57004c01182069e5302140098089004619e474982629e4f098c72ec0130046083264bc77b0ccd31a6236854d0a3530e604580891cb930d661a8c38987f075c7924c35986a31a40c48c3e8d4b1a943c34c399872325a3bdc1f50ef53c962a185788f37319417882ed0f353c8e29785049e4300c40368de50ea51f5617687d48fdf0bb43f74c6598ca1e9278fc6510ce53c7608887da9e37030405a82a898cb0bec3ed4c3998ca063461c4c358306061461a4f19850607c4117493384fa3c5a497c93b12660d6c4974f1783d208ba1f0c415067e0e8438c83e09e2b01740ef86949e2703b419682a69e23169c1cf4f0f8106105c3614f0d836605ea785c0ed1e1306b40684f0781da3c160d780d09bbb09ec12a8d3983d609223c1c7830edd20a62cc8d390ccd208e0318ddc9037208c40d835d1051208e1af835910453c063038eff8d4e1dda39dc73b0d6d377603384ba8b5f10c4346434b89560d2c34685af07691b0612780910d82377271ac03f1c69))) (q (ReplayFast.packedGroup 6 0x3a146788651194e1d7c0cb8bd104323722328c0c9016e15dc195881b08a508560318c8900ca331406380b700ae1a640f18217042a337c34f8255032e068c1538ca7065633c21efc355077a032405b80670d5a1c943f287f10dd215dc22983f507fe340420a833f07bd129e0d284a102490d56033882506aa1f9440981e700c60d54030810f02d90d561aa80670e6633ac5f0865106aa079c41284a701ea036c08783bd018a019c032805717ca334c68e826b0cde1ab43698e851a1e0ca472c8be31a412f9600f801107fe350c76d838297c706947874be182c60d525b0c253012119461aa882500ce058c32847338e660ef40648d4f065a206e3c686788f93034c37ac1a30de91e3606280b71b751cce0338bc486ab0d540338caa8dd3079c087806300c2059a1aac355032e129e0318067191d0d5641281e701b200cc1de80c9018a02dc033801b094e114c1fa86e90e66206c33c85270a4210240c087c90f1a1ea45b0835517c21af44228c5c97c30364019806700c6015c358806b191e2f4636b80f50ebe085c34d4b61818e0314033806318b2322c64f884501ea37ec35e8d0b0dae3a1240dc3bd00ce018c31987fd169a2edc58f80f5031a1dd41ae87ac8e67032405b83bd08a6019c206881a8dd3019c0328cd2894f20940f38be10dd6129c5b086b101b200cc033806500c61ba46418b8f01ea379c73f8cd08dd30364030810f00c637cc3748e7f02d11ba60338011003a3a4c5c044a7904a079c01986e90d76043c033806500c6018402b8bd10f1a05a426284f109ce13e43d487ab0f62117c31e86650eee1dbc3918733078e129c1ac835501ea211434c81e518912f862b1882501b207245e8c06703ce20945b0818d18b92d860c18067018a02dc00d8011014214942058b6103022f445db867897a302dc00880a10806149403383c517a2187c5e0856f0a252f4605b80111a6a02825b0c06716c219e2422c18d1089078e04081e30d312f3e01c884581aa024a419c65f05bd20b641684d9106520f601c8189022d202e00f80110a46202a41cc18d1c9920c601c80d50ee920be030806302d120960308067184d16fe29383791dce12520f3c1e70b7e20bc0308824905f16fc0308c1c8e330ef438c482582ba2f9a40bceff0c091fb6031806117d516fe41287ed102e16fa3f6c7ed00ce1f92413c253012920961e087ed03ce019c3f2815d18ed20861c184f108a5087e0ef821e902f05740f345ab8bae16aa354c6a90cd5204e1de88130ae61fca409c3bd019202dc22984090fe51fb61de87ed0fe71ff433c47ed877a079c00f8011091210241c1464f8c5a189c26141e7877a032405b801f0022193c0f387ed0fe610241c1852308a51fce03380610fe6305c1e28cf28fe70f0c1df8c148fdb079c32783bd00ce01846378c1919f61fcc1e08cf483cf193c1de801f003600440f385250a460e0c3f6811f1025204631e86688fdb006c008811f00ce01843f68be3078a31ca3f6c3c3077e2f820f3c64f03ce14ac41183bd019202dc031806108a6102429387ed102620440b482e51ab5204e033806117ca31e41e08c748fdb193c1de80c9016e1fb42294811877a19cc40b882a8f7b2c1c33c46519a260f1468f464f877a019c33c87fd10220e561ca8bc1078a2eda1cac3c10786345a0f3c3bd03ce0e5432887bd0c9e0f041e18821102615b468a48218f7a193c32883bd103f0f041e18679103b1ff45dc464f872a193c2b6806710372f1433c48198472399a40bc4d1099220ca40ac7831ba9204e00f8011091a202e29283828f7b0e5432887bd10163534408c06700c22c1c58183bf1601202e1ca87bd077a1ff46a648078be61a3a3fec01f002218d431983868fe7007c0088409091a0e0a3dec061185d19461ca81e700c219442b7815d18351c6640d882706b620ba328c39503ce19441e080670ade1c62328c39503ce15bc328471982ba33f2328c3bd0ae613c4328815d19ed194600f80110c333adc1c345a98382210c1cb85a90b4e20d433286510ede3be442244878782345a1cac4870729079e2df83bd019202dc3fe83c107861fcc63e8c7718fe15bc38c41e583ce079430c44878ac6121c3de87fd80c22f9a3dec56303821ef42438061183a0574243806118591fe62bf859e8fdb006c0088527023d1f863148623097d1c2e3858c088deb09d437a47bd89b21fb417d87b087430ef406480b707820f0c68b8d2508b2114c1fa83ff0742348a243c7f90fc21ff41de81c10192031405b80670036348422987bd098a136426984cd078a20ec4198d130ca2121c1ff855f02f63a9a3fec7f90fc20f041e187fd02ba345a3fec3c3077a1f843fc815d019202dc2298409179219e23fcc3bd019202dc2df83c10fe631dc38cc4a308a50e8619f8415019203142d286490ac2157c24c84ff0e320e822dfc06718f516ee2df86230b751fde2938eca8fe7007c00886350c660e1c59a47f19a0a0f0c67f47e599f20f0467f47e18fc20f041de80c9016e114c67c8baf09451f860338cfe8fbb01f401880930d7a1ae435886d70d8601ac10c81228eeb06343ba47c98f9232640c48c408f9306340c18c3a8f87196c3e147c58c7219fa3e0c3eb0b951ef6033815d1a3d192632a86488f4f116c33547198e320f7239ec33f07b91cae062801b03010456230847f0e56) (q (ReplayFast.packedGroup 6 0xd5400380b70fda0f0c64840b783ce001c1aa83bd03c60f040f280b70cf2018c2048c8c816f0ef406480b708a508560c68b6083cf001c1aa83bd03c60f0473f81e580c61ff45a541e3800e1fb20e0c5270929031e30f861b098503163198d3481631cb43a4856a80af00e441c4007818a204c003401f8bc216ea00ec50f0301001e00380c5042a058c0f380f506aa0ef406480b700ca018402b801f043200741c88197018e114c1fa84030162300c6078bd704d603740c68bcf0d76085a058c3bd019202dc229840307ea065c07a806100ae0cec01f81c1016202b410b86bb108a2f7a0e0c0c9016e114c201806117be032405b845307ea01940308057043a302208ac4c309f9031e0b18219072203d42b1856f09e2031c19d803f022a1c643198e7e822b065c03083f508060454056841b10722f7208ac06500c2015c08a8bff043a2f5208ac19701ea019403080dd10722f4c1c98bdc818f065c03280611806303c612826b01ba128420d8dc0803b0d5406280070432007c10a816303ce03d4063806500c2015c00e811517e630146118c11032e0cec01f80dd04d6085c35d869903c6077c6058bfb0492092c12c8e9517b104561aa833f082a085406280070432007c0b181e7077a032405b8061022a0f7c22983f50822121c2908527007e1cac3c587a908f60d743d6839103ca13b40e084a10f5507960cb8007018a13140f380f5077a0194030805709fa1ec424c87c30cd604943d7876f0daa18ec35d8699108a07945e943df8ae613c41ef8678890f0194030805718062fc410e8bd687bf01843198b0108221c6208ac41501ea019403081150ade39fc5848af315ee2bec1c9c1a5094203741358dc0822b0ef406480b708a6103408a439180c22fd210cc219010601841c8840d08062c1433c4391877a032405b806108a61e3c2788e7f0f220d64580421980fa01845ef42178daa1b141c98124803f001c062821506aa007c0f341c5831a0354752401f82c60ef406480b700ce01940308b0b003e18342dd8c31022a15cc0e284530e5610343c587af0b4e302208ac061161619e200fc3bd019202dc73f8458800f001c1aa83c1018a08540b188131951001e1aa83c103ce031407a83bd019202dc02b80d9032e007c2b9845308b20fd4204840d0802121c00383df18a633a40c684150fb9007e1aa83c103ce03141de8057022a001c00f821704320e3e5de8678842f0ef406480b708a60fd422c8057000e03641e0803301ea0e3c1ef8c53042e0e4465b43df832e036407a860d18b6346c0c6841d0fb90e3e1de87f2803f065c06c803301ea007c00885630ade13c41ef838f07060fd4221883909ea129c63044f581b2031c05b86d70dd6072c19182ab18a90e3e0cb80f5071e1b5c37581c9031a316a1efc563032e036406380b7002208641c786d70dd6072c19180a108860aac5cf8678871f129c68c42198ffa0f7a08ac0d906aa0f040f38033018a0ef408a84f1071e02dc0328011043202821c7c0c50ade158c0cb81e701ea0d54032838f188e33340c68daf094d0e3e062856f03ce0d541de8065003e00441c183f501ea312c66c88451d2e129a08ac0d90066131407a80c9016e019422983f5071e121c1ff8c4b19aa21143ba8415067e1af435c86d10dae1b7c39284a7022a0f72243c065199d0e3e06480b708a6019410cc40b199d001e0cb80d901ea19bc11d826b0d5a1ac43698db50eb60e5c1c98006842f063403e80d90066015c008801d090e01ac10b86d50d7638a40484217832e036401980f50ebe1d6c10c8217071e0e4c6d94487831a065c06c80330d5e1acc35d86ed0743024417a81c6872301f40ef83911be60e3c777439183be08e403e80d31be61ab43698db51e2a04941c880af04410b8e3df879502221ee2062c1e7021e018c030816905c615d41de8355103e0312171c355042a0b8c1d0852b0942208c41d82e50c950e861aa82e3018a079c10a810f00c601840b481c1077a0f0c1e0881d019202dc229867900ca1e34204832905c2332c68682bf10050b8e1aa82e309ea03141de80c9016e114c1e184870812019400f801119ae0e8442085a90c3113d629584a1104620d2171c355018a0f0c33587790e8a079c087806300c23acc0b440c583ce03141aa849f042a043c28082e30ae23d44411864a85c70ef406480b700ca0184008801d08a614dc33988351056136429384911076125c31282e31c5a0de43ef820d0cda190c27a88368a6f019c03184bb0fee14ac0e0882d09a6135c4214501821e20ba062c1e7021e018c030816900c22c1c0328c07042a0d540f383bd019202dc06284530a020ca460f8679057e0b8429387f50f3a04443e9450180c20d5405b81e7018a0ef406484530f1a1ef2062c0f5018a02dc030801b0022158c2b888231856069420d84a1094e1b7438987ab0a6e13fc0c08bef031214045ed8c2908060282328c6250c5a0b7a10ac061042a307210ec03900fa03d40cb884501aa1af435c86d70d361b0c10e812287bf032405b840b08a6202c33c4215877a032405b8067042a034c06c87e50fe2315c653840b0aee114a10ac0670fca0ef43fe80c9016e019c00f80110fe2085468083ff104108561aa83df03ce0194662866f19ca37cc65d8063191203d403387f1006601ac1de80570106105419f82150daa) (ReplayFast.packedGroup 6 0x20de41b8a7b150e134c5464837906e135c26a8a78955b2ab456884d315cd32fe26b84d51551303665f8305181933ce15b8da899d30c1c1818a1a99ab04cc0de49cb9396273a668c0ff020218ba667c1af0ac133362138600999730b43ad8c5e95c7251c10d8ae29987086c4cc47738ee61f1265bc2f3150532ae32d85b8863f09fc18f4a9586be0d7454a4589899e2afa1aac65b0c5e16241aa47838c721e0a654c4cf09aa25d24cbc9971429328e02a8e32993f11bc2c48c1a993317a477b8e570c1d324e39286b88a0b155434644a588c6129428249c7875616ea3a0c741138d245e4c982f9141d241648282f9122d2416482895c991f15f43b5474f8e9e182a39ac3a306a1129639a84a4991b12f425f842f0abd322e2ce8055040d321e05e8560990b03342294c8388de2f3a63fc46f074a0d4263dc46f0c5d31e61a98dde98ef1f2c2ce4c618afe318263ac5d50d1931ce145822c98df15fc2d04c6385c23b1a630c3ab11ad317615782c298b704dc4194383802e00ac1c14aa7826e1332550c6330afe374a54fc4611e452a1656584d9153d29de17c897693b728f42698a24906f20dc54247af8f5e276c50384d313d51ebe53b87af09b2274253bc9d709ae279241bc4d914ed1fd651484d71445133655087f5106e1332550cc5b15422a9a62dcabd1592134454c4aa18996135c5504ad5876616ea553caa709922b52266cac1099a2a72521c6390c7e18ec5214c59899e274a500c63f0c7a26724f7c9ef140214b44fd49ef8a6214bc4f748f792160bd447b4c5384f6038c1544c4b88663572624c2751031311e06780bd05510726219868e822f045c6d181c898830b9433a474b8a62133c3a587c4987f14d43e24c3b8bae1812618c5bd0b7210c41d94c2b86f21672614cd67040d1d0617c82f312d51cd639a8740930f0be44c3498b85f2262a480c20103fe2402612c27d0c1d308e32e858b0c5d307e10081ff1205245e0fe89169837196c317494583f6251260cc51f08ce305602a805109292f966bb8d8c8eab3cdc3aa4bdd90c62f7247dc20103fe23ea5eecbdd17c9218e17982fb10c521a617d8868982701541c34c1186be3b624cbc2f9132d303e30d861d0b6d302e0fd893a92a7254c17e8878920b07fc4824c09802e3762603c2fd110130163128690980715f431d8d3a934718ec4d14a0589aa28125ffc5a30b3e0df475e4bfb8e8a2fde298856697e7197416d4bf188da1f325f7c65f026e12f25f6c65b075612e25f5c46d0971218e17c886297cb217c17a8872869f18ec333434d869a0d3a569c4cb09aa2b4a5f1c0f1054d2f7617b8bdc97c30be4432486985f221a25eec2fd12a12f6e02680a0912713544494bd984c201345ebc0e50141202e76c880a97ab17543074bd395c2131c56d4bd186be35ca46bc65b0b6d1f6626588d68f331e643d1c2fb05da1e8a3ccc79905e21f625e7c6570c5d2d8617688b08b83196c2e048438f560bec6f74841908621025a5c0eb00f52a8e4da82eb138d2a5e1768a5e93970bb452849bb855e0aea336c1370cd924b6178887c8e63120c3988754916f19542e0478791060bdc4e546418c821dce3b98786910b11c4016485986e21fea081c103030121361a987fa908b03bc22c484385f60bcc45b4841910e0bdc4e6483d8ee2199a33fc7710cd5190632085d70cfd20ee07882aa9073073c1994837899e136454b483588e218ba417c131098520b617f881490573b643b848278a5e2052412c0190419208e41182ed05e6291a411c9af05d62702410c2eb137d1e0e3c18668903f08142d047738ee6375240ec1a901a1206e02a826490270bec454480b8ee23632401c4d309aa230a3ffc4d309aa2aaa3d6c7c30f591ff64dd82f111091fd626984d5098e2a8a3f9c1a903b51f963f287f185f61fb617688a88fcb26d4178887e8fbf1f4c3eec2ed05f6228a3e9c87905e226ba3e1c2f305f60bb444e47bf936e0bc444047ad8f721eb23dec4d5098e27e23dcc2f705d621c23d8c2e717551ebe26984d513b51eb643982f113511eae43a82f1135500061368000869712bc1a5421581aa3a1a08cc03f023101fe20d807e81bb037410a405781aa015a2d5c6410b551ea62368c628f3b09d473b461981da18623cac0f710791e4601d88268f1f14843ff478d8c6a38ba3c5c41d1e211df613f8f0a8ecf139c61f475f80723a5211fc273047d14e60d385388eb700c43b347538a463cea00ec1b500391d2601c88448e8f149479f473383763832395c1af1cb11c6602d875e8dd3034c3a9404380863d1a368c04b1c751b061418d3c89db169c27646a188660a1c068469f83ae15e234dc1e904591a5e0ff85968ce71384247466f86221b92336c4eb0975192e13e8232823311f408c4643804e00541064619865a076a2d4c1e9046114de3058eff0cd5143e6d3806c8a030cec1ce40a581ca029227ac24d1c4913b63a38696890f10cc0dd868b0abd11ee028811e87bf0d7c1ae892c843300c410c439381be3a3a1c8c24504c50d562c5802c843b0d0471f421981a61df210bc1b30596040c09f8dd102a2060423686c10cae12e20f3c58d07d2172a0f2c1e503ce217c0ff886883cf07ec0fe888083cb213442c8201109d078e13e822e80ff01fc02f849b03421a847ac40c98c7615f47a68666816f169c7ab400780c6)))) (q (q (ReplayFast.packedGroup 6 0x15e27c6c9f90c6218d4560811111b93a5e2aa8e708fff3e5c7c6861b0c3e3a5c06844d38c6218d43d7863309a6080456687ff15c13e7630e8f9b8112022c2e84f998c6618d46fc4f978c36187c0d781ab09793e567c686770af215146994f938c36187c09a84bd035e05a27c8c6330c6a233c26a88e49f1f186c30f83a9084a12e27c6c61b0c3e018c03384be91b3044446c4e17921e044442b4a8387a2010a539c4330971284650882ed14e50d8e2f68dae823318c431a847d007e0cec1b18119158224dc2be863b1c2d1c4633b861f0186353c2ad430b8db60afc388830a916b18d454189c3022222d25e1c49f093a2f0a7c5c3b109753e2626184bd09c23d527c3c5870b993e166628c89057e33c27c1c5870be617327c0c3db1d213dfe2558d649db333440164ebb9db23aea6d1c5f30b6d3306015822c995f17cc3374c0d981a00b25fec4331b451d3e3a785988ef7195c2ab869085830c2431f82c10ef63752405c35910152fa632a85f30b710b0610d82c08e172fa43858bfc97d32fa411d823919712fa6657823d198125ee02c8be891fb23f4148897a97d3016c02f8be88edb0c94136876c9efb07a47504f639ec208f47b14f7b88ca3dde32f8137097d1e4e31a87928f8b14bc3e24ec18c7a14b46bc411781ea065c08b4cb188ca3b0264ac587196130de7bb8c95186d029e201804b014d040607e81010a2919ce23286729ef317847484f77831a30da276c41d09d93c76069806e8773108c1dc4b579b261a42589c0ef0af12c465898b57031a2c42589c18903062c4a404cf1d10113dd600c807a987b12dc09f80291c7d30de61e8183186d3dce1df847d117532560c48c949ee3252448a8201120525860fd81fd141925364a689a103f625824a6c1ff03fa2532725c0d5031a1d2472581cc9ec300d47b04f6f806a01b27b6c0f902493da62c08f689ed7148c73d4f699a0638227b3c1b31d013d9621586fc868f0d1c1c24f639b8e0a4a7b0c23d00d53d761e4821c9eb30cfc20a839a9eaf00c40364f518172033422a4f47802a3d1a7a6c1b502f53d1e014838499e700ac0148cf29e7f011c2ce820c9a8f06e46a3428383e20a0c1164f3b81d209f41554f3788520d241dd4f3381e20f4403d4f23883e159a78fc3eb1d4d3c4628e853d0a293c3e14582329e170a3c3054eff826e05ba77cc52d0ad13bbe02a820e9dcb08a41034ee388560fca76bc5870b71179621085e50b953af60e7830f065d3ac63bb86a718753a9602a8cac9d3f100c7714dfb899637ea6c4c5a719fd1a963a8872d0b320ae424146458c8a1a946c44e979d36108c25c4e95835205ea6d8c1ad1b611b1e02c86c68f6f0224042825d0f6d1b8601980f7030603640bb86e100d93a3e0d2849d143d3a1e20d8f589c0f03ac03081bb1c0d39de044828301a1399e20a833f073107de12481f70b951b3e01986ce9cb71d2474b87189cb30f5c075856f199139362c085cc9c8f178c3074e3b8bc61732713c1991c4d38be06d806e8a1f036438c80330a1d38a61ed85ca8f430bb417d87a082e705cc6f042c185620b02713c0d9038e36f40364e1d88da15342614e0d8542183a6fdcd8d1dae1dc26f9c3730ff537be2d98cf481bb00e406e479181ae1e423afc0d50ebd379e28f8ee49baf148c79945df84f2177a3bac0390ee9374e0cb8a1e9ba301ac00182209b7f0a7c14c80d09b771d442cc45ff8caa17fc3474db38baa18126d7c0ef1b9d36ae0b98dd69b4f17bc7584da385023c1a6c9c315062603420ecc1d906691a7e278869e9b1f14bc6c44d5b810a022c2084d4f810e022c28c4d3d827612fc51184bc9a4704ec16d4c0d92e2303246bc13717de18b476845eb876217ac46b4d218c4a189c0864d1d8b060db42ce400181ae000268dc30313551b8637086ae93b719742de47f58fea276a549c5850406167a510ca2115250d4623783509a3332142af4d178176396a66dccdb0f5d31ee32f8c7a9a2b081440649fd93ca377c4fe4cdb85da294a658c5e10b9920d632d8834989b336c6268cb0995b022c6564d1392e2342a687c2ed149134362dd8cab1ac9342e2368e1c95ab32ac56a47cd94f21f32681c27b0502173267ec5810ff217846ee85cc931b16042cf8ce9131933ee0658daa991718ac0f68c8a990b02e46424ce980aa1672656c343005930061a1842107e5294e5298a5709ae2972529c4d514a5259617c896497f30bbc6df4a759272086c5634a1f81ea04924e5c2a104c920864e582f310411fd63fa84d9143d291609b8a871da22896144822e944710bc1da4a2194ea0c045224a1f9442288c26a8a24925719744b8862e924f33a450f4921806601b248fc2ef1249246e48f8927060224aa48cc9211232246a182cc0117f20c146564a5389b2294a67bc9e505da2972673c1070c5d303632f8834931b16042e88deb0b3d25c61598ce68147013c05144d392e22634269897c92cb0bb44b24c0198023032673c2b50059332621284529843339c610823b199124861838309124133d6145822e997f114c213860e949f10942b04a1f949e0c2450f4c01847a08dc6004ae7983a339411d8cc495a3197c23882b50c5d2ab62958772950b2ab465f8a849067121c2af8559037220ca546c13302d12a1e32f8d92942b29d41768a1494f704dc16b4a799da613f24edc9db145d) (q (ReplayFast.packedGroup 6 0x12f4295863503ca11f40fa41e58c36131430f84bd0a5618d40f281f593da205418189ae83cb186c262861f097a14ac25f863309ae07941d582f70f0e032444041e593ba346c40a41198206075c08bc9c305ee21ea089c10302922eba081c4c5021e19dc31986310c6a045c0b8816900c607d423e81130206085c2b1857903720b0c173879b06460b1425b811916f22ef41c083f50a82392c5914119877a34cc0f2826704fa0a045bc8b0b178a2e545e680d902310b1626286770af21094319863113e627e448681fd09ae25544e98dbf1f4a0792161c6330c3a18c409b82cd13e627e426b89d31f4a03244ed89f4842f044c0fa84c5021e045c0b48631042e04dc15cc7bd13e1085e0fa811302060b0c31886350f5e07e423e84c5021e045c0b4806302e2186c30f82e70f363e9410b87bd026a12e42128dbf066a097c13280e51df9085e031861b0c3e27c409a84b9042e10946a38dbf066a0ae413242c38c6618c416184d5141a24540fe895a858718cc109c90f140607f44ab4103822607d423e810f098a045c0b881690c66084c081839c842718cc318813705c227cc3de89f9121a270c4f884d713a611244fb82910e9d040e08981f508fa1314087811702d2018c0b886770c620b9c3cd81030af210940dc8dbf04263e9461e421380c618cc31a81e5177a2e1402a8e41070d079619a82ff0cee15e429584250c62112c3ac8d9313f620544fc4103822e18c408981f508fa18cc31a87af03ca084c0818a071406267c31f8828857303946c942178a5618c4503854b0a9a36fc504882d0669040e262810f02d21e6c318817105ce018c30d861f0f7a04d425c82b91622040c2a58dbf066a085c13042b9898a3ea2109c63110fe135444341e5822607d423e86310c6a3e943d741cd920225144c44119847213b2089c73b039a1314087811702d21e6c318817105ce07d408880630cee1d9c089811909ae084c2bc8daf03ca14ac25b82ff064e20543ac88c4842704441098f9103fe385a08cc1110c6204647d142138c62158c26a8f91023307fc42d41138c62044408984d516c1044e1578111098a043c0b4812102e2046431f8113192e215c16182ff03c90466157879b0c620b9c03181210cee23a42bc8daf03ca14ac32288f4822713140878169026a0abc318817105ce0c8c3cd81130222018c09086330c3a186c30f84d70c7e325c16182c505fe084c10d833503ca0ae4473811904120eac2e08a731b7d1d9e39d81cd03ea044423e88551f1a236431f81ff10511cee08784c5022e05c40b4813705c20bcc45a45ad89aa0bcc545454188162ef20e6c1f50222045c0e6889083cb18c41738335026a1e6c03186770c6615e42a08dbf03ca16b215ccaf516ce389c5be41cd8c62073426a82ed1435073608784c502e2044431882e702d20ae419181130cee1cec2bc84b716f22c2c5e280d9078601b46de81cc8eb319dc2bc83bd08963e546b1826705122de45858bc5172a2f345d280d9047613b239dc47908fa18cc3188a3b147a20f451f42b98cee18c43b38893113107d6262810f022e05a40b881f505721cec31a82ed142d1cee31a813715310ae631a89e1026e266a0fac4c5021e045c0b8816903ea018c090861b0c6218d430f82bd05ce1e6c15c89e113d604d425c863f0a56199c3b78d310e121d6439d89ed1b220c244d7473b866a186c39d868e8eb318d431889eb0c7e0bfc16182b1135d0ae615c86310c6a2a5a39dc2811c110ae615784c5021e045c0b481f5024218fc333876f0e120b0c17f82b90c3618d430f82fb0e7612e4464473b8c6205c415e82e7066a05a43cd8063037210942d6c6331b7e0e761048b8483eb1cec262810f022e05a4031812102e218cc3188635071a0e7455e8135026e0b9c3cd8fb515922b144f28a290c7e0abc0fa83b1192e0b0c17f83351b7e29da0facac714ea15f42d682c503ea1d62322c2ff0c892af631a8abd1f6b2de42b28bca873b1314087811702d205c43198635037212dc1ce8fb50f1204fc32188c916ce060c5ac4fb58c6a278454cc2e1196d1cee39d863513c20bb452d4803866a0b9a39dc4c5021e045c0b486770af2158c25b811716f22c2c5e2803301b20f0c036873b09b51dd606c806c822f045c23e8d4b1779046631886350f5e044440188e909ae2a6208bcb79022e04643ba8abf829a2eba3bac39d098a186c30f84bf097a0f440218b2316a603540758cc901ea0fd43ba439d8c6618d449b8abf03fe278208ccb79170a131430d861f1f660ef45d7814d16a603d46e986d50dba1a746d087211a960f445de8bc5097e0cec08c839c9f6718cc023820d03d608240218e2b04c11cde38b8736822f158c7da8b7901d63ecc364804300f62dec58a802f029a03540c6811716853ed62b1803d16f23ecc0218baf1646053406a818d022e2d4a7d9c3bd09b62ebc39b814d0da6374c5a94fb18c6618d4562893903fe279241ec6390d4a20f27d7c40301ca108422a4f258572300a6d7ce630f023c9418983151b5d3eb60ef826b04413eae0cd805695332a6408888be9c07380c0384407880e0e227d4c3d91f4f03942058ea29f4b0f245de4f918c6618c47c888ec9f4718cc3188a0d022223b27d0c1a3143d2a264f882f315113e363188f8c91b318cc46c89f28a8b19dc0e885450af13e7e33b81d10376) (ReplayFast.packedGroup 6 0x47c00885de857f186c31082d905062d1c58d8ba71712034c15f8c488bbf06b42ef8efc8a2b2cf40bb81f904c618c4150824b175e0b9c15e8515105e04cc5bc8b231d322d4a417c60d015a05dc0fc82630112187430d863505460a6c3ae85b70dd220bc21d8e0105c6210611c8b94905f187430d85b70c6a21043e3cbcd178a169c5ca4515854218c4173808905460a6c0b181490ffe14543ae8b5317922f1439cc49f000d145630686770c3a186c30f81af035206b428a87390dd2172c2db84c10692110471f47b180aa0e223cec04b023d101e02786330c6a101a3c2c2570c3a18342e6470f80a6047a203c343080d1b6678c85cc82ef183430e8b8504aa1732093c6330c6a005c709401b8c660a8c33e8e01010a3c9a007c6330c862e1401480150c6618d436c800f0036049c0aa870f177a0a84318801b05ce0af409380fd01f6003c0bb82a10c62006c17382bd024e057407e80fb001e2d8c0568b4f0f0a3dba0bbc3c51ede1ab43698b531b722d9200dc12701f6003c15082a302ee006c010867d0bbe01a414d87b102dd177e21e81da82ef033409380fb01fa2d6c319864316f6003c013829b0bbe06ec0bb8bac8db31f1c220838682ef003c00d80210536009c09380fb0c66190c5bd80fd16b6177c3be8b6d01b22d1c0ce80f3005220bc35686b30da605dc2538125030a2ea424c8b1b0776095c64a4177833a35ac36c86ed024a39ac0bb45df968e186c31082d9174e08b45c4823903be1e72093c00f00d218cc32180f30c4218c430f82a1024e064c096810d0352059c17382bd0bbe2cac5a18b670066048c06c874d9ad61acc056806c8bbf0a6c01381270c42187c096810d0366186c1508631001e01a40d4816705ce0b7c11785a5057a06d4079860d015a177c3568f6f0e1f03645bc45df83261c3c369874d02462d545a485df16a1049e093829b003600843d8867c905f02b47b747b18036008430d86310c6a187c3ae8e09087610f441784fc824f049c5e440af857a02bc05481a310322ecc1648b92826318c43d84127801e01a400d80210c36187c26289151f2604c4093867c922b1314007806900360084151829b12160344310861f025a0434487c1a902d1242e3188635087610f4266490183ea001a462cb43093e2e020fac6310c6a07d446284c7099e27aa462c1f50c6223147d841f58c6618c40fa8fb109962b840ff894683eb18cc3188635098e133c0fa400f85462c2c150829b001d23d624f849b16a11f9e5a68bc1166e2f0c003400f802a01ec319801b0042009c30e861b0c6a18341e88e19087616dc068822f032604b45de86330c8603cc5c2861d0c3616dc02080ab179a2d4c5e28b95057a016c091833b03be169c6b587e7001d025604a8aec91d318c41738afc918b132c50347398c36188409982de8dd33c64499826283cb188431886350c3e13f453c8f9d1cae3b1a056c0ad077a18cc30e8635177a0e0430683ff0b9502b630e82a1049607941e28bc90156183415e8baf02a205740b18b53167a2de474c80ad1645177621184b102660ecc012875c83cb0ef430e861b0c420a8458580ab0c1a3ecc02188c50b6e098c5e28f19077e2f240b2814f05b502b612b85cc815718c40f240958db61ce436a86bb0cee092c30183f508220254374860d071602ac0568b0d0b4a177246ccd650b9523161de82a30536092c7d9804300f6011413180130032231204bc07b003238fc24c802f002a0114021861b0c4205940b084e705b238f478683f516622c4446c86bd012e2c6a46cc6d7143e2d1a462c0430c3a186c5918b3d0c1a1d7473a8e3f026a16e424c8b530506001c15e8bc91d3205845bc48c182ca2eba45ac04f1f31224e2f08ed68017002c1cc48919976331411c8c1c90832a6c460811113b120f60e88578905b315477d8bde903f32945fa479b991608223b3cc6d17ce08ec63546df821205ea35fc90b11f624a20bacd030bce183a07cc0f90d7a1ae435f86d70dbe1bb46dc8df502e91d66074874f809201ea39dc7d5070119166ee8e48880b10142848f648a970e1c0158eee8947128c2bf85e90caa152c2db44a38afe17a432a84a30b6d174e2328c1a8b830f242ce4481818202d404280890556098222fc45f099612021bcc52706f2356a251c633016a1fec1e484a31c7916b679e82068a97030c01285e90f0211241d94541811602242e944799caa173a1d4c6550b0e368a1cec46d0a350d8e0158029056d0ca601484731d4e3d3428942f78112022c72442c586fe207a161c58504063b2215cc54d1c3d085e6f286e8824f12f421784be823307a46f74103850632aa003cbaf0232040c2628007024e3e5c30c41278206001c19681190c6a049c65b8119024e040c003832d0c6216b408c8103000e0cb454441278c6218d415c89e082270ea425f40078206057c00381130c622c2c5a98ba5006603d406d806d0d5a1b4c7d08127176a0af419482e6800f044c08c8103098a187430d86310c6a187c1de8007099a3e5c25f84bd085e2ebc0af8b0b078a2ef40778f9d08b215741b1860f1bfe16e20facacd03fe24f208cc1190206075c3e141e585ce2eba08cc113098a040c0eb861b0c3e046425e85430a76186c262861f097a14ac318863503ca27044e689cf10e6271423c8dd50ee236ac4d441e58c62210430d84c50c3e))) (q (ReplayFast.packedGroup 6 0x3b2a374c3731dce124a36ec5d51c991b6e1f885ca8db3132c5e846079f0e097c2ea86068d330bbc4da468b8376158230cc3eb0ba1177e1468f088bbb06343b645c58b8a33741288cb88b8b094c1278cb28a2b180421685d087cb0f9474844af817608b213dc3410765089613d8224893f07cc117406980f62184034421181d60842038c0f100e10f5e2d885b50c5d0e7e34385c50c5d0cfe34686230b950b8e32e82290b710b2e11d8e2e80e30a046e740058dee36d439086ad0736001403842bf8c1a1162131c0db1ec1096e0da8690847f12841cf422584aa0aa20adc1bb02b5088e0db813e84230f447ba8d4483cb0894379812a83c3018407480d083a302041398dc882ef3694111415b884e1a2c2b7856082a702f403d41319eb601ea094cc0900f5048e47782f114e102b62328f88812f218c17782f51351025661b8c3280fb2904548830114e1019e0338a1d0612292a033c30706062862031c4af095218ba01ec9271441006e4b4896b09aa25ba008c9711da1003e0078011007a2bcc031815502c605245778b0715e2001c24f849d16062c24033801a80c7003c57e803d802218c4150806305ce2db401e8161026100f6150863100c60b9c0088b6d028e2d1c01e8b3100c2001c24f849d17522eb400dc1af0035018e01e80610022186c310806302be05940a68b2916ea2d040918007093e127416f8b7316ee06ec00d406380222db403181611755018e01e8b3100222db40308007028e00445b6861b0c422d1c16c849f093a06b45d48bad003710bc00d403d802205640a98b6c80230a8400882bd01550046008807d001e187430d829b0542183401e80630b6e08cc0a782cd15f9018e25883cf015e1774474403d802201f40df800f053600f403180951e662c2a04ac61b0c42005c11682d902ca2c2a031c0650846006c0c983cf001e0a8c14d82a10496018c00b822d0592025c1e780191c7e12640178193001e0a8c578816709ce04a40258053012a38f2031cf3311d20b2457e403d8c1a004403e800f0c3a186c31082a3053616dc49986e91e3208bc119801703ba00f416c8063089201ec585403d82ca05745788b0312f62bd457c8aef007a020407a87190daa1a6419d833f1602101c582406380ca0b240f283d715f9004603e81bf0c3a186c00880630c1a02b40b580451e6616dc36c40ad8c1a019430e861b053602b45e4815b08760f4400d85b7026608ca0adc6310c6a2a9c3fa4063837e018c0b740118022003c585401182b22cf40ac8631054201f417382c9059a092c0918b4f00222ecc38c825704b61b545cc8b830df20784139824082470a8431882e7059a187430d80070932183405785b712661ba4021844912022312057cd4100323cca03fc6331c2101f6007824b00fa2bdc03f8b93171205640a68b2d168a001c74c849f162e2a0c5c7407f82ca2e2203ec00f00fa01fc031815115f9018e03182a1001e23a4099801b026e242c583407f80fa050c0a68b31037e01f4150814f015a053414d807f175502b603186770af210f40dc801a80ff092c4808b7b1bb6095458d8b9701aa063401c8df680fb092c3c280ad00fa01fc0b28b471d32056c0b28b3080ff059458d407d815a1e14150824b00fa186c31081310022056416d407d815a352c306861b00fa187c25f80610f0a188414d82a11216006c05f80af01560b7c70381b30fce23d403f800701aa2c3a03fc8f5000e2cfc59a8b3b164e09dc03f40af8c3618840ac82db015502b603e8785001e186c31082a1049623a45788b0315da0b6c0cb8e9915de0574583849f02521b74390860d015a1e2c586407d801e2c2c30d861d0546183421183d10b7201ec034c019076900465908b4f1d322ce2007c07d01b22ebc150863105ce01a416582c9057a004412b8177001e02b47b786ad0da636d405782391b3e2e6a057c635168a1c643ce8b2c80fb2ebc150863105ce01a416480af057a004412b8177006a2dac5b482391b3e36d4356807c80d302bc5bc8baf00d205445a98baf00d2057459e80d902ee0a843188baf05ce0af401a874d0e3101a600880690c620a845d780af02ee095c173812303a205a431a800f0f39074615e8145059a2ca45978b33165a03641398818824702bc1508631175e0b9c15e801104ae05dc034810f02d22a3403182cd026e006c4858b7517322e4c06c8271103102be1508631175e0b9c0088257010a05dc007861b0c420a8c14d824b02aa052405781d10246084416f843d1bfd084630d8635059236c442082e30efa151c7384123965e2c940918e95164d048e0f082bd1b721b5436d86f9042208fc13140af975e18c4150814902c6055417382bd0022095c0bb82a3049602bc59c8b2f164a07d40f0812284c72ccc1648e791659048e30c87f3032606b4593812916661b5437c823e815f2ebc31882a10292058c17382bd0022095c0bb82a3049624045cc8b4f03c203d405781230daa1be430c87f3035a2d8c11f8bb280fb02b40384011815a05dc0fc8263001e18d4151829b0542092c28a82bf023e00440298b2301a63c843ad8f570d5a01f47868b65030a2de203ec0d300fa016430685df07ee2f1c5bc8bcd176a10840c28279033238045b286c3036a107c5e545df80fa2ec45df8b71033209e40c286c316be107c70d8bba857f05540a082bf0c6a) (q (ReplayFast.packedGroup 6 0x1d4024806102c2051c03485b30c1d01860248d4101d60ec42d9807b0026018409a8dff0c1d018602485b300c204a43074061809235041d8807501d601ec00985b300c208ac068860f04560ec40b584e708a6039c153800f0cf210047bc414d839a084a098c0871039039e18783328093012411580610262053407381ad00f6004c70541c58c6a13345e4414d809208a403a85b10b6a07145d7814c838b012409882d500ea05ac0758e3f0846139c22c41319a8204c42da85b100ea012411481371da218840a6816b09ce34fa0afcc57031a329a0a6c045166a02d403d4131809208ac03a806101ce058403d80131a820ec478288d6809301d40948049066201d40948289045a005c03d80e7066d012609481310086081c141804900ea0ecc2e2825d029a12bc116802f008a0a246728c5718e233c40af814f02c212ac6448ca71a0e069419281c482bf31c467c8ecf1a0a11f447e8968829b005c5a54131819e02f4098407582be05945a580170dc601d40948e2d100501d60f98b4b002e1b8c03a8015002605340af8061045638fc211846d096603440bf81bc83e707cc0b28b4b002e1b8c0af85b507ae35fc1638129100507ce2d885b30b9a010c14182e10d82081c132800f1e7501261a080491a89054e1268c4280930f34024820700c2054c1a08b510b6a16cc7cc83b308ca13941c2811b03e61504016438596a21fdc3fc838496a31fe41c347e18cbe12fc3f0862d1691277631e89dc89df13bc2918496969331ec60642079a9607a45a481e9045e33d402382070f9e08325a7c86109252d36317847388ea11ca442c5d308de2212239c47300592d26023820d0afe3cfa5a3c4bb08da157a49fc4cb09aa24fa2fbc5810bee25525a2c6910dc215e25a1c47b0e1e1682207c40f1d450136026820c910f0bc417688869683163c12285cc911b15bc22846a181121a820cec49d03390c06446830111652cfe2c6858f10c12bbe5778d609677066c0d28c80895f12bc03d4b3580c2011476c4b2f85f60be46e54b2d88da12f2594cd091b123312593c9fb099627b2134c8b105de21aa035c03301b201aa040c08104d23722592c0f108b12b265648a930f95211e2be88469637196429e8690962f0fac7484b13862e17fa588cd0310752bc623284e5091e29dc5888cb08e0313ac09b816b15e2009c23880ff0ba6291214ac7910e020a52588c34114452c3e23286f309ca29dc4308341091d2c3626a8d86960f039c3644afd885a0fca57ccfa704c92bde6a58efe95932b242ce49ab935e135c4d5411f8052006408f4af1826e05ac77f8045023d2bbe51187e08bef17dc7484ac99d6a08142d14a61845629ea008c0c112e2004245cc9bf11660444530488d86023812000c18900010c06180888d11712b1e6b8870e8023197c6db8010911b0c24446489b81a6390a181c4651dd50c06181830111350b6631582d8957b3c6438542359a5a08d41458e4c954f189c25f407d895a3a2c774406780ce01f254dc5e305711ff63fe82ed05f622ba2d7c5550b5d2a6617d82f113612a5e08282229203240428c4a37946e2a464d882f110f528de17d82ed1149277631f8639146d218608d811d00591b8607789dc899313245fd45d38cb621820cac1950dc108fe20d823e87cf18d42e9432987ce0ca2324c6491b2900060cf80008e7b105439e4a0989e6282215fc0f1057d2a2e2928f0284af095c629412981d204a204bc24b012d2a262c38be88a8b139c2a24a838542097a388c0bf0e2129e60188f1c94ef13947bd4a7588423a7a539c49b1d0d01960328e7694e30b8475e4a4b8cae3a5a419c433106519263248c9894830acc6114a3f80a2362a0cec19d1ed928ee0e7832e944306cc77e4a1d86be135475d482b905619aa50cc6a70c0927e619a828f13f120462f4866e88b7116c4084a1783a63aba506c28b0d35061e6f081871df1282608e8375092527e6780866693ef175c34049f38756196c23284b893bb109c2ef49d989ce12ea34fc5230d3d273e18b86e49017135c40549cd983238ca4e2cb1308a9152e02a854a857f109c15f477d82123a52057c65b097d01a61e8842301d6018413e8f33015e01a409480130cb61df474d874d09791e0e0cd81990f052706740851693532624068855316ad26262a88e6092f717cc748496f820a0ada4b5c3710b3925562e885cb128b0a1c30049358a4e123a24fc57f18350b6616c82db0512127a485c90b0d2124ce158876a8f5314843d44931899e2042497c2091be20832491cd8305cd247e17689229207247c48149298c560ad41598c76924f364c3bd8da68a8f19542a389158bfa1a32485c33306622ff4347490182f605fc0da851287bf0f7c47a8934849f02341278c4c91eb24bc1ef835912610f7e1ef892e8e6f178c33744db8836159424d83990e6e136a477c3c1118b3a7473341db80b208ec1358d9c814302d405f81da8097038402580a090c313ac70748418056092414381e6905f163c30c45978ea21c1c64d85969033178c34745c99ef2325426085c88feb179c72747f386be16520e0c37b03811f9e028804702d91e766788cdf05d232723c5c3ab1ebd1e161888e628edb022c2158f048b8b171462a8c45049a313a3a6c6250c5a0b6238cccf50b991be61508330868f3b141a385ca8def03c46ab46f389ca) (ReplayFast.packedGroup 6 0x1c0c35886f11ba127465b189710f19254632c87f68f4308f461b47978a3a1e822cac46d0cae1e5a241c7510e5a165430a8482926718142b585670c163c8c137819b1b59234646884d709a22782468c9d309962742464cab1099e2aba1cbc2fb119223441cb88ba91f730cc4f084cf13c9213e179884e83fb23ec35f81fd12a1196e23089328aaf155c5b845af878230721a5c5af0695130e31184c28967196c25949598cae2562308c4d50c212aae54b8aaa85df0bbc6044937901e24da171c58b05c516be32b85ae8947128c32443298a420ca254bc58317f90b4e1698a96986f01646ce41db81b6076a07cc19f01f123be01b88ee91eb0fd447a424f851e093a276c0db1ec509de13b84ec8fff03bc3ff4b6185ee2d823ecc7d909aa133c4644c239b5228ce02983888aab3a242aa8b5a94531e2c6398c6093e713844f9494f82de308c111485f929e30dc42f4a27944e28cc5144a2789aa133c513499f933e13544cd4c3785de21c25f0c2fb17c130ce26a84cb13e1242642782f1121130964268dfa91570bec17688aa912b0bec44a4c2382e203ec0b74ae588ca2b925fcc4e11d9d293617682f3149928ce2658a3296db2db45414ae589c22b4c32b80d11cca155c25e4ad38ef62d54744449195a612424d1c63f13452b3e56784d515c9281650289e892cf2fe44b34c1b826a174a0dbc1bb036e12ea2e0c5c10b7517b62f685ba929f0bf4178894e982313cc6f3478b8cb61e2a606cb6d04bd038607082608de715fc61546e389ca119429386e310c21bca222ce63088a2d6a604c2fd05f221c2603c3310666073c4b444858c66166c2424bff8c7a18ec4fa4bfd86d616725fdce4d1c9217e41f94a6b9e3229aa49cc9391ebd07665af81d897eb15fc7af834118612f46072826093b304dc4ec46e588e22f422f8c31701ce10da18bc3170be21b925f4c36d17d12fc623985128af33d1419989810af1247e06580b90551244e48f891294d729ac117493f8176033c22b448f927e123a285c50b0cf12fa62bf837f0ac12be657c85a2887b113c21e8e64959719cc270851f159612f25f3c6330b022b4255ac4d509962ad238ccf190e312f7e1178cf518492b2e0dd8c8c822713ac0894a6b84fa097a097c12f0cbe13ac23883c9097d29765938acb05da132c5354a5b94b6133c52e49c39a1e270a565cacb099e2b0a3ecc7d911992f4632f8d3c9777070c2b54485890a18ba5b6cbdb04c12b1670686e10df1295e2c28860886f111c21b80d08633196418c8b6c9273081c1ec493789e63b6c5dd8de691ef11cc28d41f783ee173a1cece8b0739218e05c8c868faf18d4233862e8b1314c43eb45618c6a11ac49544978876113406844918b122b12247c937099e24e21bdc86311ed0da6293837b0922123c1b4886086f7149c234846b10c20dec24b45198ac206d428c489f913e070c52b4bc3914a14d445345b784be013413044b38c5212cc2db45b1801e33ea261c6290b62130a5d6c639175912d631484b513b5137e23384de978306ec0684bbf909610cc33745df83aa177a3f0c13b0fc125662a18b448a7714ec5f8453f8a3a15e429f895897770d94430483d89ee20f44ac4b7d8452276a4e6c31116f9137e31a89cc861f0c3c068446f875629da1aac46f06a90c0e26f8302975b14bc6bc4b99850634325cbc5d519552e3e2fa8f5308523a4241ec5491079116e267845a9713195c2a6869096fb1964170890a968b2d143464b77817635525b9c1890eb52dc62aa80d096db152434849158cae155448a44018d22312c3474075949601d2030c40100c11a8620086a08263100409847e188021f825a6c401169911ce2008472968b10045a24b4988022d225a7c401169d22162008884967f100459f4b0f88022c3a51fc401147d2186200886095931004564401188020042370c4010dc128862008a20935310044d4490b8802242a494c40112511db6200876c86ab10041aa47f588021fd203ac40100e92dae2008dc296d310047524071880201c22efc4010bbd24ae200892a96c7100475a4b5788022d5a5b0c4011ed12d7e2008dbe96b710046c94b558802369a5a5c40119592cd62008d1292e310044b84aab88022ffa3e5c4010f9520162008804954f10047834a9d88023bf233ec4010cf92a562008ea8943b100474d49c58802358a4c0c4011cad25de2008e0892d310046be40d1880203424acc4011a6500b6200802c88d7100423549358b1a320a296c7810a86109c4e2445b8a5a116a3aac53d1d85184e2f1853d0fee207471186250cb238ec18d8f108c230d7c50e86110c261d542ca492788023aaa33fcc110cfd23f61d484c112f5235e30f867890d3195440348498a420fac7b38516903f2a7454a8aaa903b147429e86290c46144c2e187f6900718bc38fc4010e3d1fde29e868c8faf133c6bc47a18a7a15e23cbc54d09791ba62f98ede8dc70da449a45b5902e19922a0c62d154d12be2b386050a5631d2229c4cf1d81100620087a10f2d100617882fb0fad0f5e17f8332879b147c76a4385903e0634416425d9b6a1ab4165424d8a762122116c4cf08b502a6054806c84271f043148ec283e721a46038958839b13cc37441ad8b0a07a42cf40e786321dea03ac9271b263a22034cca91302132c4bb40619ac61db42e5404981d60124022807a8093))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc1768c0305f617cc456410381920f84046866f0206175418883930fca205c3358931069e34bc262884315220b844e681370fd21d3479a43938fd62732081c0df0192023433785d5177e0c441f0885f06321e1408181ff05da300c17d88ad0f4a17fc3854103921218f454840df8192023440688ab0fc62732046c815011a2f84064885f07c21b64428808d03fe18fc3338c031a761dc43bb857b0e0e18546dd86a705da26ec1a982fb0ffa043c45683cd0be6181c0818a8e811b032442f83e1100e037c5a08ef3011a280456689a2811b199c3b887770e52312435387fd0c160a3c12f8265011a0e4c1fd8f811579201e5418637100e268a541c6670eee1a9c3fe86050c161754147868f04be099432a839315790f1e5af83c68db3214436c8a830cce1dc47b58614950718fc5f046d987c21b642ea89090c7e28664cc89d185e221ba484c6670eee28643fe46d9819221443c08f6b1402199c3b8872d0fa62a4436c8c488e17076406840df862a17cc2fc87631e1e2d6c5af870b01be0992428c80d0f7f22ac3df43e190be03244e583e10622212c5df8317189e3aba1f0c3e1102b1fcc48443e187c2217a3f9c2fb165d0f1e0e9833481930f1c06487a385f60bb4459469f899e159a1e3cdd50ef21d143bb86a70ee21d440648323101a0f1c34f8c6b11560bec17687e50ffa1e8c42881ff0b32165c1a9810f0f3e24cc2678a6911491a7e42f82a1078e032434f8a830f2637543b78d3105f60bb43f288a717aa1f1230ac61518b11a7e3f980c8878f0f1c6ea87770d4e032440681d718d61a7c295881505fe0cd414789d098d722ac541ca8318b30bb45cbc2fb11412a0e6ea880b8ee218563a882fb05da1f74428869706be18521e3c3c710bd1fce40688aa878f0a840eb83c71d5d120e2f08e0c87fb18fc51840c981920fe644482f1137d032642f80c907f10f1e17f8bd50d0103260648c491baa1ddc35387710e521ff4302860b187617541478265011a0fec1ed8e9107233bc44dc40c998020e443c980c9189237543bc87450ede34c43bb87230ee21ca43a887e5078e210c1fe82f110de255c43e43fd9506090c79c89991366363c17f8eaf039e125a1c8c0c9189206463e986110fc903267b580c9189237543b8872d0fa61b644058a910e021eaa064cc491baa1dc439687510fa60d7c3f986d90192120c2bd8a9107fa02340c8839104ca21bc43888831bb22e5c79843fd9baa1dc439483fc989321dc17889ac98030b8427d484785c22eba352c2a118910fe640687be87c30a8454189cb050630021e3c84709b2159c1ad852f0a620fe41f083c68c2b18543524c5586be20a2629c35f0b3130b626c8566980b08cc144833097e32e145ca823916152d3e146833496970d8c1a64517810e022c28b4ad7901e119c4954aa996962fc229dc5d51c51093623284e5169d01f632f851d049a01f429d42d98c520b62034c2fd00d1274630587fc8e030b840eb870086ff0b8437c436d86fe0db44e84aa59552133c26c8aa495532b5c5544b4399a22d0a0b7c1d7026e30142738c2d02dd313e0d78a9498971534425424d8a3a0932624c2e11e893116188832f83ae0b841974c0583ae139c0b5c13702d52b5e2688ad690931f641788848844f089c28a491586221964485465b922a196a4abc3091b1d1a6634c895697a71ddc35387710e522f4a600c3930e152f8617d888b85da222a597c2ed10a12a6e2f18ec51536300242fcb2f10bd254e5f08952956f0bf417d8956886710cc762417182e2136462c49f1839e074c55b489b87d61f042908955086603344e04217842e226a0b8c9f109a2275a09fc17102da06ac09f4bd387f218145e7c3db179d04560a88114979f17547624ae189ae377a4c1c35f130516ee2f08c951ef20a0c26085ba849339347628249019e1bf22e2c0890b892b362c385f31955171604285c50e161eda55bc2f7156129b61c58f550b9d29a62728ece94bf29b452f84c714d12ac62fd85f901a1196e2ab8b568afb15f432d45ff862617fa52dc6550be6296c4bd4a8f8caa17cc4bd86e90d1e10ac18a855a94b7296c33c43cb87963d7a4a3cab1157125065e98acc927b118c6474231835a08c2476cae111da070c547448f891e251c4a084c712792ac62638ab694c70c540bd484187b2108442048d388da2f3a40fc901103d096e5fd83431c91023e4be8ab3011e234a0d9c17d0366096a216c42d13811c7e3fa85cc8db72ac4044871f0db600b252dc5090d191f5e40787d692b3139c4ac484994b6132c26a8a628eab14f43aa884918091f5e38f87d68e630d7c39887f298870e2c71885ca9577149c33c410d82f20432420c0eb08ad18062c68841188502ee05d80bd0c010e8e1a483a312a924064808acd06b20d7455d490186b60d7455941f7876a3d541c580cf03ed0fc6014851f07e22402282c6570bf21412621c3e90ba130f61f78e8c986710ac3464a439486199a616c0451aa500066768ca119c2344463e800118bd30262c38354870b0e143b3483580c616f21aac83506aa00b25fec58707cd2e66014838696e306bc6e64b638dc20cc24f0c5e11ef22e6464a44fb93c213ea381cc2d0e06335a28ac5150b992b161438248956317342e7808b0e3d2abe029838693c33ce4562494f8656253a381c23b19d91bc606d826b0526) (q (ReplayFast.packedGroup 6 0x1dfc67746bf99d6309c11d8cd2885705d424b44059cbe101475b42379c46178c2158e5f0c1e1bf42a98b608107017c04184151b91087e1358237043d07f60fe86bf139207ec4b647af92f2302c4f347ab841202345ee478794360bb44d2478592c60be44d2471984aa0822281c7710ede1cfc6988502844f3c6411387188ed70a0c56a400b8da61c5c250841b0016129a065c0cb01720aaa3a3c91912351cd600a8b98869b0d341f94301870a0c02394c05900be305a008c37706ce00443e545a1952600b41028aaa802304ec30c8011045d16162c282030b4111ae31482c508d503860708c0c8c33197c30c416f83ae05ba0e6cebf039a347452b46e98b0214522dfc5bf0b0a30aa360c65d0ff61fe45fa80551dc916fe54b88610b7d1aae2338635183230a234fcc791cbd18560f4871886d70dac1be897082df18540b7468392fa0444435467f8cba325436088928c7311945208b0e8c330ad46914607977e156c42543ed87da0d9439a4411910e26f417d88b0843b359410e84108bfb163457745e7940e1ef44f545d79d861f0430c8f1f10c606d435045d3956a23222ddc1370cde0c443868a7b0e9a37bc7bb41fd8b2207f22c4c1370756174c336846d0e9a121c259443d9ca6149c578435d86ba0d6c53e4285889e0a1421e4025802600941c38d5a8afb18b45a4453b8b0e278209fc2e7027d0fa61f4802c8a0b29343c343a79bca29e21d1c3a7074510c621784310d2513be2a885fd1dbd118e1f58a3e888b0c9c5d74437884e25521f5c02b10490ac63bc87450eee1a9c3b887291d5a24ca109c2090119032606487ac831f14ac10941878f460fe2064c4ef10be061c064863f0cfd0326158818f0192199c3b8872d07d60bec3f28be105da1f7426a82af114e1a7c6c3846110863c943b588ad0af616ec54743eb8ee21d442c483530b3207fc3f942b18192063c3a3844501920bec5f082ed0fba18fc452866709961dc44008462831f063c3d1418b8a420fac6c2861f0c3a144c75387c1036a179c21b418790be14ec28280c90fca19fc3e984d50c7e19ac41587710ef20d4c1ae873f0e8a1624421818b151e2a44158818705e226ca0c5c18b0b0e16ea0c5c6570366135433587710e5a19fc31f857d05e226cc586818b09d632822bec87110fa15f444145bb8be63e0c1d58283116d162629083eb1b0a1e3c794861b0c3a026c2e88243135114ee0c783f88a0b03243a3818f07f2111421f8606888b141422244ef9cfa0322231c43f10850ac6438886f10fa220c43d82b112790c2617688ae831f03246ea876f1a621dc439f818f0b7614ec355830905f60bc44d987e50f8a1ff42eb89b90b0e140c23184611362394c3e943098d5614ec2dd818f019237543b78d310ee21cfc31c87850dd21f1429786830ffa19fc2eb830909de161c281846308c2229472985888f0b063c3f246ab8b76063c31c88430f0a0bec17889b30d561f923c2c8430c721ba43c286ab8a5e1aaa3c2c7ed10fd1ba643e82ed114d14ee2dd818f019239f42208dd50ee21cb43c282fb05da14ec3748a5317591e166ea87710e5a198c3d78785175a27f44eb835d13c91e164ea880113c51ba64668191117d14ee47088bd1196136440045038f8a14ec28145bb8b7603220c7c0c9087e032473e85250cf216ec6ea87710e5a210c0eb8b79031e0bb417887d3032221f20c7c72d0d3e0bec0c787d3136626ac6c3469f914e0644451467f97c22862332cb0d0cca2a7a2ddcd850c3e18742dd466583063b722ddc7c11d86165e2ea8aac819316440644589919a232c4ab88a289df239c44b88e312ae22b20c8c35d15c103260c880c918b1064662480c981920bcc3dc80c98f5a13bc17d819109de1b640fc82f10b12165c31a89bf0b7617fc37485f314b6032454745bb980626e22cbc6d903f2165c4cf863f10520d7c3e945978cfe1f4a2c4c6d903f2162433387710ea216641af85968b1318fc4cc41918c7213bc36c81f905f637541788c030ee21d442cc835306be0d6c2cb8191108626e43d587e50b122a622cbcf6b0fa513be3d686d903f21a7c27787851ed62f84601863f0cce1dc43bb87790b2e36ec3538745021e0d4c1ad83cd10862fe42dd8a8f11ce236c22988e28b7723ac47888df0b76133c3324785911618fc40586668d3f13bc444887310de18fc36c81f90d3e18d4601866711061dc43a8859906a60d6c3c288430f56296c547469f8db207e462a887889df1b640fc86391baa34ec3b886170ea21c1c2cc835306be0d6c3d982ed0576043c3ee83cd09de210c5fc8dd511521de43a288a517861a7a277c4ef10851ece0fc8dd50ee21d442cc835b06be0d4c31c8c03110621e443a878510fe1eac2c4887a8f572ff45fc81ed1d411e161af8f6b10f11c2e31a8467148224da372c6590632178c61c86e48e03161c49546e5862e249c34646d9811a1eb21f7c2831f0d0a1606582850e3d0cfe2a883ef067d1a6647282fb1405199647987b30f6a24ca30ac4f115ee0c0a303ca910c7a1eac46886650ee220043e9416f8e0205bc7a2407d9d060e2c03e45f792ca1a621f8c46707e10fee01486e487c31194565439394962b920ecc0b503b107161508b6c820718c40e240df819e17da064c58712f632ac6608ee2811b032404680df0fe61eec4e640df8192023433780df0206) (ReplayFast.packedGroup 6 0x3ce40c542d98c460b62289cf9b0e3d0df61e2837c88c703bc23140ff81fe11ea27dc58b16f90f962fa83e487c300d43d043a386060f8216cc61d05b10c8628b8aa885cb18d456b42dd8b1a0e8a0ecc23b0de102e605c81d8850f24e4637425d85c2341210fc03504ba087a11ac235101907165718a3c80d313ec1728069089a11040e241cd9c1a109c68b8c8505ba3abc2f18320838b0a847068af9040a109c5498f39038a0a1c06885c7039e3adc7578529000a288447b40699c1a0a8479c81cd0b7e32fc03485e31b350bae175836e89f30d9c3fd44f19b662c5a056c6570c6a02b423ac36312690e3e54b85a082d713ac0b5436f902626d218dc5271d6d0756172836f0ce107463258c04820304040ea84f90f2d04060ea879709ee04042aa87551ea10406797831b03aa14744ac810108ea074431286591e221e241c741d19e5e144c0e880d101ca14f418d80710a3a27042e3826108ea2f721c7c2e702ce03ac558410183aa1e5c27c81d50eaa147429e81010f2e13c427b8ac708f6168c36c881f071d0c6e29e8475103a25443fb86930c4a3c4418d85cc8adb2c2c216cbc507822ef20eac1d51636254429e83191e5e147421685de8aab11d430941d59e5e14f42aa86910d26189478881a903aa2ac22aacf2f0dc211d43fb86251e220c6c3fb86230b9911d623a885e8a2714f428e80cd0842270223ac51d0a7a155423a85131e5e19e430d81d10fee26a42e3829f17a111d6312847514c61a422aac51d11ae3c4228cc3f50db1113e1b98e5e84932b14124440f8506366412f42858046004c2d6417f90121e920bacce90b3d02de05b89a4825b18cc69a851905ee113c2c0859d101a112475b851d0a4615cc2ba856d081e1b240bf8ac702d20a142c08175101a319c78b860f05ee1fd472385e519aa04b20bfc5810b3a35c40bf4519889214642c0859d1ed61cea28cc645101908d611a8e4c8a2333f4633449f8c66127a100c94d120e23e4100891c83f724144a5899303f6283a285c13916f505be170816e88c3118428142db9e822732095cc4702550aa606d8cc7006a3712146c5250db1074629e87f7051a1a42095c2a916b639a2008c13700220bdc32f892905b5004640683d509320ef40f480110b4a0eac51482bd0e52142c0438089010a022c62b8c1d19be340467f8c9d01a63d6420a871d0e3635ac0958c8905aa33c40cf81d08a1718cc008857f101a07a45148ad10f961fea008c80d0b523c5c06081e90022167440685a90eca18ac763400992560022253c5551c3d0f561ea8e5e893700f467840a98042009c3f0403f807e394438e87211ad61adc0548a1e88c715c4664442b87ee015a214c5190ab104261a484291aca35bc084801d165a0602084c38b1aca022c013801502123022202ce8f1ada29ca1cdc0f5094d0df601b877485fb23ec2f342d787ea38f2167c253042d06f672e8462835b06b463941b1967a19e20d5cd03181902de44c8111145d00366498092800b10945e04003883a169c00280b7001a000c701839a82f3133427e8d0482db082409fcb8502733dc409c8961183e256a09cc94912c22642099c6dd0c1101a603486f8821b19742bf8a970de616741be8c311dca2d42083c9d305da295207ec54706322c4c06840fb9a9a3462034ca1705cd007e10282030059000631984211cbe1bf47768e5f101a108437e84050b02022c3da801f020e19740008b6900d203ec07e8175092e06f40aa8bdf05ad02564a38ab280d318942c08929012a125c6818068812b04e40864069889a01a469081390fea183a034c44d0b02397c406805502f2125c3fa871f0f9e37aa000c01f0842397c37e87b5101a11345ed810700aa18cc04583430b022cd475f83d307aa08dc01381e903d6393438f85d50c1a1c3c04a890f101a397c2c087b51d7e009c21086fd089a2f6c00f8107011607ac3878e4d0c1a194c02a863306862cd41e98069091e0002034c08b046e10143da8e5f101a108437e844d17b6007c02a86330686160459a81070ca607ac1ea81e91c9a183475f80270e1e04cc10183d30ece000472f85811d7e203402a863308421bf40458343166a01a42f382fd0d0504ce4068e5f0b023afc013870f03d6393430685d503d20f4c1ea83c9027e1afc3bf80010fb2126c46e40958ca60b3c0d881ab012a2b9c09f41079cbe203402a863301161604494844d0c5e2d340f481eb0ca204cc38f401f9cbe1ed41e983c908421bf4202801f17d6022c210880d1cbe1bf41a1801f02da1ed41e98d7f089a0f54319810701f6142c51f41079cbe203402a85810c66041c1808b4d03d61604726871f0c1a06ac19a413f90b6217442b874b10a9041e18086330c5e041c09f430183da25ba0b6c7b51cbe0f4c00f8d7f101a101421086fd089a2f6c2c08ebf07aa0154045863302da2d34180880d1c9a1834130879a8603171c11acddd0c1d05b672f880d046a160404586331ace07ac288871f037a05b40e782e6846b16043198cd10e1d007e3da85811cbe20342028237046a007c101885e825b385419a83010e8e30d44278852803f0f2400f83d308421bf40458b69085605d424b812d0cc10c061808c208cc312ec0de8d210cc2055433a442b82f210aa11acd9703d2319c11a47b58842397c37e85810e761ece28f8eb68eff20b46718c2f19b2))) (q (ReplayFast.packedGroup 6 0x34042608675079a023a00ec07b008a31c400c804318ae053c0b08c89194e38fc24c84e71ba61b5435d82d70e91003603d8045002a010c0068c7118ae057c0c481af02f63272006c79900f60114638874f19f21b2465d802f0032004c00b8425001a33fc1d984b70956288c1268c891a0a31bc024805b01ea11f471a88cf198a22ec36681df06ae1a52006c07b008a31c43a78cf9005e005400980170086315c19d81c3194e03540498c9d036a060400e84ff1a0210541fb800d07b9024e3cc804318ae01ec00b80130e9e33e40228c710386329c06a833b0d9232ec01780f7038a34140a78e5919120fd472d8093057a1ae407c8f1519e23bcc66241c5898a11f41df86751062146446141c382c2118c68283691ee5070638d86d714e634140a7839b191101ce6e3807282f30a142e24133862a0a7c0138b5b156217342e78623186503b61768a5e8163186c31b80b102661ff407680b682671964098c0c90f7d04be3bb86a71e1502de05b869281db17544f889f8816f3b142848678816302c4757885e8163196405886550ec60cb40e981cf16aa183a058c6550cb21d8c30d862506660cc4076812f02f202c414e86790a4208dc0e186930a3617bc09840b182f204bc32a865903a2331419983311d6e0404076828f037e193432c86550c6e148428f81c10162023451382250cd21ddc35381330ff902c60e28a35016e28bc77a84c70161070614786550382086c29e86550cb23bc42d041c18a3e04043268913091e14dc2084179825e040432a865903a20ccc30d81c10cf21e4c290864d0caa05e47c2814b028e34142b98891091d070e2a88aa6838319643268787019222544d0412f8666075c0978333066214ac34986550cb21d8c0e78070825f195432c81d106660cc4326812f03de240c32a86590c9a074466281ef066606fc198812f0382070c10d878483df196432a8333037e0cc40e8812f038208b43f241c38c9a195450881c30bee116c4ff41c38caa1934508898b08b6261a0e0c1d10382261417c89f4838333140e088ff05f224320e0c21b12be0be44ce412f81da196432a8299038603240f7812f03822b62097c12f13e21a4a0f7c659038606fc32a81ef045a28e44a18f4f15bd07be0df81c308b61f920e1c64d0caa28440e0c1c11a0e10c46ae41c19a0e1a1459441bd8bfe13bc068412f8eda10cc6ae408b9e72022a082c2e10b750306186830e8117022404580c1018611e2056c8c71502070c55c40998f5a00a673e87930236009c253829f005202640e040298c6a008423a812f1cfa375c0de81ef004e39f43c9811b052204bc01083f3005a25ec0568ec5005102b66eb84650c6a121c1cf8105015907be01384a705221dec1e340278026009a0e0c01910360932014c4e500520fc412641bd88a20a8479c8bd100e906de6f88264825f11940978c1117f228242708e530042046c0de844f09d23d0459f824d074a0fb40e081ef05360a8c33e839305ce08340db86d9093507be0978bf91ca6304408d844f1e822cfc1268c7f0ce607bc2e386d104c107be729812f1822046c30781bc838304bc5fc8e531822046c0de844f1e822cfc1268c7f054216dc2e3860e823700ac08d41bd825e11945048027049a04bc18184e11ca60e945fc84651412009c59f884118fd009e01182f7004d04be09787ac8237163c08d412f86e61384620836508ca28247298e7b0a3e04bc10681ef0237091409d40fb982a0832013c20d1e5900860de8021056a0acc013808b005a0d2453b4027804e18d407d848d0cf103ee010862b0ba202240de82b3056a00b463f86350cbe009c08d8cb106a20eb418185cb038203ec2f18450838307042e880890dc5070604583e8837b18d455d84e3004e01440974027804e11940e081bd00aa1b642718410837b0084013801900260acc126413b8b9a2bf42e8402780420acc15a80271e5a00b4534834114ed04be36c8410804f00843158f9b14d2008415982b506da0832010c0210f1a16042c7865f08ca18d409b8a6909ca145c0138375041a3cb440140218cbe1e34010858d0b02163c2328635037a3cb443040218f1a16042c78bfd0cbe04ec01083770a2e1eb4097865f06220e8a1bbc635091619e2097c2df1efa29aa013c7ad09d611c409d8f35025e0c34013822f05c21862097c2b518c500860148021004e21840978d710e6a168c1bb815d07f50dde23882b5004e0dda2d1c0150042009c1aa44bb85c21eb21fdc029002a2d441fd4377893e29121aac63306d6166c5a440b5816a2a6c72f42878a9a0e7470e40b58be202d43d64085810a0224043879d1e961f4205acf3906223cac2cf862b18c502a61bb836712e218cc1d5857f09f60d52008c65f0c660eac143878b0afe216463080a906ce0ddc27d80111ad21f2c16382c9059a02d405f8d0b0976115c6ca8dcc894f0a4432b8b57094e17ec2ab404d83d20132027c387009e09922d0ccc31371027e12f809e8b170bb45324575884e25122b9c3eb0f6232f22aac265008e24ba1f8c3f11e8d14f617d82ed1159133e3f284cf146d06ae17682f3149102ee2c085cd0dd202ec0d54527952e0faa1f8c02700420da439a4291817a030c2fc84a6823b0a44305411b823a046c1f889710fad11a631f8c5c855308f415440a9802a02a21f6c46907d9145e2c385fc8317) (q (ReplayFast.packedGroup 6 0x2a4c52d861501c2095412c824301fa02dc083c9f1066903f62c0817505ee11cc319831501fa328428686df01ff0e7c76240fd99da317c06b8cd704d601742c0817505ee11cc72f880d0c660c8c07e8b4d073e1a242e5833f1a4e34943ea8b5b083e068403c8703012503f662f825d0c4e03fc0d489a918fa0ef403c818919950386319880d1b0a0974070813317b103860588d050d221fbc2a8855316be038419a40e780d21eb2061c0c3020e296444f8ecc818713646168bbb114a14c445940b58022290a034cc010c6619e403480778812397a034c069025a0732034c12d00d1006e17d88b2801319ec758801a800301dc004800100221dc439680c305da2e5c3ef884306b202d2061c0770012000400887710e5a1de417682fb0f861f7c4218a370f4a031422f87e50992273445c40b58fbe210c6ba8a3680ef217c00082ed05ee01dc291851f0fca0bec51b80af88a6229a03bc80d040607e400080110ee21c1c235857f0c6619745f4862f0c5a0ab43ed8494801301dc00480a185c22f7203bc57f0b3a0d4c27c880d040634546f9807700020bb400488590c660bdc380847311fa0b845238a491bf6294203bc2f3000300046f9807701421ff203bc0af00ee15fc000880d0cba04b43fd8aa302e234740ba8bf505ca27bc2ac8d251a0e0b1c24240af800215fc05087fd0d822a4c68e81751e721582050c0011ed6180c22881710fca01dc2bf800100221de43a28379015e0b14161856106520282057c00102e21f9403b880d0cba00443bc87450d5602864f7856680ef00443bb86a70f5a19bc40885d5008f18143fe400180ee011c00088590fca198c26680110ef21d1405081bf0ad214ac42587ac814301dc25d87ad06220cca03bc07700022164023866309fa133412e4077808e198c000885909fa1334682800110b2198c02387e509fa13342bf865d00221de43a2880d02ea04342938203186207041668207058e05a455081bf014211cc4f785688003000425187fd008e000432e87e511f60044024c7790e8a1ddc35384ae8003011c3f288fb101a15fc319865d00221dc4396807700921ff40ba8f79192a17244498f9b000207ac1688b4c80931de43a28bf713be21345e9404780221dc43968047009201dc3b78d310e7e28dc0578c2513c502be29a8c3f179e34aa03bc9fb164e27b44268d728093147475b40478a8e0404319865d10d234d42f986331d8a2a24168834c8023011c333863d0022006c31d89f5195e045a023c01b0022199c31e8047195e06aa023c0110cce18ec31e858a8037199c6ea863d002227ec17d88de8023004400d8dd7004237544b3401b802200842fb804700360044010866b1baa136423780ae808f006c00880210cce18ec6ea80b48037006c33584c50209006e008802117b90046335801100361f9426a88228023030c03b80470036004433584c51cc6150c3c08547026e27645f783ab08e234dc296828d09020d1423d80fd0bbe03c402440c38036199c31d85048153136467b4077803601da02dc0a90ff5011e5ee801b85c205bc33584c50cce18ec6ea8663020a2a142c48ace8023016c00d80110cd61a94023405b80b6006a024c04902d1006e00d80779baa208200dc6e50023006c39b80110036016e333863b0c7a375439b8add090619fa00dc01b00b6199c61c863b0c9229345ff405b8cd6006c26286670c7618f431b8dd5154a297441f8add0e1617842e482e306d1006e00d80118022008433584c50cce18ec6ea807709b202bc02d80b585de2652057c2ef12e501de177898e80b711944f983ab1e6a016c09e84970186203c2af40118cd61314333863b0c6e37543318a85159e04dc00883ab1e6a13ec33685410c3e11b42598dcd16e202fc4428077151a0f642208c228037006c05a82eb0cd61314333863b09b2210c05782f3140902be2f48d951dee0eac4e384b305aa02ba05ac0b50cd61314333863708ca00840e180e705d6006e05a866b098a199c31b801b08ca00840e1874101cf13644218e530db1006e07380b5062e19ac331883705de006c7a08496808f131409681d705c2110c77f86d9040e011c54381ed041d070e31a8d671946082c24941c18c662d0a0d4cd7107060ada0c0c79907c105ee3cc893282bf1e640ed41478f3230da085c7990d8d04263cc86ca81671e6405940f98f321b1207bc7990d8503ae3cc86ee81bb1e643b440938f321bfa017c02f17550026049880d0afe276c1038c1d045613ec42c83bd0c66197417b8e5f171e05d427c892900121f2c5a6810b19a20fcc09d8c9d18e226346f6824b16e6315a049c3c91cbd023e67c85af19fd016e11585ec80af247c51d404980861552022c5e3046900e6626824f04a232d2017c007166100760cd818d043200e417a8de8802b063435c86e70741003607587990086315c03d86c90e9e011465d8cf918e20034683801519fe106c0e086bd0dd60074682814f02c2322459d8ca702be03d425080d501ba1d7c0e38dc119ca092c1918267054d007619d847d077e101426d8c89028e329a00ac00d1a0e01ec022802f002a1d3c3648043003a33e46388d0508fa315c5d78049028e322474786d50e4e36843ca8c9d0352060408484ff1a020fdc19e841707b9012667c8c711a0a11f462b8ca702be066c2b28057042a10ac1fa85190496) (ReplayFast.packedGroup 6 0x1d40248f9d0046187c60d8b5e80eb012414f8f9d00ba01e403a8b5e80f3008c30d8b8e80eb151422c406780923e74033802305320a7c03c8075019218cc09140798c36196a03ac6311429019e024805d0c6618c4104806702722dec193832d132e18cc104863102722d9c0248f9d0c362e2409580e3162a06cc134818516b1019e31980290192245a02ec049054a3e7414e861d004617ac068861f183614ea01ec03d0192019a024c04900ba003c30e8b1080bb015c31882e70c6608245bd813903fa0804014831f03f60c1c5d340578b62032a024c621009209fc13e8c5a809320ec0078be2804701d45d7832d16f20c9c5da81990c62012450880230c3a01dc125829900ae03343bd8d510a2a25545e68f1904ae01845ca8b23170a01742d3803b01aa2f141a480790bb2176c575407984f2033424c86a302120fd438983f309fe153c29c8bca80af01d402480770532092c5d7832d16f20c9c5da819900463e7433b861d0c362d7c20980570a2a30f478c825700c22e545918b8500ba09d401d80d502fa03e45b286bb030a024203bc6330c6205b203ac0231f3a032c055807500e2186c34689cf12ed01d601180ab019618743108227063a316a024c02300921ff4064812f00210126011804900520a3c3198ae91dc202d2030c6330e31012631d8023051e3d0c3fe40238c3a3e6c024861d00c2008c03a8d0303c101d606784250eba031a017cb6b0b95008e0248143029e018402480230932186c31086310c3e084425c8425130225a462d82e7005d0186024800f19f604d403080cd180e06ec10880c680c3012409a861b0c3e059410884be8093008c00786330c6218d4024806106460a741528f9d00ea082403b884316162fc45c28035027207ec0648baf1276244478984d716f20bec3c18de880ef0184319800f041218c42208213027d01860248023001e18cc318820905ce23a46628b7b04720dea024c00f0c42008c62d827f150e0b845f14023801e008c024827d045e005c01584eb0c6618d44218387177a2c2c73a83c11789008e13e861b0c3e078c0748017004601ec11982a7026e1c3408980c0809309f400782330142188477f8e6f1d8d011606b8253052500e626b80a88053004c3d640278ba6025200fcc4d0072054c6284013809200a40098eb7003e148c0628045004e0c441a286330b02397c3ea825b035203fa013c01310be007c75b828d018a01a40228335053e009a024c1d7003d00a600f81d710be004c00f80c505ee011475b828d00d2112c21c8b5b066a009e112825b1cbd007e009802907aa004c42f8029004e012403b80850c66160417b806108ea38ac583801f066e02c423881650fca12f4335852b1aed01260248077008a19ac3bb87790d4e1d14176836f05f602bc1b78077010a004c42f8069095e299a024c01310be1f9403487fd010a01dc0138a01009219a203bc4cf00260bdc014885f0cc60264253807919b500a6009885f00d2021c014829f00c208940994061901a004a014c013101a004c75b8045005201dc294402980261604013885f00c2080c79e8087010a01a4319831b08d600a4317836305a621840b484f308a10186042808710be3cf400985810626074c4f880610d19021e04280130d1e041c0098eb7008a198c04380bf01c2122405c83710a51038672f8012810f217c14f8299010a1a3c34880270ef6155c350808718ca1fbc3ce40bf90be02143488057004e004c31980450802156c05f81b902d20384679880d0c66166c668801e81c3021402284010026217c34880570ab606e40b480bf0b0a217c14f8085004e004c03486330b02203468a8cd1044a00b45a58e48810b004c311859d0026217c03486230b3e021414f8225008a03841b3837117f50386009885f00d2021432b8eb70cc602e437b80130c46167c0428e2b0cae009c07082bf0d250386193894e8173122427e40858026188c02280850b96350c2ce40b18602339a042c687020e004a02bc1c90d21004e0098131010a004c09880b1087e1cdc18880450c0e0b8416d805681630384098408589d60412009c0130cde04c2009c0850162004c2138e20802702c4009832d175e34d415f4013802602c40428f3d1ab2109c077884515162d5a027cc13009d02c60588281169d02c621380130172004c0428b251e7a273409840858e6e04c2009c0b1139a004c3378311057e0b840424013862204040118013041e1b6422180fc82030c643378071188903f678d832e817304c4188831901723d0406840b796be0a7c2a48b56808b011442f82db016d038636c8e5d139902de0228130816303240f94045808a217c013880d016e0384058865509de17fc3fd869b079502c601380b701c21d8c07e8163020202c419a86911312154c5af4101816e009c3b181011d6e03f40a8815d098a19ac40687e50ef21d143bb86a70b020814101810d095e1ff2086c6870b961b6c2868d2081fb038407e8313062a0434343833f16be36045ad410d931226a45af8d8081fb02c4485402785c2217c013891481c302dc3198c4b09d60ae45c4831501fa038440640fd8cae31a414386df0696234a070c6570c662d2c2e185c70be6234c53683011c3902de31980b718960ae42ca854d073a20342e1830111a502de08087b31092217c40685810f6618cc1258eb71b0a)))) (q (q (ReplayFast.packedGroup 6 0x2ed40d38b0b170a00d40078ba5047a09b406d8bc900fe2f142ae808700f615d4041c2a9173501fe1e1841b021500c630d80510d22000c0188451127e0ef4666807a8063186c02886910006003c018826514ea008a03dc00f16162e945c28bb517962f3406d823d006a09b40d3841f021500c6018861b00a21a4430e89550c020ffc03d884303ee15b203dc61d0c360144348803112aa29d41fa8003001e0ef45858ba5170a2c8c11e83a70f2101e600780db01a62c62018c3f500a2000c0078413084610d4421807916162e945c28bb5179600c406b825300b209b40d386a280a318747cd84250a56000c007805100822ef45858ba5170a2ed406d823d04da01ec0778d59143a15c422b83bd07ea01bc35686af0d621c5c39286bb0d3a1e445918a75178e0cf41b0807f098a0f3c5e2808311de3d6439e81a3033e191c252407f801e19dc5e4847d03622ddc0aa833080f7003c5d28b0b00062e1411e80db176a01445de804116f20cd4038807b0d6a1c1404b8e2480f701bc1be83bd0ec22f22038c199001e2e94136823d01b62f14216806f02161ad420e84150e0a2f345e384f50b8e2e6a02ec0db0c6618c431a826d03320c940e58823008a158c26a805d11da02b423b85930e6101765d88b1d1c4a092c052404180fe2c040208af480a31574001800f16162e945c28bb5178a036c11e80350066356450e8571077a24fc03783f508161abc59186bb0f2100ce5858035001e2e9411e826d0cee18cc31a8b79033200cc20a8bc7080e0d0c1ff8b23146617740d840339616003c5d280db028d000e01780028047187421b85ca800701441de8baf001e19dc3198003079e3e945858ba5179200dc01181b11efa2e5416586ad0d6a1c140078ba50c663df45ca826b0476036c01983231cda0a4a019c6d31b6a00cc0078ba5028a2d4c3198f7d172a05545bc8757057a08ec06d86f5176a065c13580590c6a017409280f308f5017624c849d1e6e2f2c5e3873308322f32019c00f174a18cc7be8b95047609ac2d2822103ba3a82011c6330412014400183cf1792001c24c8baf0c66008c1f58cbc8047003c79e83cf1792001c24c8fa508fa043c5858ba501b6108c1de85a500461b3c0198b5302d212740778bcb0ae21cac0d78d5f037a333a019c05d02921e240428b78804703d40118b52800701441de8baf0cee2c2c1ec815d0362000c0a88b52801716dc104400380060af4287816316f1000e5e28033000616a45ca4003801e2e9406d89210d5a002c5e586d301ea08ec0018e85179a39145da40338c3a186c6078a0d0b79008e01986330c860824007814900e20af4166807b171a008c5cf40718496003c31882e700e20c8c19a8499081e001c5c981d9174501ee019800f057a0b3403d8b9300462e8a03dc47d00b901c6007863105ce088c19a405d8c6a0b844114051908615b45d78843001e18cc2118b0b174a016404380db179208241f5824b076a0ecc2d28499095612c45e58b53034a01442d98b950476017420b8bc71f5e171c130405d84d603ac04982bd0646248a028c1a5001e2e9406d80590cee187430d8bcd0b7209bc20f8051016606c46b58a1e80af18cc31a834307fe0e2202ac6330c6a0f246fc402f80aa003c319863504120fac7498389081606da011c23b04d605dc165400f805e0174011800f1f3a2c2c094884700ae01c2011c00f005e008c30e861b00f630c458580191aa501ee02e8f9d005e186c038860d084e0afc02b891f016e354202ec00f005e210c011805d161603a43ac807b177a00641db8bc5077e23045e4405d805e008c30e88d9181d003e0488f9d005e008c319861d0c3603c471f83b9084600ac04a8455001e18342dc827d1bb22f8c109805c812b024401780230c62359431a88431eba021c5e484fd088619dc10e82570c3a1742048c02f1086008c33b86330c6218d4216838108160fd45918bc5175e0f0c5e484fd0ade15dc2b1815d17962de47d581b0810f0f145de407f806e00d45bf40799646028c2b6402f9f3a00ba028c05100fd01de248894080eb18cc318863505fa123c0fa81ff09222b6a017c0f1005d018633b8b0b16f22c8c5d7875b02ba06340d8402f810e01e403083bd108e00bc03b824b178a187468180230c362d7c03a80910b4a16f46cb82831bb22e145cd81dd012a11145da827305d209045b286fb036a1e2438d8bcb047e2d4a04ac6330c6229bc4de81ff1249024603b800f0c6228441198d51172a169c5e6407583260c8c30d867b16b60ea43488bb5046606d40dc807480f303c403c8847010f015c30e8d0301a210ec15540798c6604c2030c61d1a06018402b875c80c31874681867700f21124225843f03ae13dc41e875d07a2108c39785790a7e3e7c16e81b905c204ec12b806105062c2c5da8b5316462fc43e48b9480bb0b8402e829f16be030441c407980f218c420840798c6a008c3198baf05c203242488078810b060c5b24079879e2f2203acb5316ca2e546f18275061500be06680bd019e1874038802e80cf18cc318803d174d0126196832b1da1008e01188470091017631986310412142a011c63300ea0824033805d0092008c31886350c3e01e45c28139042603243d7808517da10fc295814d09aa2f92042c84309ae2f2203ccc4709ce13ac592407580ea01e42758f8e80f3) (q (ReplayFast.packedGroup 6 0x94c2a58b80803b003c5d0823d005e2e0200ac003088618c431a86330cee00945e4800509fa12b4001800f088e0ffc20580790c1e2e945a98bc7138a10545da826d034606040178b84800b000c319861b0c6a187c58580271086005400284b9072a0e042218102800b005401388431616000c3198635000a110c1c0801c800b005401388431616001400ec0871791001600280151796009c58580030c06003c33b86330c6a0e0420583411eba0fd40128aaf1826013c015803100aa2c8459c8295003a099c3ff8b7480632e0c0118b2a802b009c31a8633002a2ebc30f861b0c62000c1c08443022a0ffc7bc855c805708f45c24015804e2c2c0018bbd002a18d4319884308860f0400780050c1e2f141ef823b047a2e5408c8b84802b009c5858baf17962ef40b1861b0c6218d430f811509fa054424c815d16f200ac71e80e50336036401b867703622d4c00a8b2280572ebc0ae867703622f2c0cd80270c6218d427e8499175e0544585802b00d61ab43698a1f16a500ae5d7815116a60fd401386310c6a13f424c8dd30daa1b5c35d87491646003c2018ba51796066c58580d900b208ec11e8b850c6637b40268b871722105c04040159ba61b4c00a4027975e2c2c0138bcb07a60f3c1de815102ba19dc5e28bbd16a606c420d84a1007d009e001861f0c36009c25c8bc908920f6401780751709009e001802b00623e9417f861b0c3e12f4007860f0baa110422486330c6218d45e48bcb16a601dc013849d06be2b04014868114b900c65da8fa500062c2c0158bcb034e186c348861f097a110422483bd00b2003c31986310c6a00dc5e48b53174a127403b802701b609b41af806d158633dc356853301ed00ae5e58003089200ac5d7814916f100ae5e485650fc9008e3188635099a12640034019801e2e2c11d8b9c8017003c31981e9001500160078ba48007000c007803100560ef400c83cf07a601045de8b0b174a2e145e280350d5a1c5c00284990a0239442d2841b083a2f2c7228bcc800b00ac1de80191616000c1e98041001e2e945c280350d5a1c5c11e80db079e2f1401880230ade056c3888bcd04ee2e541448a1d000a039403082531645008e1e78bc507a62ef419d83bd1796106c1cc84a116a605445d740198c3a00cc5e48b0b005600c40018019004500d611e8e2e80470ef40078ba5170a08f406d803500de1ab43698db51f5a2e540418289001e07c401180e504ca35ea011c089000a39945108bcb16a606745b24019961600ac1de8003001e19dc2d2803b07923e945d28b85008208f406d806f0d5e1a740118f3707762f1c00c8339008a06c423e836107ea0fdc5eb8b22808b18d408f402380560ef4001803b079201045858b85001e2e9411e80db00de1ad438286af0d761694018867709323e7400381b100a60394022804b172a087c15e80ab16b6008a029cb85001e2e94319863104ca2c8c5ee813904260fd43c84045801e2e9406d823d00962e54135821f057a02ac1918293008a092c0538b2280970a2411987ff05923bfa01dcb0b00560ef4001800f0cee2e945c283d9178a08f406d80350076126400388c503622f1c0298056807700ac1ec8003170a1694018800f0cee186c03a843f024e28940bc87c71c6e39145a240338842109c2e5402b800600ac5858b8517920144038402b908600c4001800f0cee18cc31a8033161601645d28b85047a036c01a803b085a2ef41ef88f50056009413185a50846003c5d286ad0d5e36d435d8fad0f222e5459182890b6603947d78bcd01a22f1c1378193083100ae211800f174a39cc3b083b5071612c45e5802b178e2cec512841702be2e5201dc00f174a08f431986350702102c1fa82cf164500ce0a5803a80632c2c0198031175e003c5d28bb504da058c19a8b7917ba0c9412584ec807718c431a80ef1ab215dc22c84fd0846031a019c003170900c60018b851616012c5e280350062012c01d8bc9077a1694007861d0c36017c5d28bb50b7a303c11e80db04da00cc145806f00ba03bc3568bcb0e2e1db47ac8bc680bf012c1ec803a80bb069c03f403b8096000c421805d1792210c00786330c6a01c457d8aff160609b402f83bf16020e041ff840b07ea2c1457684150076035c12986a30332069c5798d59161101c6421800f0c6618d41e283c3176e2e841c0840b047a0fd41678b1e80bb2bd45c083c31705012e01880030095015642186350072134a025cb0b170a2f2402883c91f4a0eac03a8b85006a003c5d280db047a0ef403786b50e0a1acc38a86ed0d5e1aec33b8563087e012c02a81b108fa1b6426e4055821e01542b88141179612745a94055801e2e9411e805d1769012e5c2800f174a08f45da8677000e06c402a804b00bb0cd402e8b7880ab2e140078ba50c6618d41328b2304a61e444c1897480a3108c33b8843010e09ec02a849900a6001c0d840318006003c028803116162e945c28bb51796036c136823d006a069c03d843f108601c45e4807f010e15745e24071887e003c5d28b0b00062e1411e826d0aee2de403883b9071612c45e38b53082e0372038cb791616000c5c2803500e101ee001803116162e1401a8bb5001e2e9403d8577066a2de4192808500e32f140198070810b18d441186330aba0f3c5de884306b20d7453f407b80a2000c30d86911796) (ReplayFast.packedGroup 6 0x13546c687790e8a1dc439f872d0cc900263d68013019200443b8873f002e0024233800708ca18a422e8f6b0fca140c3d1802c801303243d6885f0012005c046801f00221dc43a881f90b320d4c1ad88430ea600dc0108591004a1f9428f8031000d00de608811a804b03ec046401f801231640048c48802f03243ef8009002e00443b8801f18b226b200fc7510c22314c1b781f9051a00aa00bc7df00221dc43a88009002e314c0fc86d8802f002417682f110ed00262c8885f00120324008877103f236ec1a9801f002e1e3c04e820c803f012c00f40098f5a217c00489cb081a00aa004c009019200443bb86a7004a0a3c1708cbb03fe182c4894025804a004c42f808b06460324125826504be026c0218243048a0b845388cbb19ca307406884ed07ca09ac5358cc4804b10fc012801f800e39f400480c9002200a43b887510fe61e8c3ee87f10d2e15ec230400980121eb200bc245105d0026064804b0fca004c00887770d4e005c3fe83f900120e442c384f1000e118473e87de802f032442f804b0fca062c73e8007002e007c17f837e802f1f9400980110ee21cfc396859113da00b40c88b0d1086043c170801702d500b644489bf02e627ea00fc0110ede34c43408d91104e17540284017805a005c09887ad006e007c0e78017008a04c412e8137009a10947c54037861a298200fc4eb02c213143d681cf03a600b400b8045005204c409b81bf0092007c2958054803f210c0df801f007a2fcc261803b00ae00dc003832b10860174027808e803f0cac168864f0762030454a88051cba007c18287b6809313ac4218157098a073c0e98017008a04c409b81bf18c629ec3a6877d009214ac76983b118e20344032879d02fd012600887710f4e33dc4008698805b12ec09840178f5a0164098813705c2074c016801705662a1c0248f191c22027c132402d82620b8402c80110ef21d1409b81bf005a017c3f387e5098a15aa02fc2e10db202745358265065629ea016c13105c200b415a8a44805b074c09882e100be016409b802d05b2083436c8a6b14f6030419583e316c6172a02fcf4100b3011401481310f56016429587a9000e017600887710e5a0bbc2fb852f10da25744bf811116190166022813100221de43a281bf05de017455b805912a50176432886700b313542b44057807201563d387e4808b00a409881370cbe13940108cb108ca06bc646880f008a137c21e86d880a70b044db4051831e001a026c029098a00e44218f3507562d1a022c51f0089012e292802a8007000c41a4045800618e2020c0030e0100fe0018eec807b000c64f403b8006018a01bc0031a1500d60018b348067000c317403188a628da017c0030c5215f2012c0031b0900760068d05004e00740fc8019005e00943b887770ede1de438386a70e121d140198729006a33dc17982fb104600dc15780310242052c1eb8468806f05ec5164035800639fa019c01d03f2009c01780250ee21c1c3b7870900660bec01a89bb1046043c7a481d702ce0bfc0908468806b009c4474033871a198c0138019005200bc01287790e8a1ddc3a187710e0e00740fc813119ee13f425884a90062185c15682af093e28b451885ab145500c615d810f1d66059a017c1310b02009c00c8843005e05d41a98023000e3ae46b8838308a2223428e8320805f210c2ce808f0b0615fc73a400b8b02002a013ce7d004d00ae0018678804f00647b58450804b00a46ea83fd0ccd008e26b86a915c1007640681308033217c0738130802b160444d869f000d003e0d683ee801704ec12482471a71001e00382ed1259001e45382fb136500162c383e503ce1dac2e6400380062ebc0ac800b000e0014001867707a22f145a987390361002e55f8002800f000c6a58baf0006056442180050cee18cc3188635177a06c41df800b000e2f14480849900860872005c4d1000d00165d7800302ca2f22001c027000a009400586210c62000c62d80228007003c0028b9d00162e2c1358aff01b6006400a83bd0006180c1918073052d00160128003002a001400786770c3e183c226801d1a9e153c3fa401d8006003c00a84490c1e18840058005005635244198335003900ae0018015001e1134012800b0c662b4c72e85c4804b000c30d8027103218840138003002a112400284250016003c30d8a4f199e06e419a82df003a009457f4027800a000c00a844d084a18740dd8a9d0a25009600a80030892001421283bd001e293c2ac8ccf0d1606d427f8335003a2dbc5ae8025032a2ecc599815d00cd009631a86330c6201dc17e80c901d9007631986310079002e001800f0c1e000c00585e11e31002e00285d50a56003c005825f170a18cc318813900520072011c2e7174d00763b981fa802b00540118b0b0006110c00e4015802a014458540238c36005426286350c62133430f800510862c2c1e1802300a212fa011c0230c6a18c426684b7166e05145d440159616003c3198635002a00940138ba317720e0445a834107ea2c84609802b059e2e0a013c0050ade009a012c015000a000c01284431792009e3188635095613f2012c6350c6618c442189010052001400a8bc9085e19dc30f8f7f095615bc2144015802a007642186330c6a0e042164015908610b41fa800f0c6618d400a8ba108162c7c00e82170496))) (q (ReplayFast.packedGroup 5 0x1c29e40038052003c00b85810002000c00c87d51d8a037c6664007801e210c00b800510be0004006800b0026397c03e8353000e008c3ef400d80220bb43bc87450eee1c8c0148843025a01a43f28e5f00360d4c0068d290186270a007c01710be039c42f8001002e003c01480030db2001405d8255030e1f0c29e87fd13ee0bfc6fe4013800200a400282ed030e14f417d87fd007e2f0c320400f802e113c005c003000a000440a80290fbe02d43bb86a705da0dbc17d84d50f3e2284457811d0561000e00b858112d6005c06280171cfa00a4421885f000200e405a87710e5a000c03480150fbd000e42180171cfa00e472f880d10be2a4c68a82f700160d54001400b800a198c173801c8007210c00b8e7d0052000405a87710e5a00e42c08e5f18860d4c0028663000613f41cb8d1e80130bec002c0090f7e001442f80010f5a01a43fe800b00221ddc3538c3b072100364068e5f152604b468a82f70cc62f9c010802f06aa2b245b48e390f9a165c1a34005800a002e0148186800b000400286d90b52217c40a8663001600342d089b9198a0d3c173877700d21a9c61d87fc801b000440a8ef105822742005c001102a00245058053134100160008815001200a4002800b141626840298a0e801700a400085810032226a002c007000a031400380050b0239f401480010fca002c441888910f211841a7400b8fca000442f8007000a08c473e8029102a198c00589a7142627b410d834f09aa33143b882e70e5a01a400a400b800e004c0008815133626bc16089e8800b00244408e7d0052279c0258a0f00261f92001cae108fe001c22e85d68003005c2c382f7000a000432e805b0016000c1f383450065000e002800100060bdc316800d12e20ebc2738f76801b345442f400b818a000e17b80050002016c42180110ee21cfc5f384990cba0af428885870b4a203472f817506da00e42288a97071e0d541b58041006a26346f581dd0452000c22e84b5000e0f6c6488ce119ae141c13881e4800b002c006851108a2002c00285d5001a210c01380390cd61ddc3538511008d003600587f9001e161c006802703ae007c72f83530052205442180c500561f54563851d066a3b14724800705fe366c2ea8ded00461d3c340838511a9007e06287d50c89003640a800b001e14442c3866305ce00345888ae68017002c00f80250b0e13e442c87f9001e205401f813b04aa13dc1ea870280171fe442c84f90ff6009401f800a803f37cc3fc801f0fbe132c51b40259be61fe400f88490b0e003c01285d50b81009628887fd00521fe400f89dd0b69007e51481e90f15005e00487be8027) (q (ReplayFast.packedGroup 1 0xa40008005001e000c013801105da1de43a287770d4e217c0108017001222cc61d8309025a01a43f280c31139000600280010a79000e00280010006) (ReplayFast.packedGroup 0 0x3d681d50822))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22749 : (runProg 6 (evenMask 217) (s22749,get4 s22749 0) p22749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22749 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5396 u90 90),Z882,Z882⟩,⟨(R u104 Z1952 104),(R Z6808 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z2876⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4946 u78 78) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5606,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7200 u52 52) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5066 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,Z5998,Z1554,Z1554⟩,⟨Z2310,(R (R (R Z7757 u28 28) u52 52) u116 116),Z2310,Z2310⟩,Z3546⟩,⟨⟨(R Z651 u93 93),Z5278,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1759,Z6374,Z1759,Z1759⟩,(R u121 (R u117 Z2538 117) 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,Z5444,Z940,Z940⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6854 u52 52) u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z295 u78 78),(R (R Z4968 u78 78) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1223,Z5673,Z1223,Z1223⟩,⟨Z2207,(R (R Z7393 u52 52) u116 116),Z2207,Z2207⟩,Z3326⟩,⟨⟨Z493,(R (R Z5102 u84 84) u93 93),Z493,Z493⟩,⟨(R Z1605 u93 93),Z6086,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2382 126),(R (R Z7830 u52 52) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5321 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z6506,Z1791,Z1791⟩,(R Z2611 u118 118),(R (R Z4066 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),Z5498,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 Z2068 104),Z6939,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z325 71),(R Z4997 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5759,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,(R (R Z7586 u52 52) u116 116),Z2240,Z2240⟩,Z3378⟩,⟨⟨(R u76 Z573 76),(R Z5163 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2432,Z3737⟩,⟨⟨Z768,(R Z5342 u90 90),Z768,Z768⟩,⟨Z1822,Z6638,Z1822,Z1822⟩,Z2665,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4923 u78 78) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5550 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z7034 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3069⟩,⟨⟨(R u71 Z362 71),(R Z5029 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1426 76),Z5841,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2270,(R (R Z7683 u52 52) u116 116),Z2270,Z2270⟩,Z3443⟩,⟨⟨(R u76 Z590 76),Z5216,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1734,Z6266,Z1734,Z1734⟩,Z2452,Z3826⟩,⟨⟨(R u1 Z817 1),(R Z5373 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u53 53),Z6740,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2852 117),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4384 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5402 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1961 104),(R (R Z6816 u52 52) u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4951 u78 78) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5618,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2173,Z2173⟩,Z3256⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z6018,Z1566,Z1566⟩,⟨Z2323,(R (R (R Z7768 u28 28) u52 52) u116 116),Z2323,Z2323⟩,Z3572⟩,⟨⟨Z657,Z5292,Z657,Z657⟩,⟨Z1763,(R Z6410 u28 28),Z1763,Z1763⟩,(R u121 Z2547 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5466,Z958,Z958⟩,⟨(R u71 Z2016 71),Z6870,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4972 u78 78) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1231 u84 84),Z5692,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,(R (R Z7466 u52 52) u116 116),Z2217,Z2217⟩,Z3337⟩,⟨⟨(R Z518 u12 12),(R Z5121 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1638,Z6110,Z1638,Z1638⟩,(R Z2396 u78 78),Z3672⟩,⟨⟨(R u71 Z733 71),(R (R Z5327 u90 90) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1796,(R Z6542 u28 28),Z1796,Z1796⟩,Z2633,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4700,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R Z5512 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2073 104),Z6964,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z329 71),(R Z5012 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z5772,Z1372,Z1372⟩,⟨Z2244,(R (R Z7603 u52 52) u116 116),Z2244,Z2244⟩,Z3386⟩,⟨⟨(R u76 Z578 76),(R Z5181 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1698 65),Z6198,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2437,Z3759⟩,⟨⟨(R Z780 u12 12),(R Z5346 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1845 104),(R (R Z6694 u52 52) u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u117 Z2764 117),(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4931 u78 78),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5557 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z7073,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z5040 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨Z2276,Z7706,Z2276,Z2276⟩,Z3470⟩,⟨⟨(R u76 Z594 76),Z5237,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1743,Z6298,Z1743,Z1743⟩,(R (R Z2477 u46 46) u64 64),Z3833⟩,⟨⟨(R u65 Z840 65),(R Z5377 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z6757,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2856,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4422,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5410 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),Z6833,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2939 57)⟩,⟨⟨Z268,(R Z4957 u78 78),Z268,Z268⟩,⟨Z1200,Z5642,Z1200,Z1200⟩,⟨Z2185,(R (R Z7288 u52 52) u116 116),Z2185,Z2185⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z459,(R (R Z5082 u84 84) u90 90),Z459,Z459⟩,⟨Z1586,Z6038,Z1586,Z1586⟩,⟨Z2339,(R (R Z7792 u52 52) u116 116),Z2339,Z2339⟩,Z3611⟩,⟨⟨(R u30 Z669 30),Z5301,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1768,Z6426,Z1768,Z1768⟩,Z2560,Z3935⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z5472,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z6883 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z4977 u78 78) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5710,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z7502 u28 28),Z2224,Z2224⟩,Z3353⟩,⟨⟨(R u76 Z523 76),(R Z5132 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6130 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2407,Z3713⟩,⟨⟨(R u71 Z742 71),(R (R Z5331 u90 90) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,Z6570,Z1808,Z1808⟩,Z2655,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5520 u93 93),Z1082,Z1082⟩,⟨(R u104 Z2077 104),(R Z6982 u28 28),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z333 71),(R Z5016 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1378,Z5788,Z1378,Z1378⟩,⟨Z2250,Z7614,Z2250,Z2250⟩,Z3415⟩,⟨⟨(R u76 Z582 76),(R Z5195 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1706,Z6222,Z1706,Z1706⟩,Z2441,Z3776⟩,⟨⟨(R u76 Z791 76),(R Z5353 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u104 Z1851 104),Z6716,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4938 u78 78) u90 90) u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5576 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5050 u78 78),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5962,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u76 Z2281 76),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3501⟩,⟨⟨(R u76 Z598 76),Z5256,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1750,Z6318,Z1750,Z1750⟩,(R u104 Z2489 104),Z3859⟩,⟨⟨(R u65 Z849 65),(R Z5383 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z6785,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2860,(R Z4310 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4466,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z5425 u93 93),Z922,Z922⟩,⟨(R u7 Z1993 7),(R Z6844 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z285,(R Z4964 u78 78),Z285,Z285⟩,⟨Z1210,Z5665,Z1210,Z1210⟩,⟨Z2189,Z7300,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R Z464 u12 12),(R (R Z5088 u84 84) u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1598,Z6058,Z1598,Z1598⟩,⟨(R Z2346 u125 125),(R (R Z7815 u52 52) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3644⟩,⟨⟨(R u7 Z713 7),(R (R Z5313 u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z6478,Z1787,Z1787⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4602,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5481,Z973,Z973⟩,⟨(R u104 Z2061 104),Z6923,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z320 71),(R Z4990 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1305 30),Z5736,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2236,(R (R Z7520 u52 52) u116 116),Z2236,Z2236⟩,Z3372⟩,⟨⟨Z531,(R Z5150 u84 84),Z531,Z531⟩,⟨Z1659,Z6154,Z1659,Z1659⟩,Z2427,Z3729⟩,⟨⟨(R u71 Z749 71),(R (R Z5335 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1816,Z6614,Z1816,Z1816⟩,(R Z2661 u116 116),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4915 u78 78) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5531 u93 93),Z1108,Z1108⟩,⟨(R u104 Z2081 104),Z7009,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z339 7),(R Z5023 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,Z5802,Z1390,Z1390⟩,⟨Z2259,(R (R Z7630 u52 52) u116 116),Z2259,Z2259⟩,Z3427⟩,⟨⟨(R u76 Z586 76),(R Z5202 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1723,Z6238,Z1723,Z1723⟩,Z2448,Z3792⟩,⟨⟨Z804,(R Z5358 u90 90),Z804,Z804⟩,⟨(R Z1868 u116 116),Z6725,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2831,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4942 u78 78) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1149 7),Z5591,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,Z7154,Z2140,Z2140⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z5058 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5982,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2287 76),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3519⟩,⟨⟨Z638,Z5271,Z638,Z638⟩,⟨Z1755,(R (R Z6342 u52 52) u116 116),Z1755,Z1755⟩,(R Z2503 u128 128),Z3863⟩,⟨⟨Z864,(R Z5388 u90 90),Z864,Z864⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6796 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u117 Z2865 117),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5397 u90 90),Z897,Z897⟩,⟨(R u104 Z1954 104),Z6810,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2878⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4947 u78 78) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5608,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7220,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5071 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1557,Z6002,Z1557,Z1557⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7763 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z653,Z5279,Z653,Z653⟩,⟨Z1760,Z6386,Z1760,Z1760⟩,(R u121 Z2541 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z5447,Z942,Z942⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6857,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z296,(R (R Z4969 u78 78) u93 93),Z296,Z296⟩,⟨Z1224,Z5678,Z1224,Z1224⟩,⟨Z2210,(R (R Z7421 u52 52) u116 116),Z2210,Z2210⟩,Z3328⟩,⟨⟨(R Z514 u12 12),(R (R Z5112 u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1606,(R (R Z6094 u52 52) u116 116),Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R (R Z7838 u52 52) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3656⟩,⟨⟨(R u7 Z722 7),(R Z5322 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1792,Z6518,Z1792,Z1792⟩,(R (R Z2612 u116 116) u118 118),(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),Z5502,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z2070 104),(R Z6949 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z326 71),(R Z5000 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),Z5760,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,(R Z7594 u28 28),Z2241,Z2241⟩,Z3382⟩,⟨⟨(R u76 Z574 76),(R Z5165 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),Z6178,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2433,Z3756⟩,⟨⟨Z774,(R Z5343 u90 90),Z774,Z774⟩,⟨Z1827,Z6642,Z1827,Z1827⟩,(R u117 Z2757 117),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4924 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5552 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7058 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3071⟩,⟨⟨(R u71 Z363 71),(R Z5031 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1430 76),Z5845,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2271,(R (R Z7685 u52 52) u116 116),Z2271,Z2271⟩,Z3446⟩,⟨⟨(R u76 Z591 76),Z5220,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1736,Z6278,Z1736,Z1736⟩,Z2454,Z3828⟩,⟨⟨(R u1 Z823 1),(R Z5374 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z6741,Z1898,Z1898⟩,(R u117 Z2853 117),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4394 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z5403 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1963 104),Z6823,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4952 u78 78) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5623,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,Z7265,Z2175,Z2175⟩,Z3257⟩,⟨⟨(R u65 Z431 65),(R (R Z5075 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1578,(R (R Z6022 u52 52) u116 116),Z1578,Z1578⟩,⟨Z2326,Z7769,Z2326,Z2326⟩,Z3575⟩,⟨⟨(R u30 Z658 30),Z5293,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1764,Z6414,Z1764,Z1764⟩,(R u121 Z2548 121),Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4554,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z5468,Z961,Z961⟩,⟨(R u71 Z2018 71),Z6878,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4973 u78 78) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1233 u84 84),Z5696,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2220,(R (R Z7472 u52 52) u116 116),Z2220,Z2220⟩,Z3339⟩,⟨⟨Z519,(R Z5126 u84 84),Z519,Z519⟩,⟨Z1640,Z6114,Z1640,Z1640⟩,Z2401,Z3707⟩,⟨⟨(R u71 Z736 71),(R (R Z5328 u90 90) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1799,(R Z6554 u28 28),Z1799,Z1799⟩,(R Z2634 u52 52),(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5515 u93 93),Z1076,Z1076⟩,⟨(R u104 Z2074 104),(R (R Z6969 u52 52) u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z330 71),(R Z5013 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z5773,Z1373,Z1373⟩,⟨Z2245,Z7608,Z2245,Z2245⟩,Z3390⟩,⟨⟨(R u76 Z579 76),(R Z5182 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1701 65),Z6202,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2438,Z3760⟩,⟨⟨(R Z783 u12 12),(R Z5347 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1846,(R (R Z6702 u52 52) u116 116),Z1846,Z1846⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4935 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5558 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z7105 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5041 u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5872,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u76 Z2277 76),(R (R Z7716 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3471⟩,⟨⟨(R u76 Z595 76),Z5240,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1744,Z6302,Z1744,Z1744⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5380 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R (R Z6762 u52 52) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2857,(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5411 u90 90),Z917,Z917⟩,⟨Z1977,(R (R Z6837 u52 52) u116 116),Z1977,Z1977⟩,(R u57 Z2940 57)⟩,⟨⟨Z269,(R Z4959 u78 78),Z269,Z269⟩,⟨Z1203,Z5652,Z1203,Z1203⟩,⟨Z2186,(R (R Z7290 u52 52) u116 116),Z2186,Z2186⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z460,(R (R Z5085 u84 84) u90 90),Z460,Z460⟩,⟨Z1588,Z6042,Z1588,Z1588⟩,⟨(R Z2342 u125 125),(R (R Z7801 u52 52) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3613⟩,⟨⟨Z705,Z5302,Z705,Z705⟩,⟨Z1770,Z6434,Z1770,Z1770⟩,Z2570,Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),Z5474,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4978 u78 78) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z5715,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R (R Z7510 u52 52) u116 116),Z2226,Z2226⟩,Z3355⟩,⟨⟨(R u76 Z525 76),(R Z5138 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6134,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2409,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z5332 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,Z6586,Z1813,Z1813⟩,Z2658,(R Z4117 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4908 u78 78) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5522 u93 93),Z1088,Z1088⟩,⟨(R u104 Z2078 104),Z6984,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),(R Z5019 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z5796,Z1379,Z1379⟩,⟨Z2253,(R (R Z7616 u52 52) u116 116),Z2253,Z2253⟩,Z3422⟩,⟨⟨(R u76 Z583 76),(R Z5198 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1712,(R (R Z6226 u52 52) u116 116),Z1712,Z1712⟩,Z2443,Z3778⟩,⟨⟨(R u76 Z801 76),(R Z5354 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u104 Z1855 104),Z6718,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R (R u117 Z2771 117) u125 125),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4939 u78 78) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5579 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z7145,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3120 u128 128)⟩,⟨⟨Z387,(R Z5055 u78 78),Z387,Z387⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5970,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u76 Z2283 76),(R Z7741 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3503⟩,⟨⟨Z609,Z5257,Z609,Z609⟩,⟨Z1752,Z6322,Z1752,Z1752⟩,(R u104 Z2491 104),Z3860⟩,⟨⟨(R u65 Z851 65),(R Z5384 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6787,Z1919,Z1919⟩,(R u117 Z2862 117),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5429 u93 93),Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z6845 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z289,(R Z4965 u78 78),Z289,Z289⟩,⟨Z1212,Z5667,Z1212,Z1212⟩,⟨Z2194,(R (R Z7330 u52 52) u116 116),Z2194,Z2194⟩,Z3321⟩,⟨⟨(R u76 Z470 76),(R Z5089 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1600 u93 93),(R Z6062 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2347 u125 125),(R (R Z7817 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R Z5317 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z6486 u52 52) u116 116),Z1788,Z1788⟩,Z2596,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,Z5488,Z976,Z976⟩,⟨(R u104 Z2062 104),Z6925,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z321 71),(R Z4992 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5741,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2237,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2237,Z2237⟩,Z3373⟩,⟨⟨Z535,(R Z5151 u84 84),Z535,Z535⟩,⟨(R u1 Z1663 1),Z6158,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2428,Z3732⟩,⟨⟨(R u71 Z751 71),(R (R Z5337 u90 90) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,Z6618,Z1817,Z1817⟩,(R Z2662 u116 116),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4919 u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5542 u93 93),Z1114,Z1114⟩,⟨(R u104 Z2082 104),(R (R Z7014 u52 52) u116 116),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z340 7),(R Z5024 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z5805,Z1391,Z1391⟩,⟨(R Z2264 u12 12),(R Z7633 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3428⟩,⟨⟨(R u76 Z587 76),(R Z5206 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1724,(R Z6254 u28 28),Z1724,Z1724⟩,Z2449,Z3818⟩,⟨⟨(R Z808 u78 78),(R Z5361 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1871,Z6727,Z1871,Z1871⟩,Z2842,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4943 u78 78) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),Z5596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R (R Z7156 u52 52) u116 116),Z2145,Z2145⟩,Z3211⟩,⟨⟨(R u65 Z415 65),(R Z5060 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5986,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u76 Z2288 76),(R Z7750 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3521⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5274,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1756,(R Z6362 u28 28),Z1756,Z1756⟩,Z2507,Z3864⟩,⟨⟨Z875,(R Z5389 u90 90),Z875,Z875⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6800,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u117 Z2866 117),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4364,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z5398 u90 90),Z909,Z909⟩,⟨Z1955,Z6812,Z1955,Z1955⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4949 u78 78) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z5610,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R (R Z7225 u52 52) u116 116),Z2164,Z2164⟩,Z3254⟩,⟨⟨(R u65 Z427 65),(R Z5072 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,Z6006,Z1558,Z1558⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7764 u28 28) u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z654,Z5280,Z654,Z654⟩,⟨Z1761,(R (R Z6394 u52 52) u116 116),Z1761,Z1761⟩,(R u121 Z2542 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4494,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5452,Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6860,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z297 u78 78),(R (R Z4970 u78 78) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1228,Z5679,Z1228,Z1228⟩,⟨Z2212,(R (R Z7442 u52 52) u116 116),Z2212,Z2212⟩,Z3333⟩,⟨⟨(R Z515 u12 12),(R (R Z5113 u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,Z6102,Z1614,Z1614⟩,⟨(R u126 Z2388 126),(R (R Z7849 u52 52) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3661⟩,⟨⟨(R u7 Z723 7),(R Z5325 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,(R (R Z6526 u52 52) u116 116),Z1793,Z1793⟩,Z2613,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),Z5508,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2071 104),(R (R Z6957 u52 52) u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z327 71),(R Z5001 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),Z5768,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u76 Z575 76),(R Z5172 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),Z6182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2434,Z3757⟩,⟨⟨Z778,(R Z5344 u90 90),Z778,Z778⟩,⟨Z1833,(R (R Z6646 u52 52) u116 116),Z1833,Z1833⟩,(R u117 Z2758 117),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4927 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5554 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z7059,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5036 u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u76 Z1439 76),Z5846,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2272 76),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3447⟩,⟨⟨(R u76 Z592 76),(R Z5228 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1740,(R (R Z6286 u52 52) u116 116),Z1740,Z1740⟩,Z2461,Z3829⟩,⟨⟨(R u1 Z825 1),(R Z5375 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1900 117),Z6744,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2854 117),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4403 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5406 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),(R Z6829 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u104 Z2914 104)⟩,⟨⟨Z247,(R Z4953 u78 78),Z247,Z247⟩,⟨(R u71 Z1175 71),Z5636,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R (R Z7270 u52 52) u116 116),Z2180,Z2180⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z436,(R (R Z5079 u84 84) u90 90),Z436,Z436⟩,⟨Z1584,Z6026,Z1584,Z1584⟩,⟨Z2330,Z7772,Z2330,Z2330⟩,Z3579⟩,⟨⟨Z663,Z5296,Z663,Z663⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,(R u121 (R u117 Z2550 117) 121),(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5470,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z6879 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4974 u78 78) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z5707,Z1235,Z1235⟩,⟨Z2222,(R Z7491 u28 28),Z2222,Z2222⟩,Z3351⟩,⟨⟨(R u76 Z520 76),(R Z5127 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1649,Z6118,Z1649,Z1649⟩,Z2402,Z3708⟩,⟨⟨(R u71 Z739 71),(R (R Z5329 u90 90) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1802,(R Z6558 u28 28),Z1802,Z1802⟩,(R Z2637 u52 52),(R Z4098 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4904 u78 78) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5516 u93 93),Z1077,Z1077⟩,⟨(R u104 Z2075 104),(R Z6972 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z331 71),(R Z5014 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨Z2247,Z7609,Z2247,Z2247⟩,Z3412⟩,⟨⟨(R u76 Z580 76),(R Z5193 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1703 65),Z6206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2439,Z3762⟩,⟨⟨(R Z784 u12 12),(R Z5350 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1848,(R (R Z6710 u52 52) u116 116),Z1848,Z1848⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4936 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5570 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R (R Z7126 u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3107⟩,⟨⟨(R u71 Z368 71),(R Z5045 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5954,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u76 Z2278 76),(R (R Z7728 u52 52) u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3472⟩,⟨⟨(R u76 Z596 76),Z5241,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1746,(R Z6310 u28 28),Z1746,Z1746⟩,(R u104 Z2482 104),Z3854⟩,⟨⟨(R u65 Z845 65),(R Z5381 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z6764,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2858,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z918,(R Z5417 u90 90),Z918,Z918⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z270,(R Z4960 u78 78),Z270,Z270⟩,⟨Z1205,Z5661,Z1205,Z1205⟩,⟨Z2187,(R Z7297 u28 28),Z2187,Z2187⟩,Z3317⟩,⟨⟨(R Z461 u12 12),(R (R Z5086 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1589,Z6046,Z1589,Z1589⟩,⟨(R Z2344 u125 125),Z7812,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3633⟩,⟨⟨(R u7 Z707 7),Z5306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R (R Z6442 u52 52) u116 116),Z1771,Z1771⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4050 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5479,Z969,Z969⟩,⟨(R u104 Z2057 104),Z6892,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z318 71),(R Z4982 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5718,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z7512 u28 28),Z2230,Z2230⟩,Z3357⟩,⟨⟨(R u76 Z526 76),(R Z5142 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6138,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2413,Z3719⟩,⟨⟨(R u71 Z746 71),(R (R Z5333 u90 90) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,(R (R Z6594 u52 52) u116 116),Z1814,Z1814⟩,Z2659,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4912 u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5523 u93 93),Z1103,Z1103⟩,⟨(R u104 Z2079 104),(R (R Z6990 u52 52) u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z336 7),(R Z5020 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,Z5800,Z1384,Z1384⟩,⟨Z2254,(R (R Z7621 u52 52) u116 116),Z2254,Z2254⟩,Z3424⟩,⟨⟨(R u76 Z584 76),(R Z5199 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1714,Z6230,Z1714,Z1714⟩,Z2444,Z3782⟩,⟨⟨(R u76 Z802 76),(R Z5355 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u104 Z1857 104),Z6720,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2825,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4940 u78 78) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1146 7),(R Z5586 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7148,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5056 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5974,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2284 76),(R Z7744 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3505⟩,⟨⟨Z620,Z5268,Z620,Z620⟩,⟨Z1753,Z6334,Z1753,Z1753⟩,(R u104 Z2495 104),Z3861⟩,⟨⟨(R u65 Z853 65),(R Z5385 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z6791 u52 52) u116 116),Z1924,Z1924⟩,(R u117 Z2863 117),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z5437,Z928,Z928⟩,⟨(R u7 Z1996 7),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z292,(R (R Z4966 u78 78) u93 93),Z292,Z292⟩,⟨Z1217,Z5670,Z1217,Z1217⟩,⟨Z2196,(R (R (R Z7360 u28 28) u52 52) u116 116),Z2196,Z2196⟩,Z3323⟩,⟨⟨(R u76 Z481 76),(R Z5096 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1603 u93 93),Z6070,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2377 126),(R (R Z7821 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),(R Z5318 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,Z6498,Z1789,Z1789⟩,(R (R Z2607 u116 116) u118 118),(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,Z5492,Z982,Z982⟩,⟨(R u104 Z2064 104),(R Z6936 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z322 71),(R Z4994 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5754,Z1341,Z1341⟩,⟨Z2238,(R (R Z7576 u52 52) u116 116),Z2238,Z2238⟩,Z3375⟩,⟨⟨Z538,(R Z5155 u84 84),Z538,Z538⟩,⟨(R u1 Z1666 1),(R (R Z6162 u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2430,Z3733⟩,⟨⟨Z754,(R (R Z5338 u90 90) u93 93),Z754,Z754⟩,⟨Z1818,(R (R Z6622 u52 52) u116 116),Z1818,Z1818⟩,(R Z2663 u116 116),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4920 u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5544 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R (R Z7020 u52 52) u116 116),Z2083,Z2083⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),(R Z5027 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,Z5810,Z1392,Z1392⟩,⟨(R Z2268 u12 12),(R (R Z7641 u52 52) u116 116),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3430⟩,⟨⟨(R u76 Z588 76),(R Z5207 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1726,Z6258,Z1726,Z1726⟩,Z2450,Z3823⟩,⟨⟨Z811,(R Z5362 u90 90),Z811,Z811⟩,⟨Z1893,Z6728,Z1893,Z1893⟩,(R Z2848 u53 53),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4944 u78 78) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5598,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R (R Z7168 u52 52) u116 116),Z2151,Z2151⟩,Z3231⟩,⟨⟨(R u65 Z418 65),(R Z5063 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5990 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2289,(R Z7751 u28 28),Z2289,Z2289⟩,Z3524⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5275,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1757,Z6366,Z1757,Z1757⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨Z877,(R Z5390 u90 90),Z877,Z877⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6804 u52 52) u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z2868,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4366,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5401 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z6814,Z1957,Z1957⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4950 u78 78) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z7254 u28 28),Z2171,Z2171⟩,Z3255⟩,⟨⟨(R u65 Z428 65),(R (R Z5073 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,Z6014,Z1560,Z1560⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z7766 u28 28) u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R u30 Z655 30),Z5287,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1762,Z6402,Z1762,Z1762⟩,(R u121 (R u117 Z2544 117) 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z5464,Z954,Z954⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6867 u52 52) u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z298 u78 78),(R (R Z4971 u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1229 u84 84),Z5691,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2213,Z2213⟩,Z3335⟩,⟨⟨(R Z517 u12 12),(R (R Z5114 u84 84) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1637,Z6106,Z1637,Z1637⟩,⟨(R u126 Z2391 126),(R (R Z7851 u52 52) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R Z5326 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R Z6534 u28 28),Z1794,Z1794⟩,Z2632,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1062 117),(R Z5511 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2072 104),Z6963,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z328 71),(R Z5010 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z5769,Z1369,Z1369⟩,⟨Z2243,(R Z7596 u28 28),Z2243,Z2243⟩,Z3385⟩,⟨⟨(R u76 Z577 76),(R Z5176 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1695 65),(R Z6194 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2435,Z3758⟩,⟨⟨(R Z779 u12 12),(R Z5345 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z6666 u52 52) u116 116),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u117 Z2761 117),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4930 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5556 u93 93),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z7072 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z5037 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5852,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2275 76),(R (R Z7703 u52 52) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3469⟩,⟨⟨(R u76 Z593 76),(R Z5234 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1741,Z6294,Z1741,Z1741⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3830⟩,⟨⟨(R u1 Z827 1),(R Z5376 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R (R Z6746 u52 52) u116 116),Z1902,Z1902⟩,(R u117 Z2855 117),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4416 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z5407 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1968,Z6831,Z1968,Z1968⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z267,(R Z4956 u78 78),Z267,Z267⟩,⟨Z1182,Z5641,Z1182,Z1182⟩,⟨Z2183,(R (R Z7276 u52 52) u116 116),Z2183,Z2183⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z440,(R (R Z5081 u84 84) u90 90),Z440,Z440⟩,⟨Z1585,Z6030,Z1585,Z1585⟩,⟨Z2336,(R (R Z7780 u52 52) u116 116),Z2336,Z2336⟩,Z3606⟩,⟨⟨(R u30 Z664 30),Z5297,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1767,Z6422,Z1767,Z1767⟩,(R u121 (R u117 Z2551 117) 121),Z3931⟩⟩,⟨⟨⟨Z35,Z4566,Z35,Z35⟩,⟨(R Z966 u84 84),Z5471,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z6881 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z4976 u78 78) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z5708,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R (R Z7499 u52 52) u116 116),Z2223,Z2223⟩,Z3352⟩,⟨⟨(R u76 Z522 76),(R Z5128 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1653 u94 94),Z6122,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2404,Z3710⟩,⟨⟨(R u71 Z740 71),(R (R Z5330 u90 90) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1805,Z1805⟩,Z2651,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5519 u93 93),Z1079,Z1079⟩,⟨(R u104 Z2076 104),(R (R Z6980 u52 52) u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z332 71),(R Z5015 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1377,Z5782,Z1377,Z1377⟩,⟨Z2248,(R (R Z7610 u52 52) u116 116),Z2248,Z2248⟩,Z3413⟩,⟨⟨(R u76 Z581 76),(R (R Z5194 u90 90) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1704 65),Z6218,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2440,Z3763⟩,⟨⟨(R u76 Z790 76),(R Z5351 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 Z1849 104),Z6715,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4192 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4937 u78 78) u90 90),Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5575 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z7133 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5046 u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5958,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2279,(R (R Z7730 u52 52) u116 116),Z2279,Z2279⟩,Z3498⟩,⟨⟨(R u76 Z597 76),Z5245,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1749,Z6314,Z1749,Z1749⟩,(R u104 Z2485 104),Z3858⟩,⟨⟨(R u65 Z847 65),(R Z5382 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),Z6775,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2859,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4450,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z5421 u93 93),Z919,Z919⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z272,(R Z4961 u78 78),Z272,Z272⟩,⟨Z1207,Z5663,Z1207,Z1207⟩,⟨Z2188,Z7298,Z2188,Z2188⟩,Z3318⟩,⟨⟨(R Z462 u12 12),(R (R Z5087 u84 84) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1597,Z6050,Z1597,Z1597⟩,⟨(R Z2345 u125 125),(R (R Z7813 u52 52) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3642⟩,⟨⟨(R u7 Z710 7),Z5312,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z6454 u28 28),Z1773,Z1773⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z5480,Z971,Z971⟩,⟨(R u104 Z2059 104),(R Z6922 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3018⟩,⟨⟨(R u71 Z319 71),(R Z4989 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5723,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2233,Z7514,Z2233,Z2233⟩,Z3359⟩,⟨⟨(R u76 Z529 76),(R Z5148 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6142,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2423,Z3725⟩,⟨⟨(R u71 Z748 71),(R (R Z5334 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,Z6602,Z1815,Z1815⟩,(R Z2660 u116 116),(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4914 u78 78) u84 84),Z88,Z88⟩,⟨Z1105,(R Z5525 u93 93),Z1105,Z1105⟩,⟨(R u104 Z2080 104),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z337 7),(R Z5022 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z5801,Z1388,Z1388⟩,⟨Z2256,(R (R Z7628 u52 52) u116 116),Z2256,Z2256⟩,Z3425⟩,⟨⟨(R u76 Z585 76),(R Z5201 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1715,Z6234,Z1715,Z1715⟩,Z2446,Z3789⟩,⟨⟨(R u76 Z803 76),(R Z5356 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1862 104),Z6723,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2830,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4941 u78 78) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1148 7),Z5588,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2138,(R (R Z7150 u52 52) u116 116),Z2138,Z2138⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5057 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5978,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2286 76),(R Z7745 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3506⟩,⟨⟨Z621,Z5270,Z621,Z621⟩,⟨Z1754,Z6338,Z1754,Z1754⟩,(R u104 Z2498 104),Z3862⟩,⟨⟨(R u65 Z856 65),(R Z5387 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,(R u117 Z2864 117),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4478,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,Z5441,Z938,Z938⟩,⟨(R u7 Z1997 7),Z6852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z294 u78 78),(R (R Z4967 u78 78) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1222,Z5671,Z1222,Z1222⟩,⟨Z2198,Z7370,Z2198,Z2198⟩,Z3324⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5101 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1604,Z6074,Z1604,Z1604⟩,⟨(R u126 Z2380 126),(R (R Z7828 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R Z5320 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,Z6502,Z1790,Z1790⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4065 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5493,Z1044,Z1044⟩,⟨(R u104 Z2067 104),Z6937,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z324 71),(R Z4995 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5755,Z1358,Z1358⟩,⟨Z2239,(R Z7578 u28 28),Z2239,Z2239⟩,Z3376⟩,⟨⟨Z545,(R Z5158 u84 84),Z545,Z545⟩,⟨(R u1 Z1672 1),Z6166,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2431,Z3735⟩,⟨⟨Z758,(R (R Z5339 u90 90) u93 93),Z758,Z758⟩,⟨Z1820,Z6626,Z1820,Z1820⟩,(R Z2664 u116 116),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4921 u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5549 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z361 71),(R Z5028 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z5818,Z1393,Z1393⟩,⟨Z2269,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2269,Z2269⟩,Z3441⟩,⟨⟨(R u76 Z589 76),Z5213,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1729,Z6262,Z1729,Z1729⟩,Z2451,Z3824⟩,⟨⟨(R u1 Z814 1),(R Z5364 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u53 53),(R (R Z6729 u52 52) u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2850,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4945 u78 78) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7170 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5064 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨Z2295,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2295,Z2295⟩,Z3545⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5276,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1758,Z6370,Z1758,Z1758⟩,(R u121 Z2535 121),Z3868⟩,⟨⟨Z879,(R Z5392 u90 90),Z879,Z879⟩,⟨(R u104 Z1951 104),Z6807,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2869,Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22749 ok22749)
