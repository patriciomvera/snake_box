import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s14376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981901273845153876) (lf 155653) (lf 155653)) (lf 4362575917) (lf 3391803) (lf 774704901438930972)) (node (node (lf 1204243) (lf 7231790286609372577804) (lf 1204243) (lf 1204243)) (lf 130305886871693) (lf 3187075) (lf 1008900880973873196)) (node (node (lf 121506572230805) (lf 882790196339834906) (lf 121506572230805) (lf 121506572230805)) (lf 14832738461) (lf 131948912001035) (lf 918833285802065972)) (node (lf 11544125602) (lf 13577312605488510795824) (lf 810731501582188568) (lf 1080987063388209206))) (node (node (node (lf 1089541) (lf 936836691275677728) (lf 1089541) (lf 1089541)) (lf 35738356162593) (lf 3391821) (lf 8043591149838238384156)) (node (node (lf 7822230220957885309074) (lf 8191120057635816423436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 62127843418185) (lf 702645106632753163) (lf 8265096202707324796972)) (node (node (lf 1564823) (lf 8191210143922015158310) (lf 1564823) (lf 1564823)) (lf 7181492323) (lf 1008918473160097803) (lf 1080962874132316212)) (node (lf 3288719403) (lf 25636487262) (lf 1080947480969265176) (lf 123152148201530))) (node (node (node (lf 188423) (lf 693629116385280008) (lf 188423) (lf 188423)) (lf 13758931077) (lf 3440987) (lf 8265006121918684200988)) (node (node (lf 18143619768329) (lf 693635711173345300) (lf 18143619768329) (lf 18143619768329)) (lf 12544308434414017740820) (lf 981870486713761803) (lf 918833285130797108)) (node (node (lf 123708011454617) (lf 999906875724578884) (lf 123708011454617) (lf 123708011454617)) (lf 1621357445551800392) (lf 123152148201483) (lf 105557948629046)) (node (lf 3691421747) (lf 3211543) (lf 8855301930079440338968) (lf 8265123235300205346880))) (node (node (node (lf 112711552966797) (lf 936823494653034504) (lf 112711552966797) (lf 112711552966797)) (lf 57729796874249) (lf 3391851) (lf 1080949679992913948)) (node (node (lf 50031738724379) (lf 738672809643114518) (lf 50031738724379) (lf 50031738724379)) (lf 1558297154224275530) (lf 98961818288139) (lf 7822284277342989189172)) (node (lf 10846928735012479320070) (lf 16175177901) (lf 6641602569237720039448) (lf 1080976068271767606)) (node (lf 34638307581975) (lf 3260711) (lf 8043735262827291246616) (lf 123152148201544)))) (node (node (node (node (lf 286731) (lf 1080980466318524500) (lf 286731) (lf 286731)) (lf 4094009373) (lf 3244351) (lf 774704903586414620)) (node (node (lf 10403094675) (lf 666609717644263436) (lf 10403094675) (lf 10403094675)) (lf 130306155323533) (lf 3416479) (lf 864785691287486508)) (node (node (lf 720662262378037388) (lf 7010528447911373914144) (lf 720662262378037388) (lf 720662262378037388)) (lf 6510338135) (lf 981890277923356683) (lf 918833287144243252)) (node (lf 26941055131685) (lf 958563) (lf 810731502924365848) (lf 954868679756480570))) (node (node (node (lf 4630814725) (lf 114357061926992) (lf 4630814725) (lf 4630814725)) (lf 106115624206496) (lf 3375445) (lf 8855247889082935050268)) (node (node (lf 1237015) (lf 909804095509413900) (lf 1237015) (lf 1237015)) (lf 62127843385361) (lf 864774695634010123) (lf 1008900880974135340)) (node (node (lf 1318945) (lf 7674701312056231444522) (lf 1318945) (lf 1318945)) (lf 1605796) (lf 981901273039798283) (lf 1008905279423381556)) (node (lf 4228243495) (lf 3318163) (lf 981868287690752024) (lf 1008911876090298432))) (node (node (node (lf 9739988966106397196292) (lf 720650714149552136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56630687883331) (lf 3375457) (lf 8855355975473992138780)) (node (node (lf 2214797333) (lf 747678906701889556) (lf 2214797333) (lf 2214797333)) (lf 120960574849172) (lf 94561892663307) (lf 1008905279020384308)) (node (node (lf 11208532131) (lf 8191291225207982391364) (lf 11208532131) (lf 11208532131)) (lf 13355938164705535475754) (lf 131948912361483) (lf 981890277923356726)) (node (lf 4094074917) (lf 3391773) (lf 1008889885857742872) (lf 1008911876493148224))) (node (node (node (lf 112161730035853) (lf 909801898499457032) (lf 112161730035853) (lf 112161730035853)) (lf 12101532530700077006856) (lf 3285391) (lf 810742495758942252)) (node (node (lf 1286173) (lf 999881586957139990) (lf 1286173) (lf 1286173)) (lf 122060556427466) (lf 3892756491) (lf 864790091347263540)) (node (lf 1368226) (lf 62129856929895) (lf 7527046284777389129752) (lf 116555078336566)) (node (lf 4362510361) (lf 3457325) (lf 1008889885857857560) (lf 8855392030659290234956)))) (node (node (node (node (lf 548899) (lf 123152148201558) (lf 548899) (lf 548899)) (lf 4362592311) (lf 3162439) (lf 8855211860285916020764)) (node (node (lf 46731190542357) (lf 675616917301673996) (lf 46731190542357) (lf 46731190542357)) (lf 6376005711) (lf 3539325) (lf 1008900880974020652)) (node (node (lf 990879889489035404) (lf 87967910117408) (lf 990879889489035404) (lf 990879889489035404)) (lf 53332689952801) (lf 1080969471201902603) (lf 8265096207105371308084)) (node (lf 90673421238057828838834188) (lf 1666395640378834994) (lf 83567715991576) (lf 5771952186))) (node (node (node (lf 13221568645) (lf 7674512142180183867400) (lf 13221568645) (lf 13221568645)) (lf 4765294659) (lf 3490133) (lf 954848888547098652)) (node (node (lf 10256777044238889312262) (lf 8191291194421656813580) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 16107839692) (lf 981868287690473483) (lf 981879283612598316)) (node (node (lf 53330676293657) (lf 936853181466984510) (lf 53330676293657) (lf 53330676293657)) (lf 61029942616135) (lf 123151745466379) (lf 1080962874132447284)) (node (lf 1450033) (lf 3260681) (lf 1080947480969297944) (lf 954868679890862144))) (node (node (node (lf 9740205143287027277830) (lf 855758702970912776) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 57729259987013) (lf 3514795) (lf 8855392004271011168284)) (node (node (lf 10805780631) (lf 81370840350740) (lf 10805780631) (lf 10805780631)) (lf 1540278906820018198) (lf 94563771711499) (lf 864790088797077556)) (node (node (lf 1351843) (lf 114356189265990) (lf 1351843) (lf 1351843)) (lf 7584194667) (lf 702645109585575960) (lf 112155286896694)) (node (lf 1482916) (lf 3522845) (lf 7822338305145354944536) (lf 1008922871206674504))) (node (node (node (lf 1140957193) (lf 5534689831825006821388) (lf 1140957193) (lf 1140957193)) (lf 119860459299010) (lf 3482023) (lf 8043591158634331406380)) (node (node (lf 18143888187405) (lf 720660607472500762) (lf 18143888187405) (lf 18143888187405)) (lf 15101305051) (lf 105557411708939) (lf 954862082686779444)) (node (lf 11879620745) (lf 7449927727) (lf 774702705636900888) (lf 123151745466422)) (node (lf 11584834534455804051482) (lf 3178801) (lf 981868288496320536) (lf 8265123241897275113548)))) (node (node (node (node (lf 1335443) (lf 1008926170144309338) (lf 1335443) (lf 1335443)) (lf 1581121) (lf 3342663) (lf 810733699665920028)) (node (node (lf 99516339626131) (lf 720652910891106316) (lf 99516339626131) (lf 99516339626131)) (lf 7449862223) (lf 3441023) (lf 8043699245025388494892)) (node (node (lf 1826977) (lf 90166933372964) (lf 1826977) (lf 1826977)) (lf 15101321425) (lf 6845693963) (lf 981883680853770292)) (node (lf 130303739076749) (lf 208914994790460) (lf 981868287690719256) (lf 1008922871206674490))) (node (node (node (lf 11074183301) (lf 7674521149379438624776) (lf 11074183301) (lf 11074183301)) (lf 11953832472922519257092) (lf 3424599) (lf 1080949679992520732)) (node (node (lf 1253401) (lf 675621312663830548) (lf 1253401) (lf 1253401)) (lf 6107603027) (lf 85765531074571) (lf 1080958476085968940)) (node (node (lf 15100813469) (lf 936853183077679166) (lf 15100813469) (lf 15100813469)) (lf 13208364209916567371846) (lf 119853613269003) (lf 5771837494)) (node (lf 12953460909) (lf 3244303) (lf 8043645190834743672856) (lf 1008911876090413120))) (node (node (node (lf 221195) (lf 7674728314962298044424) (lf 221195) (lf 221195)) (lf 57729259986953) (lf 3457383) (lf 8265123215508996046876)) (node (node (lf 10268876937) (lf 7010483406417541988374) (lf 10268876937) (lf 10268876937)) (lf 1843353) (lf 864790088797028363) (lf 1008905279020417076)) (node (node (lf 1482917) (lf 999913473465630800) (lf 1482917) (lf 1482917)) (lf 7584194605) (lf 8043483061248158040088) (lf 6845694006)) (node (lf 4228309043) (lf 3195173) (lf 918817893713018904) (lf 123151745466440))) (node (node (node (lf 5435957257) (lf 6124985642184786214924) (lf 5435957257) (lf 5435957257)) (lf 12249124496039062568972) (lf 3473779) (lf 94562832269356)) (node (node (lf 10478020867438799912972) (lf 7674638252865355120666) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 15101305037) (lf 5771837451) (lf 98962892193844)) (node (lf 11812520072) (lf 62129856716849) (lf 7084360455804573614104) (lf 1008926169741606966)) (node (lf 4094124085) (lf 3522869) (lf 1008889886529028120) (lf 1080976068272013388))))) (node (node (node (node (node (lf 286725) (lf 8855419056655101018196) (lf 286725) (lf 286725)) (lf 4362575901) (lf 3473723) (lf 774704901707366428)) (node (node (lf 1543675923) (lf 666609715362562060) (lf 1543675923) (lf 1543675923)) (lf 121510062301381) (lf 3219847) (lf 94564845535276)) (node (node (lf 121506572230797) (lf 8191291202118238208026) (lf 121506572230797) (lf 121506572230797)) (lf 1826911) (lf 918839882200645643) (lf 8043699249423435006004)) (node (lf 1409195) (lf 16175169744) (lf 8043591147639215128600) (lf 7114375222))) (node (node (node (lf 872488965) (lf 87968782811168) (lf 872488965) (lf 872488965)) (lf 4362575905) (lf 3440973) (lf 8264952078723155656732)) (node (node (lf 7822230218758660702340) (lf 765688909849247756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62128917192781) (lf 774702701744422923) (lf 954857685848326188)) (node (node (lf 1826967) (lf 855775195645329446) (lf 1826967) (lf 1826967)) (lf 15906414757) (lf 112157300195339) (lf 981883681659109428)) (node (lf 3288719399) (lf 25636487230) (lf 864774695634288664) (lf 123152416636986))) (node (node (node (lf 319495) (lf 7010483398720960593928) (lf 319495) (lf 319495)) (lf 14295801989) (lf 3490139) (lf 954848888547246108)) (node (node (lf 2214797335) (lf 720657308937617428) (lf 2214797335) (lf 2214797335)) (lf 1531287650685190164) (lf 85768752300043) (lf 954862082686631988)) (node (node (lf 1008911880453062808) (lf 107759119417412) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 197919140266056) (lf 123152416636939) (lf 918839882200645686)) (node (lf 3959857203) (lf 3227927) (lf 918817891968155672) (lf 981890278728876096))) (node (node (node (lf 94568470126724) (lf 999873890375745544) (lf 94568470126724) (lf 94568470126724)) (lf 12101532530700077023300) (lf 3457387) (lf 810742494550982700)) (node (node (lf 10537361555) (lf 8191102048734865047574) (lf 10537361555) (lf 10537361555)) (lf 1558297154224275482) (lf 981883680853491723) (lf 864790090273521716)) (node (lf 10847144907794593103878) (lf 1941709) (lf 774702702684110872) (lf 116554004594742)) (node (lf 4362526773) (lf 3309863) (lf 954846690732048408) (lf 123152416637000)))) (node (node (node (node (lf 548875) (lf 1008926169741606998) (lf 548875) (lf 548875)) (lf 1564735) (lf 3350935) (lf 8043555121041219354652)) (node (node (lf 84672462880915) (lf 666609718046916620) (lf 84672462880915) (lf 84672462880915)) (lf 121509793800333) (lf 3441021) (lf 7822284272944942678060)) (node (node (lf 990879889489084564) (lf 792721500045443104) (lf 990879889489084564) (lf 990879889489084564)) (lf 6376087639) (lf 1008911876090232843) (lf 8855355988668131672116)) (node (lf 24741897609229) (lf 958547) (lf 8855247886883911794712) (lf 105558888153146))) (node (node (node (lf 9463472261) (lf 5460866824533992112136) (lf 9463472261) (lf 9463472261)) (lf 12953567408) (lf 3391829) (lf 85765799723036)) (node (node (lf 47832447000599) (lf 936825693676290060) (lf 47832447000599) (lf 47832447000599)) (lf 132506252353741) (lf 918817891967762443) (lf 94564845797420)) (node (node (lf 35736342732825) (lf 8191210146121038413866) (lf 35736342732825) (lf 35736342732825)) (lf 15839297700) (lf 116555078336523) (lf 1008905279691817012)) (node (lf 7449468967) (lf 3482023) (lf 1008889885857628184) (lf 105559961960512))) (node (node (node (lf 79791760533807327459983364) (lf 855758700689211400) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 98530627489893313900199942) (lf 3408225) (lf 8043735265026314502172)) (node (node (lf 1677893641) (lf 8191237155624174780436) (lf 1677893641) (lf 1677893641)) (lf 52232641372183) (lf 864785690750451723) (lf 98962892046388)) (node (node (lf 11476983971) (lf 936856481612562500) (lf 11476983971) (lf 11476983971)) (lf 13355938164705535279146) (lf 131948912394251) (lf 1008911876090232886)) (node (lf 4094074901) (lf 3440925) (lf 83569729404952) (lf 1008911876761583680))) (node (node (node (lf 918828892453707908) (lf 8191291192222633558024) (lf 918828892453707908) (lf 918828892453707908)) (lf 1663051) (lf 3375473) (lf 7527082324569524437036)) (node (node (lf 18143888236565) (lf 82470351978518) (lf 18143888236565) (lf 18143888236565)) (lf 122060556427418) (lf 105557411676171) (lf 864790091615698996)) (node (lf 11879637157) (lf 7584211051) (lf 7822194189957278826520) (lf 116555346772022)) (node (lf 171528109342744) (lf 3506477) (lf 83569729519640) (lf 981896874993303628)))) (node (node (node (node (lf 1204357) (lf 1080987063388209238) (lf 1204357) (lf 1204357)) (lf 4228341815) (lf 3227975) (lf 810733698457960476)) (node (node (lf 46732801155093) (lf 6272586616372495335436) (lf 46732801155093) (lf 46732801155093)) (lf 7449747535) (lf 3359103) (lf 94564845682732)) (node (node (lf 1319067) (lf 8191291205416773091360) (lf 1319067) (lf 1319067)) (lf 193520556818512) (lf 112155286896651) (lf 954862083894837300)) (node (lf 97318390292621) (lf 958549) (lf 918817891968008216) (lf 123151745351738))) (node (node (node (lf 10000375941) (lf 5903633718300100444168) (lf 10000375941) (lf 10000375941)) (lf 13624713411) (lf 3539285) (lf 85767678771228)) (node (node (lf 10256777044238822162438) (lf 936825695286984716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 131956429430988) (lf 83569729011723) (lf 1008900881376870444)) (node (node (lf 10625612834976674545680) (lf 999903577189695550) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 61029942616103) (lf 6845808651) (lf 1080962874132480052)) (node (lf 62126769446957) (lf 3293449) (lf 864774696171208728) (lf 954868680964603968))) (node (node (node (lf 10268778629) (lf 855758703373565960) (lf 10268778629) (lf 10268778629)) (lf 40136939708425) (lf 3539297) (lf 1008892084881113116)) (node (node (lf 10268893321) (lf 8191291198819703324692) (lf 10268893321) (lf 10268893321)) (lf 1540282755446259734) (lf 94564845453323) (lf 98960878813236)) (node (node (lf 11611185315) (lf 122052770775110) (lf 11611185315) (lf 11611185315)) (lf 7315742797) (lf 7526974227183351070744) (lf 116553870278710)) (node (lf 1482900) (lf 3178785) (lf 918817892639277080) (lf 116555078336584))) (node (node (node (lf 2214731789) (lf 5682263784414951669772) (lf 2214731789) (lf 2214731789)) (lf 14631395522) (lf 3506545) (lf 8264952087519248678956)) (node (node (lf 10478020867438799962132) (lf 7674611231267590848538) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 14832853205) (lf 4832313355) (lf 98961818452020)) (node (lf 96768164659336) (lf 1974385) (lf 8855211858086892765208) (lf 6845808694)) (node (lf 11584834534455803985946) (lf 3244337) (lf 981868288764755992) (lf 8855419052257054507084)))) (node (node (node (node (lf 1597587) (lf 8855446081551400173658) (lf 1597587) (lf 1597587)) (lf 4362592317) (lf 3408201) (lf 7527082315773431414812)) (node (node (lf 86321931657349) (lf 738667309400621068) (lf 86321931657349) (lf 86321931657349)) (lf 1712209) (lf 3473791) (lf 918828889097732140)) (node (node (lf 1269911) (lf 8191291207615796346916) (lf 1269911) (lf 1269911)) (lf 15101321377) (lf 7114129419) (lf 1008905279020646452)) (node (lf 1062946280693907620) (lf 1941725) (lf 1008889885857595416) (lf 1080980466318344250))) (node (node (node (lf 13221666949) (lf 7231817306008113594376) (lf 13221666949) (lf 13221666949)) (lf 13758931139) (lf 3490135) (lf 864776894657544220)) (node (node (lf 18143619768341) (lf 7674521155976508391444) (lf 18143619768341) (lf 18143619768341)) (lf 6107619411) (lf 85765799510027) (lf 98959939256372)) (node (node (lf 12953329817) (lf 999903577860980798) (lf 12953329817) (lf 12953329817)) (lf 13208364209916567142438) (lf 119853881704459) (lf 123151745237046)) (node (lf 16174686381) (lf 3260687) (lf 8265006119719660945432) (lf 105559962075200))) (node (node (node (lf 352267) (lf 8191237149027105013768) (lf 352267) (lf 352267)) (lf 57729796874309) (lf 3309929) (lf 1008892085283848220)) (node (node (lf 10805780617) (lf 720658408449245206) (lf 10805780617) (lf 10805780617)) (lf 15034122392) (lf 98960878764043) (lf 98963160514612)) (node (node (lf 1351813) (lf 114356592115792) (lf 1351813) (lf 1351813)) (lf 7315497005) (lf 8264843990133075312664) (lf 131948912115766)) (node (lf 4228309031) (lf 3162407) (lf 918817893981454360) (lf 6845808712))) (node (node (node (lf 3288604689) (lf 6272559594774731063308) (lf 3288604689) (lf 3288604689)) (lf 12249124497688531337228) (lf 3506547) (lf 918828887084285996)) (node (node (lf 88521223397525) (lf 7453340374375221149722) (lf 88521223397525) (lf 88521223397525)) (lf 15101304989) (lf 119852807700491) (lf 98963160629300)) (node (lf 11812503688) (lf 62129454063665) (lf 810731500642664472) (lf 119853881704502)) (node (lf 4094124077) (lf 3227961) (lf 8855446045267516456984) (lf 981901273039814740))))) (node (node (node (node (node (lf 548869) (lf 1008922871877861460) (lf 548869) (lf 548869)) (lf 4094074925) (lf 3506491) (lf 774704902646890524)) (node (node (lf 1812127763) (lf 7674512144379207122956) (lf 1812127763) (lf 1812127763)) (lf 130306155323589) (lf 3375485) (lf 864785690750566444)) (node (node (lf 88521223348365) (lf 936833391868379162) (lf 88521223348365) (lf 88521223348365)) (lf 53332690034775) (lf 954868679756480523) (lf 8265060178308352278580)) (node (lf 1400994) (lf 16175169712) (lf 8264952076524132401176) (lf 131948912361526))) (node (node (node (lf 2483101701) (lf 909831586185822270) (lf 2483101701) (lf 2483101701)) (lf 4362477601) (lf 3457357) (lf 810733701679185948)) (node (node (lf 7822230220957683957892) (lf 7453340366678639755276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62128917192777) (lf 83566507786251) (lf 8855392013067104190508)) (node (node (lf 1827007) (lf 999890383050162214) (lf 1827007) (lf 1827007)) (lf 1933508) (lf 1080976068271767563) (lf 981883681927544884)) (node (lf 4228259887) (lf 25636356158) (lf 954846689523875864) (lf 954868679756546112))) (node (node (node (lf 581639) (lf 720650711867850760) (lf 581639) (lf 581639)) (lf 954875284410613892) (lf 3539291) (lf 1008892084880998428)) (node (node (lf 1677910025) (lf 7674566191972782178324) (lf 1677910025) (lf 1677910025)) (lf 14832804037) (lf 810742494416699403) (lf 98961818304564)) (node (node (lf 2617548835) (lf 7674755369545411149892) (lf 2617548835) (lf 2617548835)) (lf 197919610052680) (lf 1080987063388209163) (lf 954868679756480566)) (node (lf 3959873587) (lf 3277079) (lf 954846689523990552) (lf 981890278997311552))) (node (node (node (lf 112160656171140) (lf 74773770584072) (lf 112160656171140) (lf 112160656171140)) (lf 12101424440460528091144) (lf 3506539) (lf 810742494819418156)) (node (node (lf 14698127515) (lf 765694407407386646) (lf 14698127515) (lf 14698127515)) (lf 1558297154224209946) (lf 98963160465419) (lf 8043645206227906461748)) (node (lf 10847144912192639614982) (lf 1941677) (lf 7084324427007554584600) (lf 981901273039798326)) (node (lf 3691421721) (lf 3326247) (lf 8855392002071987912728) (lf 1080987063388209224)))) (node (node (node (node (lf 286739) (lf 119853613269078) (lf 286739) (lf 286739)) (lf 35738356244535) (lf 3547567) (lf 8264916049926136627228)) (node (node (lf 1220629) (lf 675616914617319436) (lf 1220629) (lf 1220629)) (lf 130305886822541) (lf 3473789) (lf 954857684640268332)) (node (node (lf 990879889489084556) (lf 936836688792567840) (lf 990879889489084556) (lf 990879889489084556)) (lf 15034212570) (lf 105559961894923) (lf 954862082821095476)) (node (lf 26941055082509) (lf 811091) (lf 83566776467480) (lf 1008911876090232890))) (node (node (node (lf 10000343173) (lf 5534689829625983565832) (lf 10000343173) (lf 10000343173)) (lf 12953567392) (lf 3424597) (lf 864776894657511452)) (node (node (lf 10256632912558071889926) (lf 76972793839628) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 131956429430988) (lf 954846689523597323) (lf 94565114232876)) (node (node (lf 53328528777241) (lf 7453340386469849055280) (lf 53328528777241) (lf 53328528777241)) (lf 61029942616163) (lf 116555346771979) (lf 8855446060660679245876)) (node (lf 7449600047) (lf 3178761) (lf 83569729290264) (lf 105560230395968))) (node (node (node (lf 9740205138888510980100) (lf 7674701293364533772296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 98531217785703672605851654) (lf 3440993) (lf 8265096193911231774748)) (node (node (lf 2214797321) (lf 936830091722801172) (lf 2214797321) (lf 2214797321)) (lf 1540282755446358086) (lf 94562832187403) (lf 98963160481844)) (node (node (lf 1351717) (lf 999906876395864132) (lf 1351717) (lf 1351717)) (lf 13355929156955920744490) (lf 6346382606463792283672) (lf 105559961894966)) (node (lf 3557072917) (lf 3473693) (lf 83569997840408) (lf 8855446067257749012544))) (node (node (node (lf 647185) (lf 936823496263729160) (lf 647185) (lf 647185)) (lf 58829979623499) (lf 3408241) (lf 7822230229749414133804)) (node (node (lf 18143888236557) (lf 936831192845123606) (lf 18143888236557) (lf 18143888236557)) (lf 120960977551514) (lf 123151745204235) (lf 8855301945472603127860)) (node (lf 11208532105) (lf 7584211047) (lf 774702704563159064) (lf 1080980466318344246)) (node (lf 34638576050203) (lf 3522861) (lf 1080947480969527320) (lf 112157031841868)))) (node (node (node (node (lf 1335429) (lf 7114375254) (lf 1335429) (lf 1335429)) (lf 11732417495893935570990) (lf 3260743) (lf 810733698726395932)) (node (node (lf 46732801187861) (lf 693631313126834188) (lf 46732801187861) (lf 46732801187861)) (lf 6375989319) (lf 3383707) (lf 94565114118188)) (node (node (lf 1319063) (lf 936836690403262496) (lf 1319063) (lf 1319063)) (lf 193520556818464) (lf 119852807815179) (lf 954862084163272756)) (node (lf 97318390243469) (lf 958517) (lf 954846689523843096) (lf 981896874993221690))) (node (node (node (lf 11074117765) (lf 7010438362724686807048) (lf 11074117765) (lf 11074117765)) (lf 1613893) (lf 3359063) (lf 1008892084880850972)) (node (node (lf 10268893331) (lf 5903633724897170210836) (lf 10268893331) (lf 10268893331)) (lf 16107962577) (lf 774704900767711243) (lf 8855446056262632734764)) (node (node (lf 10625756967207516176400) (lf 104460584534078) (lf 10625756967207516176400) (lf 10625756967207516176400)) (lf 57731273252903) (lf 7114244107) (lf 4832313398)) (node (lf 11215908654132681342992) (lf 3326217) (lf 7822284261949826400280) (lf 954868681233039424))) (node (node (node (lf 10201669764) (lf 882780298453483528) (lf 10201669764) (lf 10201669764)) (lf 57729796874311) (lf 3408231) (lf 85768752775196)) (node (node (lf 88520954912905) (lf 936830093333495828) (lf 88520954912905) (lf 88520954912905)) (lf 1843413) (lf 1080958476085461003) (lf 954862082686664756)) (node (node (lf 12148056227) (lf 7382827078) (lf 12148056227) (lf 12148056227)) (lf 7315742765) (lf 7822122132363240767512) (lf 5771952182)) (node (lf 12148048020) (lf 3244321) (lf 8043699234030272217112) (lf 1080980466318344264))) (node (node (node (lf 2214731785) (lf 5903624713299868942348) (lf 2214731785) (lf 2214731785)) (lf 1679437) (lf 3359091) (lf 8855247897879028072492)) (node (node (lf 10478020867438799962124) (lf 8191120065332397817882) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 14832853197) (lf 112155286781963) (lf 981883680853655604)) (node (lf 11812520100) (lf 62129856913489) (lf 810731499434704920) (lf 7114244150)) (node (lf 11584825526706189451290) (lf 3260721) (lf 8855419023669752184856) (lf 1008918473562914892)))) (node (node (node (node (lf 1597603) (lf 1080983764853375066) (lf 1597603) (lf 1597603)) (lf 4362592305) (lf 3457353) (lf 7822230220953321111580)) (node (node (lf 117110136348821) (lf 747674508655378444) (lf 117110136348821) (lf 117110136348821)) (lf 53331750412361) (lf 3506559) (lf 8855355984270085161004)) (node (node (lf 1564827) (lf 936838889829171236) (lf 1564827) (lf 1564827)) (lf 15101206689) (lf 112155958018059) (lf 98962892308532)) (node (lf 1062944631225090188) (lf 1933532) (lf 83569729257496) (lf 123151745466426))) (node (node (node (lf 13221798021) (lf 693629114103578632) (lf 13221798021) (lf 13221798021)) (lf 14295867589) (lf 3359067) (lf 1008892084880883740)) (node (node (lf 13745439023113) (lf 675621314945531924) (lf 13745439023113) (lf 13745439023113)) (lf 1531287650685304900) (lf 864776894657298443) (lf 864790088797044788)) (node (node (lf 106113677893785) (lf 104460987465790) (lf 106113677893785) (lf 106113677893785)) (lf 62129454243913) (lf 1080983764853276679) (lf 6845579318)) (node (lf 16174817457) (lf 3293455) (lf 864774698184474648) (lf 105560230510656))) (node (node (node (lf 614411) (lf 882780300735184904) (lf 614411) (lf 614411)) (lf 44535120437257) (lf 3342697) (lf 1008892085552283676)) (node (node (lf 720660063086346376) (lf 7674566193072293806102) (lf 720660063086346376) (lf 720660063086346376)) (lf 1794139) (lf 918833285130780683) (lf 864790089333997620)) (node (lf 12148121765) (lf 1974509) (lf 702645111598841880) (lf 981896874993221686)) (node (lf 4228309015) (lf 3211559) (lf 8855355973274968883224) (lf 131948912230472))) (node (node (node (lf 5436088337) (lf 6493920523659648335884) (lf 5436088337) (lf 5436088337)) (lf 114912724082885) (lf 3252619) (lf 94563771793452)) (node (node (lf 88521223397517) (lf 7674701303260138422298) (lf 88521223397517) (lf 88521223397517)) (lf 14832804045) (lf 6845579275) (lf 1080962874132201524)) (node (lf 58827831877675) (lf 13577312605488510992464) (lf 7527082313574408159256) (lf 1080983764853276726)) (node (lf 4094124061) (lf 3309881) (lf 1080947480969658392) (lf 116555078352980))))) (node (node (node (node (node (lf 155659) (lf 1080980466318491732) (lf 155659) (lf 155659)) (lf 4094074909) (lf 3522875) (lf 7822194192156302082076)) (node (node (lf 10134659219) (lf 8191020978444014092300) (lf 10134659219) (lf 10134659219)) (lf 114912724033677) (lf 3391869) (lf 1008900880973905964)) (node (node (lf 121506840682637) (lf 738678307201253408) (lf 121506840682637) (lf 121506840682637)) (lf 6510338139) (lf 105558888153099) (lf 918833286875807796)) (node (lf 1417261) (lf 132506990543024) (lf 810731502655930392) (lf 105557948629050))) (node (node (node (lf 4630683653) (lf 999913474338046032) (lf 4630683653) (lf 4630683653)) (lf 106115691323553) (lf 3490125) (lf 810733701947621404)) (node (node (lf 7822230220957885309060) (lf 8191210129628363997196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 53331750363153) (lf 83566776221707) (lf 981879282807259180)) (node (node (lf 999903581619568790) (lf 91266445000742) (lf 999903581619568790) (lf 999903581619568790)) (lf 1933476) (lf 116554004594699) (lf 8855419039062914973748)) (node (lf 7449468971) (lf 3187075) (lf 83568655548440) (lf 105558888218688))) (node (node (node (lf 1122313) (lf 7674566185375712411656) (lf 1122313) (lf 1122313)) (lf 56630687899719) (lf 3318163) (lf 8265060165114212745244)) (node (node (lf 18143619751945) (lf 738671710131486740) (lf 18143619751945) (lf 18143619751945)) (lf 14295802005) (lf 94561624227851) (lf 981883680853508148)) (node (node (lf 2886000675) (lf 909834883848290372) (lf 2886000675) (lf 2886000675)) (lf 13355938164705535475786) (lf 7114375179) (lf 105558888153142)) (node (lf 1482805) (lf 3293463) (lf 83568655663128) (lf 8855419045659984740416))) (node (node (node (lf 112161729912964) (lf 7674755336560062316552) (lf 112161729912964) (lf 112161729912964)) (lf 12101532526851584983048) (lf 3539307) (lf 7084360466799689891884)) (node (node (lf 119857237680274) (lf 8191210135125922136086) (lf 119857237680274) (lf 119857237680274)) (lf 1558295504352788506) (lf 1080962874132037643) (lf 8265006135112823734324)) (node (lf 88859811120685952352403462) (lf 15906480301) (lf 774702703623634968) (lf 1008922871206674486)) (node (lf 4362526745) (lf 3375405) (lf 981868287690981400) (lf 131948912394312)))) (node (node (node (node (lf 548883) (lf 1080983764853276758) (lf 548883) (lf 548883)) (lf 4362592315) (lf 3195205) (lf 774704904660156444)) (node (node (lf 29139004497941) (lf 7453160222693544607756) (lf 29139004497941) (lf 29139004497941)) (lf 5436465223) (lf 3506557) (lf 94563771940908)) (node (node (lf 990878240020267148) (lf 999887084515278880) (lf 990878240020267148) (lf 990878240020267148)) (lf 1843297) (lf 105560230330379) (lf 8043735278220454035508)) (node (lf 90673421238059478307651596) (lf 679987) (lf 864774695634255896) (lf 105559961894970))) (node (node (node (lf 11074084997) (lf 5903624711100845686792) (lf 11074084997) (lf 11074084997)) (lf 12953452704) (lf 3473749) (lf 85766739247132)) (node (node (lf 10256777027746147745798) (lf 8191264172823892541452) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 15034097868) (lf 83568655269899) (lf 1080958476085805100)) (node (node (lf 53330676293661) (lf 96764003139632) (lf 53330676293661) (lf 53330676293661)) (lf 57731273482279) (lf 119852807929867) (lf 98963160875060)) (node (lf 91277957943850287122169894) (lf 3227913) (lf 83569997725720) (lf 1080969471201968192))) (node (node (node (lf 9740205143286557491204) (lf 8191210127429340741640) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 44535120453701) (lf 3490145) (lf 954848889755303964)) (node (node (lf 10268893333) (lf 999880487445512212) (lf 10268893333) (lf 10268893333)) (lf 1540282755446358038) (lf 918828887084204043) (lf 1080962874132054068)) (node (node (lf 1315075282931302404) (lf 999913472794427462) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1941613) (lf 6641530511643681980440) (lf 1080969471201902646)) (node (lf 93091568025196665124454420) (lf 3490077) (lf 1080947480969412632) (lf 1080969471202213952))) (node (node (node (lf 9961593105863934033926) (lf 999873891047030792) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 13691871426) (lf 3457393) (lf 810742496698466348)) (node (node (lf 15944730714125) (lf 6272613645666841002010) (lf 15944730714125) (lf 15944730714125)) (lf 122060489179290) (lf 7113981963) (lf 918833285130944564)) (node (lf 11879637129) (lf 7449960551) (lf 8043555118842196099096) (lf 119852807929910)) (node (lf 11584834534455804051498) (lf 3506479) (lf 8265123213309972791320) (lf 1080976068271849548)))) (node (node (node (node (lf 1597573) (lf 131948912361558) (lf 1597573) (lf 1597573)) (lf 1573055) (lf 3293511) (lf 7084360458003596869660)) (node (node (lf 86321931657363) (lf 7453178237092054122508) (lf 86321931657363) (lf 86321931657363)) (lf 7449731143) (lf 3408255) (lf 1080958476085690412)) (node (node (lf 1564833) (lf 936838887815823396) (lf 1564833) (lf 1564833)) (lf 193520556703776) (lf 123151745351691) (lf 8855392017465150701620)) (node (lf 130304007577741) (lf 892989) (lf 83568655515672) (lf 1008918473160097850))) (node (node (node (lf 13221601413) (lf 675614715594063880) (lf 13221601413) (lf 13221601413)) (lf 46734412161093) (lf 3408215) (lf 85768752513052)) (node (node (lf 10201784466) (lf 7231799298206673846292) (lf 10201784466) (lf 10201784466)) (lf 5839167571) (lf 810733698323546123) (lf 94565114363948)) (node (node (lf 12953329821) (lf 104460987187262) (lf 12953329821) (lf 12953329821)) (lf 61029808136231) (lf 1008926169741606923) (lf 116553870164022)) (node (lf 11216124835161333678096) (lf 3162383) (lf 864774697110732824) (lf 981890277923536960))) (node (node (node (lf 106507) (lf 7453367386077380771848) (lf 106507) (lf 106507)) (lf 44535120453641) (lf 3424615) (lf 1080949679992782876)) (node (node (lf 10805780629) (lf 81371243282452) (lf 10805780629) (lf 10805780629)) (lf 1745049) (lf 98959939239947) (lf 98961818337332)) (node (node (lf 1417381) (lf 936859780147445834) (lf 1417381) (lf 1417381)) (lf 7584194637) (lf 702645110525100056) (lf 123151745351734)) (node (lf 12148048020) (lf 3277089) (lf 8265060162915189489688) (lf 119852807929928))) (node (node (node (lf 3288473609) (lf 6051198665889813790732) (lf 3288473609) (lf 3288473609)) (lf 12249124497688531386380) (lf 3391859) (lf 864785690750533676)) (node (node (lf 10478020865789331144716) (lf 765696606430642202) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 14832853149) (lf 116553870163979) (lf 1008905279020531764)) (node (lf 11141415048) (lf 62129856913457) (lf 810731499703140376) (lf 131948912230454)) (node (lf 4362575931) (lf 3309873) (lf 1008889886260592664) (lf 8855446073854818779212)))) (node (node (node (node (lf 106663500726404) (lf 1080987063388258400) (lf 106663500726404) (lf 106663500726404)) (lf 4362592289) (lf 3375437) (lf 810733700605444124)) (node (node (lf 6641530511650192507012) (lf 7010528436916257636364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 53331750395977) (lf 3539327) (lf 954857684774584364)) (node (node (lf 1826971) (lf 855775193363628070) (lf 1826971) (lf 1826971)) (lf 1013431976714698912) (lf 981896874993221643) (lf 98963160743988)) (node (lf 1062946280693858444) (lf 7449862207) (lf 83569997692952) (lf 6845808698))) (node (node (node (lf 73735) (lf 7674539163777948139528) (lf 73735) (lf 73735)) (lf 117111747289221) (lf 3391835) (lf 8043645193033766928412)) (node (node (lf 1677910037) (lf 675621315348185108) (lf 1677910037) (lf 1677910037)) (lf 1531287650685304852) (lf 918820090991050763) (lf 98960878780468)) (node (node (lf 123708011454621) (lf 936856480001867844) (lf 123708011454621) (lf 123708011454621)) (lf 197919610052710) (lf 1080983764853276683) (lf 131948912001078)) (node (lf 131954281685164) (lf 3162391) (lf 864774698452910104) (lf 1080969471202082880))) (node (node (node (lf 42334217805837) (lf 909801896486158344) (lf 42334217805837) (lf 42334217805837)) (lf 57729259970569) (lf 3359083) (lf 8855446047466539712540)) (node (node (lf 1269787) (lf 720658411133599766) (lf 1269787) (lf 1269787)) (lf 52232909840411) (lf 954862082686615563) (lf 7527136372163099492404)) (node (lf 12148056197) (lf 16175177933) (lf 8855139800492854706200) (lf 1008918473160097846)) (node (lf 3691307031) (lf 3227943) (lf 954846689658306584) (lf 1008926169741606984))) (node (node (node (lf 5436219409) (lf 7010429357724455305228) (lf 5436219409) (lf 5436219409)) (lf 114912724082829) (lf 3449251) (lf 981879282806997036)) (node (node (lf 86322065875085) (lf 7674728324857902694426) (lf 86322065875085) (lf 86322065875085)) (lf 14832803997) (lf 7114014731) (lf 7822338320538517733428)) (node (lf 11544125602) (lf 13577312605488510992432) (lf 7822230218754297856024) (lf 123152148201526)) (node (lf 4362575925) (lf 3359035) (lf 6641602571436743295004) (lf 1080980466318360660))))))
set_option maxRecDepth 524288 in
private def p14376 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27241cb80f508c90e5e269839701eb0f3c02b83ed0986016407a80f7089e10ec21884530a8204b425982d70a3214aa229c3ed09860b5416c852b012212ca1cbc4fd0a560e4c1cb84d3090d0e5e27e852b093a0e5c1f684c300b2015c229854105b212cc2998091056e03dc4be82be88a70e5c1f684c300b2015c22989b301ea151c286445387960f44216843908a614662998309056e25c428c831289fb0fb4261805900ae13f41cb82d505ae150429984b3061204b44c480f50792112a27ec4d3090e017402d8389139d134e1f689ca82bb05740e843ed87da14e402c805d09a6143427e8541060e2754221843f093a112c18a8547825214cc4d289a28a330b34127851889fb0fb429c84d30a1a016402e813f05aa14cc295830b135e110c24e89a50749134e02c805d09a6150416a85330a560c2c4d78443093a0e9410784fc89a7016402e830713aa110421f842d0872112c18a8313026212cc16b852b0a3214cc15c8971049e0b321f6c2f7073a27c42a4805700b60d3c1b289e109a6119c22e854707da126c1b589f31382063a4f9c1b103661434115820b074527c617b89be93c707dc4f149ef86ca0e724f6c39313ce0b0a4f5c35d070d27a6119824493cf10c424349e5856e0f7c15e49df86a2277a4f1c20f03e5278602e805b069e27821a5c355090a116c1a549e186ba15242a389df86d60d2a4eec2f10739276e09f822c93b3116c20f49d787be0c24225831293ab0c1c17249d380b201744d782b90882274621682be939f0d342a349cd837a08ba4e5c4c3139307f427e49c785ea04ca4e2c2a306ae09da4e1c45b090927060fd84fc937f0d741ce49bd8366063a4ddc09501ed07d624281c307fe07d24dcc1c303e926d602e8057136926de0dc822a936b0a8c13b49b380b2015c101812f01e926c622589a7062926be15c82e6931f010c20b8413131e0ee4004816288eb116423a4065806e0192208c24d082201324cdc2fb02211ce6208804a892b0774056449185fe0e720f6c1e103da0f140b0448f860204ca246c107073912261af839c8907004c02a447f83de0ffc242447d88760e420ccc199073911ee24583a088e3121c234c44f062500be017805488c7010c39c445f805a01521d3c045074d115e0d4899a809b00fc026404f807e013a025c03f009505860218160849b0114126424b808a092a0b2c04302c9059e021816682c7010c0b140b3808202ca057c041015d02c602080b0839f0e540e742c187260b02161c39305850afe1c982be857b0e4c15e445188fe115a21cc47f08711086244847a881b122421043c989120f221fdc47d07f5101e206840687f310341fc43ed881a0fb21e8c40d07a1113e228844e88871144221443b88a210ea218c4510861109e2288426879f11441e7445d88e2118a22cc47108b110962388424883b11c420e43ef892a0fba22dc49508bd102e205845c888f111c22d43fd888e0ff21ebc46907ad0f6624183d8873312441cc4487891e0e6223dc487073111e62468398872311ec1c8447588f20e421f7c475072106be1f781ae809301d401f804893530214056c041015900c6018896a933f00ac02a413386c60e72024c13300910fa623883e8828f076c0a341ed808607844d741478352010c0a381ec9333020c05d80ac8c7700c402a462b86e60ad2204c62b042218ea0a3c1470811104620883ac881f26a409a406f80de266405742398906103c11c499b80b2266a1d9c1e10765266e04281e11339264e01f80c1015d263611983248e7326340b1447783c206a406283b287c7122423b8390842b084439c41ed83da0852028c03f00a10ece01f83b3088e0f8c0b0800d0006264a1d9c03f07660f1c4cd43b780de0edc09a441988161062099c99f026526be04280ac935b0aec18282e28db707fc0fb86da9357125c200c489080126a61e183d4934f04a411649a5841608b221fc489087d0ef61de806e885710ec228849c87bf1224215414788fa0f7c0a349a386120e920f8c1c5042607c2143c28700cd12162428398934311f41ef499f87aa0ebe23e83ae933b0104037899901650ffe24a83fe82ff0e441cc817f08e9124e1d2848b873205fc249448189160e621edc13f045d066e0ab819a875300ac03143a787b60f8c1d383a9075a105c24043b9877201ba240c4810099104e23e841281ab00b406a499b8092000405643bb877601ba1e1c47d078526661e1847d07710eee1dd896d01590fde1d483f68903001412643bf89020efa4cbc117045d265611281b48823120420843d3826601bc1dbc3b707a50f161e2846907c1264e056804913230efc24083ac931f0ea41f14461892e1224230498d87c601bc1d483bc828f051c0b043b789020eda237c49b06fe0eae1d5846e931705640e84989825a0c524c3c34f0739261612382cc93070c541c982b7089a10b415f4981862625fe2158489089525f61e5842d88fe10b24bdc44308a2101221ec495087925e61668977885210d624a843492eb02ac167497389261254235497187260adc15e496f8026006c12240d581aa01524b6c469078925ae06d805482bf0d9c1ce415582be055400f496986020e720bfc4950909052e0a5817e92cf0e641f48471091925961b3896385f20e724b0c495092508360e2820d03ee07ba4afc14b02d1257618282bb05c1) (q (ReplayFast.packedGroup 6 0xfde04a82c2877b0d944e1415386ca054a1ddc0410775003e0ed8a10800b06941de83f7099d0006060800504ae25b44c9800f0002151a037c05900dd28e6097831484830d741208a3894e325ac0884a6f827e2732121c35d048628e23fcc7f9021129b6018817694d704fc4cd4a69841e1632533c1bd0e69054e0a983268a83044408680890a81299601d80a2833b045c0844185830a0672531c35b053e2986184847094bf07dc3324953807a0c92343c43d13a908ce119801e821708140fc868681c7038c085811501151cd61578386813302640aa41d3841e1cd204cc09903a50a1e4a98a0912b1075601b8286813b02740ea41f3841e07dc1d289ab03e5297615d830b130914b610781f70a5a07ca0fac39503e90856107821494b7160c18585809497292c2f7830b0bd11e263c482130e89296617b82e894af070c0e0873a9463083c4b34981860e26024bac59503c615fa170c2bb04da0c2c4ba8a3105c11a26102868894ab046c0854a5385f60e724bac30b057625d24cac36913290e8621583a085c70aec171442b88560b3a528c2510599291e21c82ce85c702ac52382e293ef27dc2354a4f8ede07942f343ed87da0e92526c2a30a71292e18383090bcd29260f18598948f28c416749ff856e27fa513c355144d286e2258a1a93af275c4b84981846e0a7c4c082b894370c2450d4a45861226e2239c44f08e5290e11b89b091330dac44c47c583c61f12520c20b139128fe11b8970947b04f44e64a3b86ba0caa212c425085d0916033810e803b005400e82449473056c1954a37840a269251ac2b7136128ce15182a50ddd262633482010db91fe608d80dc8b7716ec2cd81e90e9516ee0f181e50b751a76119826e8d371a6c1a9835506a21a7235cc30913111a6e34d87f906b61ae24fcc12d13f11436242836d0612143234dc35706b21a6a518c439088128be10889a2945b0a7c1894a2b82a20c9a50dca1b062528a61b783a0944f08042434a258596221a511c30907410fbe0e083ee857b113c21d8431056e0c2415e4a21829a0c9a4d8c393136128761c98a1d090d287e0498550943b10c426e4a1b85360e0a50cc0df05d509e602f8278942f07fc102868a81f30e6402f83d101f1285618489f8942702544e9419f8372067a500c97b135d27d60c2801d04e527ce10886cc9387055c19549b986da0e824dac36b06de1cc215ec2bd059a093c1894999861620424cac2470671259e1b683a290b30bd41ce452d93560e8a0fac1f903e913961c98207012a27d2002c0790009133e0d28a00899b01ec4ca41ed835207b223cc29b1425119612c8858868f0dac1a343e9856e27ca1bcc21107490d2e0208998832307e402c805b1371063e22d818f06ba0e54267834b06ca0d3c26a847900ba015c02d83e9084a064413c814d046a0ca21a5c20506ca0d7426a418f88b6063c1bc834a88470a8c189434b831e133c1a789b50696150a1bcc425069e13fc1ca81f908f10d2e0c784cf069e0b54296851b00ba015c150823704ee108c21689710a69063e267834f031e0d941a7805d00ae016c4ef8465084e09dc15084cc831f0e5402e805b040a0d2c02e805700b6259c0c7837908f2109413b44cf872a0d3c02e805b06ca0d741b185230a4a133c10289c313bd137604984b288b7116c1b184dc88b7017402b834f09b60d7427382a104ee107c22d84e506ba139c02e805b13bd104606083b282c710440b14a1384ae24fa508c145035205820a4c14902d10bf617e82c885730ae415e45398a720c5a057c2cb015d24fe49f825d04be254249fc93f04c2250a42cc25510b10b061ef82c0841b05f410648f186da226610883a2912b0d841ce485984a221621d9c1a9076503be44a88f101de226244ac0f101d62252208c01100061042507c12901b928361ae832494170adc4c24a0984ae095443748b581260b0a419c0c3105920be41980bf105d0f1606680cb018a22d2059c167078a02ca05dc839017620c2503c3a5140b11a424e40c78182031c45d447d85ee0e7220ac47d13090e9e15b898506260d0e21a84488097105c2238342800b0ec420a8257049600140254163874e058a0d5c1450356058a1e9c21f07a5280610e81b688c304e41c6c2fb063d0d1e1a8830714020e341a384610741280618385191401280e1048a0280670434085803300cd27a61938325007a27a2501c35b00be11e4212827a94030c1c170406b806e01aa4ffc429086a0b3a4fec091096504ce17e813282ff0c840bf492185420df2473c8e703be24824fdc2a308e127e629c831493ef25841d14391872210c415e49f587320f4407b49f3815602444f8c2cf12ee0afa1fcc3f90865279e23c83ab06f9278622e840293a306f4115447f83f611fa4e7c171045d272e4c38398939304f411649c193a212024d8c9e70579269e01b8066934b0d541b787398842125c1d1447f86aa05f423f454988960c52037c08500dd151e39c824a8a8300e40514539889e121a299c083010a21ca037c04100dd14ae14b833104991466221849d06d60e820cbc19700cd088e11184528a1b25841d044fd8416269a269c2fb13dd130e05383090966082c1ef89b089670adc15f40a7856e029a229c30913460fb618a8397889e1272053c9a3057e10b424c40a1837208ba009c0a70026028207ac3ed0986) (ReplayFast.packedGroup 6 0x1f400082cb110e049408f887f10e614cc0d481e100b20ee41dd89a101720304415800510f200bc50888768003000c442800910ea01f4147800710fe04744398001018601ba000c00510f2068c43e8003110a002443a828f00fa0004415800510f205c443b81df0165001e0018885001221d4147807d000a21e40d480db000d00260018885051e001443c800d0226046408b882b10e6221c43f80790596115a001c009002221f444480031056001443c817110ee003c0a2887f024221c40ef802502c90026001882b001221d4002887907c225b401088710186002c0ef888701620b2c4414021800a21e4090887f023621cc001882b002221f40b88877028a0f741ec800910ea034c02a821f028e0054010887b0302053a008c0031056002443a807b000a21e400882b5061e00a405c803f10fe088409a83d507f6076c0f5403f81720c3c004887500f6001443c8121023a21c4299822513a100a600882b1000620ac31d802f0f1d009619a888280230dcc0028003105600440d881748023002443a807b000a21e40d1802f017208940db83f307862684069887103be00a4056400b824a013443f40039112001443c800b00ea21d408a8113022e21c4439887f03c206ac12581ed12da000c1d8804e80170044002887911060cd412c800b035221fc01280af13220142012c117024221d40608870802301b40088887052a220a008c00510f2048c092811910e221fc2088874800b00140088875001204540d3882a80230014008882b02de21f444480b90c76222c1bb816111050046066800583120efc002887d02de20ac0a58231007e009443f8887075e004443a8075010a21c408d887300b2222c0b382990771004608a801104950016002807b00ee21d4004882a829706241df80af110500160028225043a21d408b887e800b06241df814b07e60fd41d783d7004a20ac0048875026a220c187800910ea06c4057887f045201344438311000a18ac442404d8246047c4388533092900160228295000a12a402680d310e1052e4418189077e02bc43f81a5036a05240c3814b10ed02be090811d024a21c429980af110d06261d683f1004a20ac004816f02da21d443e887712be21ec0d0818909990096444829710fa05ac43b8025009d0a5e03b829700a1013e027829784b2220a125c115022621c44d488728463048c092811910e2021443a41ab819a21d408a81a7818a21c2042c88b105601d40428873023e1cf443f408590fe059c4418297010a01640ee83ba82cf069c4af887a82c32204118852a816702cc06dc337111502ce0a2816501660f82026c00910ea030c0ee821f009a0f1c1fe81ea8167002443a80c312da013605880ad059614cc08f888680132224006888302da21dc004888500620c743c782ae80230774438400d9116003444488790666004443b81ab07ca102c19f401181b600ba006c88906e60dd4442831d056900260088a84800f01040f08007077226744d0800d02cd001e0038009016500a60068160802308c4543828f0022092c08a887102322892008c02908320ed420b8447150e0134415801110fa0dec2098340809b01e4026441388260a3c022807f1506045c1dc81a510fd0046018888104622a1c147801102de21e2543c257049e20ac542c03111012a0e02d887b066a257c43c452b86622204128852b082e111c1a0414b8312052c43d473d873e221a0eac19503a91b4634281fb04021b4234ec69d0422083c39e478d8e96084c3c64a81829205ea53fca7f1502181c04985fe9503023c048866c94ff15ac2a680950ac11a160ff820503f21a12534c0830775239e01d80a4899f133c473464f8aba193c04986248b1f29a42c7482f841e084439d41d38422074a326c2bb05990f161e2864d105d29f612b824f10b929ee4358259129d25a611a8a74927f0a8c18b438583760e121a2c36712d101c6011834500e2102c1da427b80be09ea077c259127d03b607780ec94f30d8c1934a7586c60c9251bc209084127460ef840e932b084c0fe8738931f047c174497982ae0d9419348e5867a2652460c39b021910ae15b89a3061210aa015c02b00cd224e01a8066912325c415b897890670e4c1ca857e8f1f0d8c1954181830e060234ec78f04261d32038c071009919761c9842081db220c46180ed1181196e00c809e8c9b032409483c51065190602d80591125120e061840f881e02b2231c58506121602126c1cd019203c42a7402d805a028a025c483016d004619a804b0499002e4c7824d00160044231463d85da1a741944173933e05ca043c087016d18d61828314858310dc11a82c08c1b0d74193448b91ca062c448437f8c8219341bf86530cbe196c32e81b90c1a0db41a786351316188c1ca820509160e8c109863c8cbb08bc0bd80310651194e4e6811713a10dfe1bf835d0cbd0dfe32d81590c460e541bf820b06ca183451b865c86ff1904115834f06fe18f2326c3270c9a0564311464d864e19043268a750cbd11d623a833886ff196c1b681b10c6a084c4b3849b0c8a0eac19e837e8c9b0e74329839502ae18341ac8205064a120411a82c5085a25c43264a7788b2126a53ac1bd070929ce4af8174807b00f411949c385e60baa20dc3df0835264e50c80f292970adc16648e384a6252a2a3c2f30739133e0ee81db11c5))) (q (ReplayFast.packedGroup 6 0xcde4da8144866b24d419b89228573105c1038417040a182a085c66f0412187a007c10b001d0aae1ab89fa808b0db419a404385860ae402180450ab107f60fe83d5040e0aaa007c00f0ce5104e209867506b61c2a20bc6710412188220ac2a114661bda209c35706b219aa208c411040e081430344118cda082430e4279884a09e2205c40b040e08142a6440b8ac208242a74409810a065c123869c848b201c3ff82470fa902b60568244832b00d40ca407980f224fa1f0c97d13f9031e15282a10c8d02ee06380ba876f0edc1f0412b823a049417540f3825603ca1fec82f0f190cce49e893704b2214a198c02b14e108561998331123d02160428213042a1e2a1fdca7b04c2282443143f990a224e412b893487eb1e2410782110e6d03361788a188007000c17740c5818a03340618834818b2364062884287e70a943b043f185be21a21d7c125075d0f862e785c3054617221dbc3b70bf60a842eb43b7853e0a942ee407380e60eda0f5c16902ed05e60b4817881df03bc0f54299847a0ab20acc29902b21af21ecc3e107b10fbe37282070c7d0f9614f870a875b080c0ff8612853307fc1008662809b0a6402685e487230e441d6861887c3080c100860081c70c841ee40b781c602da1eac1fb07a90e161b08384863b016418e43dd872a0fba0acc2050ced02760ac809c87b318b4104867687770f7c1dd4301942e19b410086e0801b003418083d887b70dac511400d827a00321ecc13d00ce1fe20cac19500cd0f5e0908115045907f60fe85ff03f61852014c029060e26620bdc1bd029305ec0a48178813302640e841878d0a061c52f866683fb08240fe8664813f084c04f40ef81de119442a825b10c10f1e1e387e706aa1a5a1e3c35106b21a521d2c3a50c0a081430c433f867e0f1c1048628839f081c0e743d58412081430a413b8276273211dc23b14e90f1e0e38205067d0f0e0dc83da8783056c0a8801e877f2834162839c85070a0c4df4175840e02540ba40a7814e10ac229808d0152283a072c13705ee039401943bd93ca125a1ddc23512e1014615b805087730d5c52641cf856e02540e782be86fb0df44c44221840619720e9c2a31405067e1af8220829f053c183830b0fb105ce0dc8173033d065e0e9874103a6084c3c34037806e065a1dac3b503c607a42c843b58d7e079c2bd43b38c7605da1d8c031133e266a1d7c11d022e0ac4230828911810eb61c88a1e874b081c104866887230254048857a86fb07fc34442b1856211821bdc94d128e0b7c480407988e601e21bcc32111c90dde15b817486eb0d8c4b14367827a08ba1a4c2f305910d061aa817e867f1844103867483d707ac43688e312a107ae23c81eb10c908961038224866b0d5c490422587ee02540e7407f80fe089218ec05700ba225a112c07d121501ee03d8225090508e611c83c0862f1d5c3bf82470ee10b964cb822a855707e43014299809a157c04a858a852f0474084429592e2106c131428f88920c4a139c2bb060a1052136c97b13a9092e1a8814480370dac1a889e6802f006c00b80a4846310241078230847f25bc4734231842618b2022c0450bc202542c1407580ea0eca114c393072a1b82110c2ab070d06860d08378839f0fe40e7421f85760c2c16641ef8426268a0f6c2130749039e10380e683d7095453e41e186ce21620dbc0d908bd061e0c386d0836b0bcc17441ab80ae19020d2c3930721060610389ba829f1f5c18487de828b060437586db029e1cac0d28709028a0a7c37d41618612281a0a2c6fb028a1c540a7872b034a1c240d5862702c206d44c0872482c3069438481450e2a08dc0b089b0836b0bdc4c341ab829e1cac0c086eb025e0c5c22583df147e1c7a0d4c361092105160c086eb05ae05120d2c48f0349069e11e83bc834b0604375814f0e56189c097871f03021bac0a7872b13e6114a0a2c1450b1106861cb8a3883031c7c0a7872b0612194c39981810df506761a789ec833706f44f541898612084c24940a386da028a0c0c14f0e560a940c0849d148a1cba0c0c14f08d21caa03cc35700f1053e38f86fb029e1ccc397836d067a091c4aa4175872627020b3c12513b505961d18973070101461c9805082c708241ac8480829f053c16c858882c30adc38f414f828e1c2437d871f0d9a02ac16a872f0e2a091c15b8a3f029725dc168414785f212220a2c1e70d9904d60a88328823f0d741c1410f86ca06e40cd40e7812a03ca06dc35b146d028e4fb837c807700ec163896f0145030606080488167263c07340b194f20072057c64f015e024404a8586815f178c0478712815b00e401a810e813f0d244f081ee810b08543a3407985460df203bc23f05f901be1ab8a4280db0a844f3405181222702027c01b002e027a026c04d0122024c314404d8ca2023c38b40458086192c047870e8087024404986208083010402288b8807f00fc45d80cb107100fe05f80c5106100a6406830910310096123833a804309b428c82e4802305f40e2821303f607ba007c1fb0db1003652a80dc8017163c10882130b45002608e819c800b09fc033801704dd000e139826f05ea0baa000c883000a21e40008871024221fc0d48003110a045443a807d001220ac12b828f01b6058a004c00110e2001e069804a8003000c442828f000a21e4021800910ea) (q (ReplayFast.packedGroup 6 0x1dda06fc0c5131600b416a8013005e032c066865301be039c3c28769056e05d41ac89790d05039e062898b005a0b54009802f0196033432980df040e091c468833d0eda0adc2598429086610d41e88a0b14ba0b44181877d01860bc44c940df8d961b143678247067a2342066c091011e1b0a017c0c5005e032e3298026805f079401682d5018a262c009802f0e3a187c38680910ca61c84064c33d06da235a021c42912c210bc22c833d06da0e8c0ed833a805f00b416a898b03ca02ac02187130c3a091c017870f06160b8c07086d4805f262c16a802d00260bc409188b911d6032c0648241106e236c01780311475010e05581e5005a0b544c580130086091c057862507d20c2c39182f1024622f41288259116e18ec4164043856e02ac01682d51316079400982d1086e10041ef89fd147e186c17c89650086048c06688b90636032446d4043947e186c4b48042819b0be417580df03fa07c430a40c5805a0b544c58139018a0ed43a040c581ce07a41d686130d961b0c3628247012227f42148433086a0f444a580f30606033406240e78d7a1d1c3a2862d0e9a137415b8247085210cc21a83d11296087c16883030e92030c17882eb01be039a09cc1e503ce185c36e86e10dc61ba415b89fd0156091c0a540c58d8a0c2c363402d85f600b41ce8319137e0d8c158402d805a085c53783af14a500b64ed802d0272031400580d50b660aa64c583b48273045423b40c585aa00b409c80c481ab0fe4154893104b22132062c9db071a0f140628303011a021434e83f5032e0adc50582c101dd00b616a82fb133e0df406a898b00590df61d8835f805e0ca2106c37d0b41067e1af8963033e15d42c085790b0a118c51781a1092e153c20083450aee15841068144833f067c145c13305b507163a7836d0e9905f60be89790d4105f63cc88050ece084c4c5871103820e5423f409f86420dbc04f41238236048c175409f86aa05f40e2809e82ab0554052418587221714321808f0de1054e1b281570f1e0e741458153030903e61ad80f887030c245028a2286fb162c0f185c085c30b1c53242418e26088e38b833d0de105fe00a865a82f304944e4405185ba0c32013c2cd049205fc0bc8027092e12741ef844f00a2079411182d509ba1d4a111c1e505b61d5c184842302661d42028c395049216442e581c100a20b542e48309084604cc2e140518b8a0adc1f183210b99009e0bc817f004e092416680510b9609044b385c90416276c16a89b70aa217142b382b706b205d2028c249131607943ac8967148a082c3ab89b713b60b5433c862f074a1d4c1ac805082f305fc013824913160b3435f86f90af60db4055822305c205e44b0896704261b4a0bcc15102b6262c4bc866906b21be41b6857b049211ac1be8619091e00bc03386ef02f206c41c08415027e0b541d0c2fb0a810df622484290d7227f437b82d50de10b86194832706c6238401d811508ad088e4c586bf0af625e4334824901560b3437c836d029a0ca419383b3028a0e6c1b1895f0dde00ec17086f50c7a046c45f848b019201ac07e88de82ff09244c582cd05ae0b640bf86f90de21bdc1b68491077a25a4266417f92f2009c4c582d709060b6412482cd02fe1f4c3e8868d06da0c241ac820508f505fe16c824902fe0d3c1ac83250d261a4411a84c282ff092416c898b05ae120c0bf84650fc105fe12482b705b2262c16b848308ca1a4410287e314ae05fa013c2cd1316009c111874103ca16cc16c87a9072a092418487ab06da0e844bc837d08f50e861a887ac804f088c1ca83b503fe078c16c875704921d641b6802706970d5c28640278ea2009c099875284471b741da822305b21bda111c6dd0d7e0ed4124822304220924184834b12f219a21a5c35909260b5c24142cd8eb60b343d7898b0dfa0e544bc8697040a0d2c2e78249078e0b6423087e486970d2c4c586fc869707943ad42cd9316078c37e42498472262c3794239872a1f6c3aa89790d1e081411c87dd06da0d6439c82130f2108e611c86530f4d08e60f18754821b0d744c6826e805b04440868089005901be15b806e804f0adc1848a23077a0e8424b8499093a0f7c21c844f09660b3418a80270696092411c447782460e32154c26104aa212a05ec8c5108e02f446e429585e20ba2133c04d06da02ba012c36d056e091c4b88295085e10a4154841d08b2258421a8267004a259c23b82d0899b28cc37e44c386da0ef2063c645018e197a23cc23714690fee1b489e682e70d940b94397861209e6152839682e7055c087895f02e5067e0de819e80c70d6c51f823704f100d6031803514f101b619e836d00d90f5619e804487a70dbc1aa847a8483171c2e78a450b95007e1ae8a2b048208ec00f43a786de0512143c3fb050d0dc61528478854f0c2415e83d5074e127421b8439054e0a7451189a307be11341b884b3062a02541e94495860e0e5a248c309072d120e1c983950de10e5e1898397137111e619e842488e729fc1ac804c817f0adc18480be88d3081c4fc446588c2072c26140bf817e032406189f0817f0adc18a8983089a02fc52342238436088a230c309142a13f42494457920e03244634447856e05d2215c2a502c10ef61de8a22884b0db44f34419848e0c244484417853e275a1eac2b706122612075c0eb1359) (ReplayFast.packedGroup 6 0x1492055c05d00ae016c4e289d913bd01e64c58712805f00bc3298078805f04c40f2802f03ce1ba437180ab061202fc36e813902661b7a05fc02f026207940f386e3017e1b8203cc027005e04c40f281e700f21bb437483970dc501e6017830f0262079405c81730516104c0a18027146601e41cb8707005e0c3c09881e501e501e638e870106da0cf405184fd00f1050e017813103ca1cc4390830901561c2c0138139848e28b41a182d2805f02e401741318172009205ec9b3096d02ee05d80bc825b0a14156412386b20dc2085c10b040a081c30440f986e603e41098027054a0e5c087c0c90f0503e61b98161054a009a079c00f054603be1b983370701030e2d685af06de0c84061809d0b5a032c2d38a230932114419c8247008903ae0f18024818b03ac31a40c38186262c0258395008a16b419e85b1013a0d74065858d0b4e07042d7832104e6151c2d440c38b4a169c15b85af0726262c4bc804b0ac6030c1aa80c5090901164c580450095039e11b841681c70804071407380ae01ca071c3591379037e1b98026808b01140138025013a1d5c1ae82d70ea6092450683bb143501160f1802706ba02740228a0d049208d44b883df0ca6286c3d44045804e07940f1835d013a283402282db0b6608f45334045804e0b5c09d87a4801f003c022809f8372043c0ab8a72808b1ca4022800f013e0d940dd81530e69027e396833d0ded0116373809f0e5a011451880ca808b126c1d5849701be05f404f872d0dce003c37b80450e0a0d14311824b0441037e04f872d0dce1b2447886f709360eac0078045034e1c1204fc385001f19cc0a2800f0d921ca404f80ca819b0e541028359090d032e017879d05ae05f44c586d90f261cec3d080cb085228fc4b889690f2d032e3ce817d056e0f7419087a281930dac1c040c58b5a038c2c640c3809608142b1404b8b0e15ec061858b0096161415284910b01012e16a857f0b020adc419857b0b02161c061858b028a012c1bc832108aa0f8c0ec85748187067c2be80c30af60a7c2c08381074e161a061c09d0b0902de25988b5046e092204ec2d90025023e4a98326810f085c124808501a901b604380b6805f0094009802f03ca01b410985aa80db004c01785bb004a07942fb85c90bd217e402586530bf5012e4b38a7706f100be00982db1316004c012858503ce1b9c0178133011e066a017c013131600942c281e70dce1ca4396871b0156009c123833d07ae23aa012c013004a00bc2dd804a805f004c012802f12f21a04102804b93161b22017c979002600943408025002600bc4c586c9072a1dc43bf804b08422874236817d02661d5c3af808f03360f543c0404b86b60a2c3af40259316009201fc393072a1b0a012c025007718ec1af402580960094017808f0132009c036803f022a00ea01fc08f0132009c1168121007700fc01d80ee8133004c16d835d077d023e00982ae80db0a7c1f94025805e01b4012823b0266026404787450d7a1d1c18484dd01be0f7c0618548811f01b401780250476026409881e9011e114c362408f841e1aea012c02f018a01b40128393072a023c3a2809d0d79023e01780c5004a0e541c9806d002604c44c586c3019a032c184829f011e0abc08c8826818b1d0c0f4898b0d81009601780c5026200943a380cb053e03241c040df93fe1372012c06d013a0092062c06d005e03143a381e9019a009206dc98b0d89033604e86c4818b01b401780c501970aa43a040c586120c5422489611446112c1ef8a3f018a1d1404e80c981920564531867681930e140e240c586120fb40f4821b142a0d4c4c5814480db00bc0098143009601b409881e913160eb436086c50d7e0a7c0478a630772198c1c286ce811f0abc410406d8096004c0a1802f0e8618b43a38741025a1ae4184829f08961134206843900da1af40ae867706b6036c13d838b14a2208a036c62d025a0e54103808f077201b41c2874e80db18b41ec80f90ced012e0998024805f009401781330b2500be2c880130b36165c1848a2d089225842cf8a290b3900b618482b7072628541bb8a61090e11ec249807d08760a4c0d68a69059d009616d8013805e004c16a85970b2216542ce8247005a22440128303061616842cc82f105d20d7450689e904fa0e0a016c235046e29d42c94013805e00b4009804b14ea08d42a8855d0aae0b542aa8025028e157a025c02f005a004c2a8855d0aae091c16a85550aa628fc11b80431122157c181830b00961562009c02f00260b541ba85d90ba617441c982b712f215a410485db134a07641a04063829a29e2009c9790025009619e8024802709d4017801305aa15b42b3856b0ae228fc12382371122010c181830b0ae615bc025c2f106ba27a41744013805a09d4034898b06b6017c104802f05aa20cc0098001030a02bc031857f03c607342da806d0095018e016898b05aa004c02f8001030a0d6c104802f012a11e42c0404b85aa262c02f8275005e00b403185df0b8a178c2f2824702f601a4025888d1136077c0b6889c80c703142c0857b0b0e08dc031824704d62244181829514b503160e081cf044a08dc11c402f818a00b416a898b002600bc064862f0c6e18cc3188613048e024c468833d0c7205ec31d8a0c819300bc01682d5018a262c00980cb019a194c06f87730192)))) (q (q (ReplayFast.packedGroup 6 0x2964038c071066602f401480e281eb046c17782af01aa01c60a7807081cb032c0de84088017032c3068171037a262c04e82d7026604340da80e5005e002a072c0f3008a292c071c84f04b224ea05ac0cb0c1a05c404e82db016a049c04480dc819702741ae83870e6a0a0c5064071914e213c038893a817f04340da400380062634177401180221eec4c580bf0e3900464c5871d072a1dcc07182d705b209243fe88110196205c152809f0d5608141ac80cd08e20e642188029080e039432a801107ed039624780e48197038c16b87fd0196262c38e8a0d0c1a08d40a68225147a1952071c0f30bd5032e4c5871d03861e7a05fc1e30ee5004611b87ed102a078435580110f3d02f610a8334816f262c05b817d0f620c2411487b30f6a25e4345830107a502de4c5802f05b216d2056c195134e0caa002c00514d100b6002802c804f009c51983e481570014153409183fe0fba030c5e103ca1d9202ec75d00b707942ea4059851a2304088808905c1015e1a88420800b0244002805701e612a202bc0051316015c16b805880af0244002805d12f2132c10483cd07a21174030850e800b00144bc80571316131202bc979000a078c263400580ba015c02d80ab000a038c1f383eb12c20f3c4d980f511e213b2002c0ab13160014056845b001e139c05e83c914361382056c0ab015a078c27640ad80ba26cc1ca81e3079e289c27740ab815603cc0f182d9094902ae4c582d901250176002805d000a024405584bc80b30014048805900ae12f426c81810a0902ae0f184b880bb262c25b4005812202dc0024021805e292a002c0050042016402e8057042e02ac05684c909d2084447d88a5020626fc28081b3037e24b2056c021000a02ac10b805900ba015c10788fb114a2094081805900b6278c20381f7139502ae02c84cb09e2142c27581fb03e2101c24f81ef0a0d00160108059000a0c0c05584cb09e213ac0fd81f1135607b2055c98b000a0c0c02c805b015607cc26b40ab800a0c0c02c805b03c607cc274400580b602b400280ab09e2085c2748211125502ae002805b015a01640f9805b042e13ac109892a800b001407a406180ba016c1aa834d07120e62002c00500c2016402d830909f214b42834005815a001405f80fd042e0e7c02d8909015624a4188836f0a8502fe02b805b073e047444f40ad8042060a002c0210306016402d88f500b6016447b80050a860dbc07a400580b2016c0d58021000a23cc18888ef020e0414246818f050202b40e840ab84fe0aba030c05900b6142c29680ca8043008402b805d00c20c7408e88a50236223c07b88af01560b2c454406180c200840d5811d00ae008402d88a301ee02fa030c06113e903de030830c817f22841cf889e80c30d1403040ab8a0e083c27c406185ee225407b8130804300841b0847d0352018405580f9017e147c28484fb0a5207dc1c9848506a614ea05fc05900ba27541838443093a02fc27881ed09d502fe02c805d13aa1114203805b13c613d427b898109e502ae02c805d00b6142c29b80cb02fa28044f14021817e03fc03080ab0a6e0084185853081570174055851f068e148a07fc1390a8902fe05f806102620acc095852501fe0b32095c2f700c201640a18147029604ac47e414b854a0a8c289414780c2051c151820f09e9051e02c805b11e6064c10e88f88287016402d850309e20d5c0fa898b09b104e602c805d00b61444280853f04da278a07cc05900b60ffc07c850913c613ea07cc43d00b201744ea40ab80b2017402b89c50156107c343853a8043016429085430a8a008429b40f781f203da098c05900ba016c28585430a8a277c233840713c6032a07cc0f901ff0a7c02c805d00ae016c07f85110a9614041a989e304ee109c20240ff80b2017402b805b138a107c1ff80ab09fe278c28740f980b2017402d85030a4a148c4ef8467080e278c27a40f78a2e144c28d80ab059902fe07f8103073a06640eb818e816f262c07c4093805e012a048c0bf131603e405f898b05b204c4049845b009612dc1ce809105e2274c271409381ee262c16c80b712ca024c0a140b780b2015c25a84a302721342049c18f13ba024c2508a130961024e02c80570126274c05b84c108660f440c0414380b2015c25f84ab0a3a04e61f08180826302fc16c82d5131604c207bc98b05aa0b6407b8131805e12b207bc2d9131603dc07984a101f3063c52940f7841203dc1e5842d01f2025415f82b7005e12ba07cc04b13fa138207bc05900ae060407b8091009502fe05f80f9131601640988139005e12bc02282bb060a26b42208439130a03d209cc131005e12c2098c13109c60b5c29485150a5e0af4202819109f504c616b8131088a101c09c8191028504e609884410872138426d813909bd050e0988441087213dc27c84f302730c1450580f48263016402e89af12ba149a07cc0bf00b2017429b85310576262c173800f088a101c0c880ca81e7262c01740bf931602fc07980cb09ae0e5407c813909ee0b5c27c84a7061211a4098413989ae016402b84e50263063c23e84ba81f30d641ab84c903c213d2079c0bf01f203cc0c88403080e127c22e805d00b6277c27781ef0a6903e602e805b001e150c0c889e113bd03ce07c84e0817f194c02c805b0a02152c4c584e703ea0d541a984d503c2) (q (ReplayFast.packedGroup 6 0x3ec086806c822f25244ac80df10d5044617f82d502221224157411185aa04cc15640fb806e02ac07d822d023a0262036c06d10b621ac076886280db01b40458087128101b64a480e5129d00de17f803707390166017810c806f0bfc16b806d058e262c16a863b02f604b402c8037045605ac4c582d7005e00940258111022e01d404288cd039a245a08bc11f03ba24e40438934806f2a0408b803682230b5c012898b005e030c093811104262142093c83703ba212a088c0eb0426213202cc2d70c760c8c0bb40378222016401b41238bee0c24008410d8616043208fc8eb010e23b208dc0b50929043618385e88213002c15640fb81f6046404c40bd81aa1932001c0bd0005041e030842480e301c44d1410592fe25c2057c971083603da001c0af000503de06a806101ed000e1378002820724144ac82df12ad02ce41888d500ea2332057c08904de02ca046c86705be21aa033c0d51121013646788cb01da234a009c04d0282004a026c06705aa0b644c580af01422734117822d04ce013423981b104160e8c030846e80cf023453582fb027e059c18f83c314a60a240338015112600ac0f540ff90de0fc442040fd81f2243448a8075108d03e607c808701d6212207cc845010a2442014c265005103de131802881eb09a401440ed849e00a2075c2550051039e14e802881cb094c01440e384b600a206fc25f00510356123802881970b74138400385da000a05fc2f7000502f61798002805b00bc016403980720552034c02f041900d601a8068816b0a9401440ad8e02074c33740ab8692000a04cc9c30005024611b8028811f0a7c014406f8cea0254352405b90760b7c42b405781e616dc16c801100ae002c03087be80af1ee402b898b0dc607e43c540578052002c3df898b0dc60e54152801b0f79010e17a8002805b03ac0254003800600b40218003005a015c16c87c080af00a4001802d00161f1c3db83970f85010e07985b88007002c037805700b6010c00182db027a27241b3820b0362024404c8803011e203a04cc35706da0592048c00300ae016c16d89c90416002c037881902c2004202bc98b005e0b5c02b406f80b6010c037802880af010c02d827500ad023e02d80430052039c4e6881a80df0a7c150881a80b7262c0178003027e27341e182d505b2010c4c580290ade012c2fa85e10bce081403740439316010c16c808f00b5010e021808f891e000a021c00b13161d7438187950fe21fcc1ca81f9013e010c0c487ea80b71d7402d870280af002c2f785e70bea175415180c90be500b64c5802d00161c9c014871900ae1c8c16c8397001d015e049802d811e0b5c0f180570eca023c05c81ff0006024433f83450eba0d5c269802c81230b641ac8765017200b63bc802d0edd023e0e3802f1491018619e8028808b0a84014400380060b6402240039316000c079804b149216e202bc00b0ef9011600580031316018402287c103c6003a022c0610006262c02286e50e4e0844014842b0e310116030804500061f12022c0610006023c022839503c61f1c02b849707b61eda022c98b00c2000c04786e50e4e011402b8497113101161c9870f02660cdc02240618ef21dec3be808f13161b1c1ca8057092e0f6c3b7405d86da2652021c35906ae1a62001c04300060b64079800b0be9010e02e802900060b6416a8a4f00850176014800305b20b5402180610006023c014806f05b20b54021837500b9010e4c5808f0e1e1c6403783750e05000e014898b0086000c38c800b0e4e0e5c39140038086000c05c802901220264005880f0a7a02ac40e40998052000c0218091072a023c04f80990022048c3534099857a0e5c06686b081230b5c3fd800b10060e5c400404380060b5c014898b001e19643bc817d101602542598819048e002c021881a8007000c4c58a4f0e31000e048830d061200a407985f104f2000c2fa4091931600bc2f7408f9316023c10382030dca027c15c408f8572188404f809081170974014408784ae00a2042c261005101d612c802880e307741674045855a0e5401088288053037c00582cc8043009c007401f805e25d2005c003013a002c4e3830c8017047c04e82ae8007002c4e380cb141a0d7400f800b1316027405f810d00060b6c52c811b022608fc06e401f82e21832005c0cb037a085c1ae800b1456032c0b481bd013a007c01080b905ae18345068171046a01140148863126623a44878075124900a60a78071053602140144071810e022c06a40458042283411a80cb0c1a05c416b800b037a02740228087011624cc06a814e808b046c010835d0196033c506860d003e002c5158169037a02740ea8029021203b41184021813a0b6c038809d05b6090c02a898b008a00841434045805e011200fc09901a2035c00f408587ea02144eb83fc805324dc49980bd0051022e0cb83f50d3a10641fe401f86ba027408983830116007c157407182660aba005c35d145605a4005807114da0caa038c35d001601c4089800280e3032c0de835d0016045c0b88a2b02d20e1404e8373011e01c42468034811f032c0b8835d145605a40de8385013a0dcc056821700e31024038400b8016032c0de82168017002c05a801f06ba02744c58a2b0196023c506860d02e2002c05a82db046605a41c2837300ce039407a80dd014a) (ReplayFast.packedGroup 6 0x960018030802f00940018017006304ec013839501421a944c580090822201c00a87ff061200ca012c0030142262c0048017082200540138395016a0094014c01100521a7a012c015002e028400cc0b50006262c0048411004e0e540228a6106b21a8a00bc015014204ec0048017003219840128656803300240138395131602d400c801102161824014c06106b2109200cc009004e25c40578431019a183a00bc015002e028409d8027072a0fdc11283df085a07042258019016a058c18983090cf900663c280250eed005e0a68027039207340ce8326802b000c04e8009004e0864009817d06fe00640188029058610a421a801501ba02a400b8225029a013200bc09d004e0e3c0e08771062e0b4200ac013000602740be8019006200a41618429086a002410c837f0172009c4c58017002a07ac07c814d007201f41128081071e07043b88317081e0b42014c23500d9006604e800302fa004c09d80090052006400a81eb029a010411a809114ea0ab43fa87f700c2022a020c009043202741bf800302fa004c09d80270586089421781c1083a1dc43bf80f70f01006600c80b2805304ec06c804701420274027842f00821074409881f007a035411a8028809f0274001817d00260b0c11a803c8083002410c809d06fe004c0138395085e10b420e803700c2235407a8969055900de0b186b28063000c04e8009004e0e5410c8031007a08d401b80b502fa0dfc1618207085a01044e7832680830d3c240403781b2034c018813b007a010411a800901420ea400080b9000602740138219006e05f41bf87811026207c35a82b70586070406a81a50862073c44888b911862344197832d031a062c14881dd035e01ca01bc03d046a00240138003011e00dc3bb86570ffe1fbc0e0836300932884112403d939e0ca201bc08f0062000c11a8037048a1fa43b688b906c6077c193816d119100de25982b7085200dc06a802b0f0900de4488311118500c61178013016a009c0e580090142000c1ca898b037a05c4011830900620254037880700670f4c40440318026002405a80230612009c0e680030cc2194406a889101c62462015c43512c20c2403840238006009c32b80950ffd004e0098009004e000c10c817d012a0dfa00cc00b013a0ad200ac98b0006005400c80a4803b0d441fd400d86d20c8406a84748013002409f8003027a0b6a004c00b045e123c004819500560ab4117800902e2123c0ca802b009e00dc4c5802f045a06e40bc800d012e033c00e811d00650076074839b017e040419280030432007401e80fd006201440248085023e22b401180c0809301244554051810e01d4459804980460122018c0ff006203ac04640318062218a027c00305b500ae4c5800305b20e82004c22f0372123c116804f005606dc004404f800601360f58043816204d201bc22d01360a5a018c85f05be20f2013c0371316000c01882d9001e04ec013804d0e1a1c04008872100860e4c0308357013e02b40518a410c3d01364c5803105b2003c01b813b004e000c026804f0e161bfc0578706809f262c01882d9001e0134001804f0e2e0094398404f80620b644c5800f011e262c01882d9001e0134001830909220c4c0828712809b262c01882d9001e000c01b800b004e051402680910e26124438b404d9316003c01b80c90e15010e01b898b00061c340488700806f123c4c58037009a0dd40af800f0086013c08d8010809f02d44c580ee809b013401b898b00160dd439086290e62057c0078309008602f421b843907be10fc22680c5096501364c580030e1a1c4c00583750e2e011400740379316000c01b870d0e26002c38b8045013a003a01bc969006d011605a8490806f262c04e800f00160e4c4c58037077a187c39086d7002219bc06d835900b900de4c583368063262c04940258612019a001c025006e000c018823d00d500c60128003006e069c032402580060b144f7800305ae0b54012863b02f60a62012c031004a000c16b80f30ae618ec0bd40258062000c01b898b05ae0b541b9823d008a00941ab802f009615c42058395020d00c64c5802f000608f416b898b00960e5401b840b00060b540278031023205ec1db804d05ae0b540898099018604340708902809f0b5c4c5804b072a00dc2058003058e08d416a89cd076e0134027805101aa17b42f481d30ba5014609185fd0bee0aac2ec404f919a22ac078890c809b154c2ae85570abe0d2c2ad4025804a15a2022c045004a0eda022c08f008a1ad2012c67b03ca19aa001c025045e009401b898b05ae0b540de8003133e01540b8845f00ee02ac0178051055a0edc086804d122622c4126891a800706f401282d705aa0164090800301560bf41e28051055a0edc05d400380b200dc4c582d705aa013c0bf81eb078204cc04481090006032c092805a80b308b4012c98b05ae0b5408a811905ca089c08981bd056a026402c8119022602640b7802f004a043426740bb8176043408b406d80da021407180eb10a901b6036885d01da2192045c95101ca21b202dc08b01f6016c08180df011b023441f4103928a0b7c47f405b810a038c02d40fb81f60214071885a81f721ac06f8948811703fc1bd808b020501b604580871285016602c806c806f00dc17f82c905ae06dc088898b05aa04dc1168125005e))) (q (q (ReplayFast.packedGroup 5 0x4c0a4400193160ab4000400f8016262c012800f0016027405a8019856a0022007c09d1316008c007400180020022006c00d001d0046013801103c61dfc05a87848023004405a8018804f003c05a8730801b1e040f1800c804b005c3bb81e30e41006e063808f016a1922000c02f0002012c05a801a8047078c3b8401f82a2010a000c00100d100760008186803700042dd401980021f2200bc00100ad005600080b6802700040df401180021f3a006c0010f9900264c5800d0022004c0f180150422005c004800e802f058438640138022003400a8013001a00444c580150d8607fc01f801700161db200bc06100361daa00ac2d70029004600a800d002e078c005898b04220b6400781610e4200441b6806112b5005e005898b002e1b3c00b80151316006416c800e803303bc06d40178032005400b82d9003a043c3bf401d81aa01844a84019802e00340ff83930022018400e8774802f002c3bb800d002a0b64005878102c2083c39f400d8002005416b80b700ae0adc005800d0032000400b874e80330004006801500ae0b5c05b82b70002005c248874c801b000400a805705ae02dc15b898b04520b64005800f0f9a1d2c3e481c100c200343e5401780560c241474015801600044c5806901e6012c1ca802d0b7a0054083800106a216fa00ac001131601a4079802d009616f41b681c9040a24740ab85648007000c004817d002a000418480b70342262c3614015800205f405b812f04060e540f18a1500161db41a8876a80271da40f1807880130b64000898b003e02da001c763000202dc0f1898b0e190006001809d05b60274001800102fa04ec00a812900121db43ff845304261e6a004c09f013a000c000801902f9000600a80d701a202740048027072a262c04f8001002e0044085806106da008c00986a90ee222f41ac81dd0e71008e000801700220184004898b013e042c00a8129004e0e5405a853900360d6435640178002027c00a8129004e005c05a8045004a032410286b6802f0adc000809f002a035c04e8009004e0e5410c801306fe0afc2168017006d000604f8015001200d406b812902760274013898b04320cfc011802500260dfc3c086b50002070402f81cf00c61fda012c027072a0c2450a8315069e112c1dd83248047027c00480270cae008c3bb86af0002070402f87ef00520d8c11a8048802f018406a88d0802b04ec0508017046a00940488015005300240138a750c921fbc34d8446802b005c0128235002a028409d80b514ea00f434d822f045a06c41058165014e0db40084025802a02840128019816a000c4c580090822009c1ca80190051) (ReplayFast.packedGroup 2 0x78c111400580fe23ac4978927122223440ef81a301060014073807a801300040ab800b0045000e0008157001600ec0114001864e003c04e800b13160d3c1cd836506c6007415680090652008411a839500020b5c00f848703d610c406c8053066225c4001801a8003027400583630001003e00780168047)) (q (ReplayFast.packedGroup 1 0x5244bc80128003001c005809d0032000c00480d90002056c4b5816d02e2027416b80b9001e002c4c5801101aa001403080e3001a0c2444880150eda) (ReplayFast.packedGroup 0 0xb0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14376 : (runProg 6 (evenMask 217) (s14376,get4 s14376 0) p14376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h63 h64 h79 h84 h93 h94 h100 h114 h117 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u124 (R u114 (R u84 Z2707 84) 114) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u123 := (R (R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3123 u92 92) u116 116) u122 122) 124) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u44 := (R u108 Z2242 108)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have u99 := (R (R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107) u115 115)
  have u119 := (R (R (R (R (R Z2877 u87 87) u103 103) u115 115) u117 117) u127 127)
  have good : Claims4 f s14376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5763 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u62 Z1515 62),Z3591,(R Z4922 u91 91)⟩,⟨⟨Z387,Z6893,Z387,Z387⟩,Z1960,Z3866,(R Z5215 u91 91)⟩,⟨⟨Z685,(R Z7375 u116 116),Z685,Z685⟩,(R u126 Z2394 126),(R Z4411 u93 93),(R Z5364 u107 107)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z2902 u64 64),(R Z4790 u107 107),(R Z5491 u91 91)⟩⟩,⟨⟨⟨Z35,Z6329,Z35,Z35⟩,Z1614,Z3672,Z4944⟩,⟨⟨Z489,Z6979,Z489,Z489⟩,Z2042,Z3975,Z5270⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z7602,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R u57 Z2518 57),Z4527,(R Z5387 u107 107)⟩,⟨(R u7 Z1132 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4810 u91 91),(R (R Z5567 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6777 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u114 Z1757 114),Z3737,Z4984⟩,⟨⟨Z551,(R Z7061 u99 99),Z551,Z551⟩,(R Z2160 u44 44),Z4091,(R Z5316 u91 91)⟩,⟨⟨Z803,(R Z7800 u99 99),Z803,Z803⟩,(R (R Z2689 u20 20) u50 50),(R Z4655 u115 115),(R (R Z5431 u91 91) u100 100)⟩,⟨(R u57 Z1239 57),Z3424,Z4835,Z5625⟩⟩,⟨⟨⟨Z293,(R Z6864 u99 99),Z293,Z293⟩,Z1837,Z3803,(R Z5048 u115 115)⟩,⟨⟨Z609,(R Z7214 u119 119),Z609,Z609⟩,(R (R Z2316 u46 46) u61 61),(R Z4279 u107 107),Z5342⟩,⟨(R Z938 u20 20),(R u126 Z2813 126),Z4768,(R Z5461 u91 91)⟩,⟨Z1358,Z3503,Z4860,(R (R Z5688 u100 100) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5783 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u62 Z1520 62),Z3609,(R Z4928 u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z6899 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1966,Z3875,(R Z5235 u100 100)⟩,⟨⟨(R Z699 u94 94),Z7425,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u63 Z2407 63),Z4439,(R Z5369 u117 117)⟩,⟨Z1077,(R u57 Z2935 57),(R Z4795 u117 117),(R Z5511 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6685 u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1653 u92 92) u94 94),Z3707,Z4949⟩,⟨⟨Z493,(R Z7016 u99 99),Z493,Z493⟩,Z2049,Z3999,(R Z5278 u107 107)⟩,⟨⟨Z758,Z7655,Z758,Z758⟩,(R (R (R u114 (R Z2610 u113 113) 114) u116 116) u122 122),Z4559,(R Z5398 u115 115)⟩,⟨(R u7 Z1146 7),Z3326,(R Z4818 u93 93),(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6791 u116 116),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1779,Z3758,Z5009⟩,⟨⟨(R u28 Z558 28),(R Z7100 u99 99),(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R Z2187 u105 105) u122 122),(R Z4199 u93 93),(R Z5320 u91 91)⟩,⟨⟨(R u65 Z840 65),Z7809,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2741 u61 61),(R Z4699 u115 115),(R Z5435 u91 91)⟩,⟨(R u28 Z1299 28),Z3452,(R Z4842 u100 100),(R Z5633 u115 115)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z6872 u116 116),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R Z1844 u44 44),Z3823,(R Z5196 u100 100)⟩,⟨⟨Z652,(R Z7275 u99 99),Z652,Z652⟩,(R (R Z2342 u105 105) u125 125),(R (R Z4315 u91 91) u93 93),(R Z5347 u115 115)⟩,⟨(R (R (R (R Z969 u67 67) u87 87) u91 91) u115 115),Z2826,Z4773,(R (R Z5468 u91 91) u115 115)⟩,⟨(R u28 Z1406 28),Z3531,(R Z4869 u107 107),Z5714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5797 u107 107) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u63 Z1560 63),Z3642,Z4934⟩,⟨⟨Z453,(R Z6916 u119 119),Z453,Z453⟩,(R u7 Z1986 7),Z3879,(R Z5251 u100 100)⟩,⟨⟨(R Z704 u94 94),(R (R Z7472 u99 99) u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,Z2463,Z4459,Z5375⟩,⟨Z1101,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z4801 u91 91) u100 100),(R (R (R Z5523 u93 93) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6743,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z1663 1),Z3713,(R Z4956 u91 91)⟩,⟨⟨(R Z518 u15 15),Z7028,(R Z518 u15 15),(R Z518 u15 15)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z4019,(R Z5287 u115 115)⟩,⟨⟨Z777,(R Z7777 u99 99),Z777,Z777⟩,Z2619,(R Z4595 u107 107),(R Z5409 u115 115)⟩,⟨Z1182,Z3355,(R Z4823 u93 93),(R Z5608 u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z6854 u116 116),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1821,Z3763,Z5018⟩,⟨⟨(R u108 Z579 108),(R (R Z7156 u99 99) u116 116),(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R Z2213 u44 44) u59 59),(R Z4219 u107 107),(R Z5327 u93 93)⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R (R Z7825 u99 99) u116 116),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R u62 Z2774 62),(R Z4739 u100 100),(R (R Z5443 u91 91) u100 100)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3458,Z4849,(R Z5665 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6884,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1922 u69 69) u117 117),Z3830,Z5200⟩,⟨⟨Z663,(R Z7300 u99 99),Z663,Z663⟩,(R u126 Z2377 126),(R Z4371 u93 93),(R Z5353 u100 100)⟩,⟨(R u84 Z1008 84),(R u63 Z2843 63),(R Z4779 u115 115),(R (R Z5474 u91 91) u107 107)⟩,⟨(R Z1470 u61 61),Z3545,(R Z4878 u115 115),Z5725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5818 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1606,Z3651,(R Z4940 u100 100)⟩,⟨⟨Z472,(R Z6939 u99 99),Z472,Z472⟩,(R u7 Z1997 7),Z3883,Z5260⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z7550 u99 99) u116 116),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R u108 Z2485 108),(R (R Z4495 u100 100) u115 115),(R Z5382 u107 107)⟩,⟨Z1121,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4805 u91 91),(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6759,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1735 u50 50),Z3719,(R Z4963 u91 91)⟩,⟨⟨Z546,(R Z7046 u99 99),Z546,Z546⟩,(R u57 Z2089 57),(R Z4063 u91 91),(R Z5307 u117 117)⟩,⟨⟨(R u79 Z788 79),(R Z7789 u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2634 u59 59),(R Z4631 u115 115),(R (R (R Z5422 u91 91) u93 93) u107 107)⟩,⟨(R u84 Z1219 84),Z3385,Z4830,(R Z5618 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1828,Z3789,Z5029⟩,⟨⟨(R u108 Z587 108),Z7193,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u124 (R u108 Z2287 108) 124),Z4263,(R Z5333 u93 93)⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z7846 u116 116),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R u62 Z2787 62),Z4743,(R (R (R Z5449 u91 91) u100 100) u115 115)⟩,⟨(R u28 Z1342 28),Z3489,(R Z4854 u115 115),(R (R Z5673 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6888,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1949 u46 46),Z3839,(R (R Z5210 u91 91) u100 100)⟩,⟨⟨(R Z678 u46 46),Z7348,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u126 Z2388 126),(R (R Z4387 u93 93) u107 107),(R (R Z5358 u100 100) u115 115)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2888,Z4786,(R Z5481 u91 91)⟩,⟨(R u62 Z1507 62),Z3570,(R Z4885 u117 117),(R Z5747 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5765,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u62 Z1516 62),Z3594,(R Z4923 u93 93)⟩,⟨⟨(R u1 Z389 1),(R Z6894 u99 99),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1961,Z3868,(R (R Z5217 u91 91) u115 115)⟩,⟨⟨Z687,Z7389,Z687,Z687⟩,Z2401,Z4427,Z5365⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R Z2925 u116 116) u119 119) u128 128),Z4791,(R (R (R Z5499 u91 91) u115 115) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6341 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1618 28),Z3674,Z4945⟩,⟨⟨Z490,(R Z6981 u119 119),Z490,Z490⟩,Z2044,Z3983,(R Z5272 u115 115)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z7603 u116 116),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R u114 Z2605 114),(R Z4539 u117 117),(R Z5392 u115 115)⟩,⟨(R u7 Z1135 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4813 u93 93),(R (R Z5568 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u114 Z1758 114),Z3739,(R Z4992 u100 100)⟩,⟨⟨(R u28 Z552 28),(R Z7075 u99 99),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z2162 u44 44) u46 46),(R Z4103 u115 115),(R Z5317 u91 91)⟩,⟨⟨(R Z810 u72 72),(R (R Z7801 u99 99) u116 116),(R Z810 u72 72),(R Z810 u72 72)⟩,(R (R (R Z2690 u20 20) u50 50) u60 60),(R Z4659 u117 117),(R Z5432 u91 91)⟩,⟨(R u57 Z1242 57),Z3425,(R Z4838 u100 100),(R Z5627 u115 115)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6866 u99 99),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R Z1839 u44 44),Z3806,(R Z5193 u91 91)⟩,⟨⟨(R u79 Z626 79),Z7224,(R u79 Z626 79),(R u79 Z626 79)⟩,(R (R Z2318 u46 46) u61 61),Z4283,(R Z5343 u107 107)⟩,⟨(R Z940 u20 20),(R u126 (R u114 Z2815 114) 126),(R Z4770 u93 93),(R (R Z5464 u91 91) u107 107)⟩,⟨(R u28 Z1395 28),Z3505,(R Z4863 u115 115),(R (R Z5689 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5789 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1553,Z3613,Z4929⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z6900 u119 119),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1968,Z3876,Z5237⟩,⟨⟨(R Z701 u94 94),(R Z7437 u99 99),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u63 Z2413 63),Z4443,Z5370⟩,⟨Z1082,(R u57 Z2936 57),Z4796,(R (R Z5512 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6713,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3708,(R (R Z4952 u91 91) u93 93)⟩,⟨⟨Z503,(R Z7017 u99 99),Z503,Z503⟩,Z2070,Z4007,(R (R Z5280 u107 107) u115 115)⟩,⟨⟨Z770,Z7657,Z770,Z770⟩,(R (R (R u114 Z2612 114) u116 116) u122 122),(R Z4571 u115 115),(R Z5399 u117 117)⟩,⟨(R u7 Z1148 7),Z3335,(R Z4819 u93 93),(R (R Z5593 u100 100) u115 115)⟩⟩,⟨⟨⟨Z163,(R Z6849 u99 99),Z163,Z163⟩,Z1787,Z3759,Z5013⟩,⟨⟨(R u28 Z560 28),Z7149,(R u28 Z560 28),(R u28 Z560 28)⟩,Z2207,Z4203,(R (R Z5322 u91 91) u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z7810 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2743 u61 61),(R Z4711 u117 117),(R Z5436 u91 91)⟩,⟨(R u28 Z1300 28),Z3454,(R (R Z4844 u100 100) u115 115),(R Z5634 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6875,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1871,Z3826,Z5197⟩,⟨⟨Z653,(R (R Z7276 u99 99) u116 116),Z653,Z653⟩,(R (R Z2344 u105 105) u125 125),(R Z4319 u91 91),(R Z5348 u117 117)⟩,⟨(R u84 Z997 84),(R u63 Z2827 63),Z4774,(R (R Z5469 u91 91) u117 117)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),Z3533,(R (R Z4871 u107 107) u115 115),(R Z5717 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5799 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u63 Z1566 63),Z3645,(R Z4937 u91 91)⟩,⟨⟨Z456,Z6920,Z456,Z456⟩,(R u7 Z1987 7),Z3880,(R (R Z5253 u100 100) u115 115)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z7480,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4471 u100 100),(R Z5377 u115 115)⟩,⟨Z1105,(R u62 (R u57 Z2971 57) 62),(R Z4802 u91 91),(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6749,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1692 65),Z3715,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R Z519 u15 15),(R Z7029 u116 116),(R Z519 u15 15),(R Z519 u15 15)⟩,(R (R Z2080 u72 72) u103 103),(R Z4031 u115 115),(R Z5293 u115 115)⟩,⟨⟨(R Z779 u15 15),(R Z7779 u99 99),(R Z779 u15 15),(R Z779 u15 15)⟩,Z2620,(R (R Z4603 u107 107) u115 115),(R Z5412 u117 117)⟩,⟨Z1197,Z3357,(R Z4826 u100 100),(R Z5612 u115 115)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6855 u119 119),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1822,Z3764,(R Z5022 u107 107)⟩,⟨⟨(R u108 Z581 108),Z7164,(R u108 Z581 108),(R u108 Z581 108)⟩,(R (R Z2214 u44 44) u59 59),(R Z4235 u115 115),(R (R Z5328 u93 93) u100 100)⟩,⟨⟨(R u114 Z897 114),(R (R Z7830 u99 99) u116 116),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u62 Z2780 62),Z4740,(R (R Z5444 u91 91) u100 100)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3469,(R Z4850 u107 107),(R (R Z5667 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6885,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3831,Z5201⟩,⟨⟨(R Z675 u46 46),Z7338,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u126 Z2380 126),(R (R Z4375 u93 93) u100 100),(R (R Z5354 u100 100) u107 107)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2878,Z4781,(R (R (R Z5476 u91 91) u107 107) u115 115)⟩,⟨(R Z1471 u61 61),Z3547,(R Z4879 u117 117),Z5729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5820,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1607 28),Z3653,Z4941⟩,⟨⟨Z477,(R Z6952 u99 99),Z477,Z477⟩,Z2030,Z3884,(R Z5264 u117 117)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z7558,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R u108 Z2487 108),(R (R Z4499 u100 100) u117 117),(R Z5383 u107 107)⟩,⟨(R Z1124 u94 94),(R u126 Z3207 126),(R Z4806 u91 91),(R Z5548 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6771,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z1744 114),Z3722,(R Z4966 u93 93)⟩,⟨⟨Z547,Z7048,Z547,Z547⟩,(R u57 Z2095 57),(R Z4067 u93 93),(R (R Z5313 u91 91) u93 93)⟩,⟨⟨(R u79 Z790 79),(R Z7794 u116 116),(R u79 Z790 79),(R u79 Z790 79)⟩,(R Z2638 u59 59),(R Z4635 u117 117),(R (R Z5424 u91 91) u93 93)⟩,⟨(R u84 Z1221 84),Z3386,Z4831,(R (R Z5620 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1830,Z3799,(R Z5037 u115 115)⟩,⟨⟨(R u108 Z590 108),(R Z7195 u99 99),(R u108 Z590 108),(R u108 Z590 108)⟩,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z4267 u100 100),(R (R Z5336 u93 93) u117 117)⟩,⟨⟨(R u114 (R u84 Z906 84) 114),(R (R Z7848 u116 116) u119 119),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R u62 Z2792 62),Z4744,(R (R Z5451 u91 91) u100 100)⟩,⟨(R u28 Z1346 28),Z3498,(R Z4855 u117 117),(R (R (R Z5675 u100 100) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6889,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1950 u46 46),Z3840,(R Z5211 u91 91)⟩,⟨⟨Z679,Z7364,Z679,Z679⟩,(R u126 Z2390 126),(R Z4391 u93 93),(R (R Z5359 u100 100) u117 117)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2897,(R Z4787 u100 100),(R (R Z5484 u91 91) u117 117)⟩,⟨(R u62 Z1509 62),Z3583,Z4886,(R Z5753 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5770 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u62 Z1518 62),Z3595,(R Z4925 u100 100)⟩,⟨⟨(R u1 Z398 1),Z6896,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1962,Z3873,(R Z5222 u93 93)⟩,⟨⟨Z689,(R Z7390 u116 116),Z689,Z689⟩,Z2402,Z4431,Z5366⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R Z2926 u116 116) u119 119) u128 128),Z4792,(R (R Z5500 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6577,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u28 Z1623 28),Z3675,(R Z4947 u115 115)⟩,⟨⟨Z491,Z7003,Z491,Z491⟩,Z2047,(R Z3991 u91 91),Z5274⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z7615 u99 99),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u116 116) u122 122),Z4543,(R Z5393 u117 117)⟩,⟨(R u7 Z1137 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4816 u93 93),(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6786 u99 99),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1760 u100 100),Z3741,(R Z4995 u100 100)⟩,⟨⟨(R u28 Z554 28),Z7077,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u108 Z2173 108),Z4191,(R (R Z5318 u91 91) u107 107)⟩,⟨⟨(R u1 Z814 1),Z7803,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2692 u20 20) u50 50) u60 60),Z4663,(R Z5433 u91 91)⟩,⟨(R u57 Z1248 57),Z3427,(R Z4839 u100 100),(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z6867 u99 99) u116 116),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R Z1840 u44 44),Z3808,(R Z5194 u93 93)⟩,⟨⟨(R u79 Z629 79),(R Z7237 u119 119),(R u79 Z629 79),(R u79 Z629 79)⟩,(R (R Z2319 u46 46) u61 61),(R Z4299 u117 117),Z5344⟩,⟨(R Z941 u20 20),(R u126 (R u114 Z2816 114) 126),Z4771,(R Z5465 u91 91)⟩,⟨(R u28 Z1397 28),Z3506,Z4865,(R Z5690 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5791 u107 107) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1554,Z3620,Z4930⟩,⟨⟨Z440,(R Z6910 u99 99),Z440,Z440⟩,Z1969,Z3877,(R Z5248 u100 100)⟩,⟨⟨(R Z702 u94 94),(R Z7469 u99 99),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z4451 u115 115),(R Z5373 u107 107)⟩,⟨Z1088,(R u57 Z2945 57),(R (R Z4799 u91 91) u93 93),(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6731,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3710,(R Z4953 u91 91)⟩,⟨⟨(R Z514 u15 15),(R (R Z7020 u99 99) u116 116),(R Z514 u15 15),(R Z514 u15 15)⟩,(R (R Z2077 u100 100) u103 103),Z4011,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨Z771,Z7699,Z771,Z771⟩,Z2614,(R Z4575 u117 117),Z5400⟩,⟨(R u7 Z1149 7),Z3351,(R (R Z4821 u93 93) u115 115),(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6851,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1788,Z3760,Z5014⟩,⟨⟨(R u28 Z563 28),(R Z7153 u99 99),(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z2210 u44 44) u59 59),(R Z4207 u100 100),(R (R Z5323 u91 91) u117 117)⟩,⟨⟨Z864,(R Z7815 u116 116),Z864,Z864⟩,(R Z2744 u61 61),Z4734,(R (R Z5438 u91 91) u115 115)⟩,⟨(R u28 Z1302 28),Z3455,(R (R Z4845 u100 100) u117 117),Z5635⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6876 u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1879,Z3827,Z5198⟩,⟨⟨Z654,(R Z7285 u116 116),Z654,Z654⟩,(R (R Z2346 u105 105) u125 125),(R Z4343 u91 91),Z5349⟩,⟨(R u84 Z999 84),(R u63 Z2830 63),(R Z4775 u107 107),(R Z5470 u91 91)⟩,⟨Z1461,Z3534,(R Z4873 u107 107),(R (R Z5720 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5807 u107 107) u115 115) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1574 u15 15),Z3647,(R Z4938 u93 93)⟩,⟨⟨Z459,(R Z6925 u99 99),Z459,Z459⟩,(R u7 Z1995 7),Z3881,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z7481 u116 116),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4483 u100 100),(R Z5378 u117 117)⟩,⟨Z1114,(R u62 (R u57 Z2972 57) 62),(R Z4803 u91 91),(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6755,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1712,Z3716,(R Z4959 u91 91)⟩,⟨⟨(R u79 Z520 79),Z7038,(R u79 Z520 79),(R u79 Z520 79)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z4055,Z5295⟩,⟨⟨(R Z783 u15 15),(R (R Z7780 u99 99) u116 116),(R Z783 u15 15),(R Z783 u15 15)⟩,Z2623,(R (R Z4607 u107 107) u117 117),(R (R (R Z5419 u91 91) u93 93) u100 100)⟩,⟨(R Z1203 u20 20),Z3359,Z4828,(R Z5613 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z6856 u99 99),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,Z1824,Z3786,(R (R Z5024 u107 107) u115 115)⟩,⟨⟨Z583,(R Z7165 u116 116),Z583,Z583⟩,(R u124 (R u108 Z2280 108) 124),Z4243,(R Z5330 u93 93)⟩,⟨⟨(R u114 Z899 114),(R (R (R Z7832 u99 99) u116 116) u119 119),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u62 Z2781 62),Z4741,(R (R (R Z5445 u91 91) u100 100) u107 107)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3471,Z4851,(R Z5669 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6886,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1924,Z3833,Z5205⟩,⟨⟨(R Z676 u46 46),Z7340,(R Z676 u46 46),(R Z676 u46 46)⟩,(R u126 Z2382 126),(R Z4379 u93 93),(R Z5355 u100 100)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2884,(R Z4784 u91 91),(R (R (R Z5477 u91 91) u107 107) u117 117)⟩,⟨(R Z1472 u61 61),Z3548,Z4880,(R Z5733 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5829 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 Z1611 28),Z3656,Z4942⟩,⟨⟨Z485,(R Z6964 u99 99),Z485,Z485⟩,Z2035,Z3885,Z5265⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z7560 u119 119),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R u108 Z2498 108),(R Z4519 u107 107),(R (R Z5385 u107 107) u115 115)⟩,⟨(R Z1127 u94 94),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z4808 u91 91) u115 115),(R (R Z5552 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6772 u99 99),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z1755 114),Z3733,(R Z4972 u93 93)⟩,⟨⟨Z548,(R Z7051 u116 116),Z548,Z548⟩,(R (R Z2157 u44 44) u46 46),Z4071,(R Z5314 u91 91)⟩,⟨⟨Z796,(R (R Z7796 u116 116) u119 119),Z796,Z796⟩,Z2672,Z4637,(R (R (R Z5426 u91 91) u93 93) u115 115)⟩,⟨(R u84 Z1226 84),Z3388,(R Z4833 u115 115),(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6861 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1831,Z3800,(R Z5038 u117 117)⟩,⟨⟨(R Z593 u92 92),Z7197,(R Z593 u92 92),(R Z593 u92 92)⟩,Z2295,Z4271,(R Z5340 u100 100)⟩,⟨(R u114 Z908 114),(R u126 (R u114 Z2809 114) 126),(R Z4746 u115 115),(R Z5456 u91 91)⟩,⟨(R u28 Z1347 28),Z3500,Z4856,(R (R Z5677 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6890,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1951,Z3854,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨Z680,Z7365,Z680,Z680⟩,(R u126 Z2391 126),(R (R Z4403 u93 93) u115 115),(R Z5360 u100 100)⟩,⟨Z1032,(R Z2899 u64 64),Z4788,(R Z5485 u91 91)⟩,⟨(R u62 Z1510 62),Z3586,(R Z4895 u115 115),(R (R Z5756 u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5780 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u62 Z1519 62),Z3596,Z4927⟩,⟨⟨(R u65 Z415 65),Z6898,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1963,Z3874,(R Z5228 u93 93)⟩,⟨⟨Z693,(R Z7410 u119 119),Z693,Z693⟩,(R u63 Z2404 63),(R Z4435 u107 107),(R Z5368 u115 115)⟩,⟨Z1076,(R (R Z2930 u116 116) u128 128),(R Z4794 u115 115),(R (R Z5509 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6677,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1640,Z3677,(R Z4948 u117 117)⟩,⟨⟨Z492,Z7006,Z492,Z492⟩,Z2048,(R Z3995 u93 93),(R Z5277 u107 107)⟩,⟨⟨(R u79 Z754 79),(R (R Z7616 u99 99) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u116 116) u122 122),(R Z4555 u107 107),Z5394⟩,⟨(R u7 Z1145 7),Z3318,(R (R Z4817 u93 93) u107 107),(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨Z141,Z6788,Z141,Z141⟩,Z1773,Z3756,Z5005⟩,⟨⟨Z557,(R Z7094 u119 119),Z557,Z557⟩,(R u108 Z2177 108),(R Z4195 u91 91),(R Z5319 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z7806 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2740 u61 61),(R (R Z4695 u115 115) u117 117),(R (R Z5434 u91 91) u107 107)⟩,⟨Z1288,Z3428,(R (R Z4840 u100 100) u107 107),Z5629⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6869,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R Z1842 u44 44),Z3809,Z5195⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z7262,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R Z2320 u46 46) u61 61),Z4303,Z5345⟩,⟨Z943,(R u126 Z2818 126),(R Z4772 u100 100),(R Z5466 u91 91)⟩,⟨(R u28 Z1400 28),Z3527,(R Z4868 u107 107),(R (R Z5702 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5793 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u63 Z1557 63),Z3633,(R Z4932 u115 115)⟩,⟨⟨Z452,Z6911,Z452,Z452⟩,(R u7 Z1984 7),Z3878,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R Z703 u94 94),(R Z7471 u99 99),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2454,(R Z4455 u117 117),Z5374⟩,⟨Z1100,(R u57 Z2947 57),(R Z4800 u91 91),(R (R Z5516 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6733,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3712,(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R Z515 u15 15),Z7024,(R Z515 u15 15),(R Z515 u15 15)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z4015 u107 107),(R Z5282 u107 107)⟩,⟨⟨Z774,(R (R Z7716 u99 99) u116 116),Z774,Z774⟩,Z2617,(R Z4591 u107 107),(R (R Z5408 u115 115) u117 117)⟩,⟨Z1151,Z3353,(R (R Z4822 u93 93) u117 117),(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6853,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1819,Z3762,(R Z5016 u115 115)⟩,⟨⟨(R u108 Z576 108),(R Z7155 u99 99),(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R Z2212 u44 44) u59 59),Z4211,(R Z5324 u91 91)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z7824 u99 99),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z2772,Z4735,(R Z5440 u91 91)⟩,⟨Z1313,Z3456,(R Z4846 u100 100),(R Z5644 u115 115)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z6881 u116 116),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3829,(R Z5199 u107 107)⟩,⟨⟨Z657,Z7295,Z657,Z657⟩,(R (R Z2347 u105 105) u125 125),(R (R Z4355 u91 91) u117 117),(R Z5352 u100 100)⟩,⟨(R u84 Z1002 84),(R u63 Z2836 63),Z4776,(R (R Z5473 u91 91) u107 107)⟩,⟨(R Z1469 u61 61),Z3542,Z4876,(R Z5722 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5808 u107 107) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),Z3649,Z4939⟩,⟨⟨Z467,Z6926,Z467,Z467⟩,(R u7 Z1996 7),Z3882,(R Z5255 u100 100)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z7547 u99 99),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4487 u100 100),Z5379⟩,⟨Z1118,(R u62 Z3192 62),(R (R Z4804 u91 91) u107 107),(R Z5535 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6757 u99 99),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1723,Z3718,(R (R Z4961 u91 91) u115 115)⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),Z7045,(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,(R u57 Z2086 57),Z4059,(R (R Z5303 u115 115) u117 117)⟩,⟨⟨(R u79 Z787 79),(R (R Z7781 u99 99) u119 119),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2632,Z4623,(R (R Z5421 u91 91) u93 93)⟩,⟨(R Z1207 u20 20),Z3382,(R Z4829 u107 107),(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6857,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1825,Z3787,(R Z5026 u107 107)⟩,⟨⟨(R u108 Z585 108),(R (R Z7172 u116 116) u119 119),(R u108 Z585 108),(R u108 Z585 108)⟩,(R u124 (R u108 Z2284 108) 124),(R Z4259 u93 93),(R (R Z5331 u93 93) u107 107)⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R Z7835 u116 116),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R u62 Z2786 62),(R Z4742 u107 107),(R (R Z5447 u91 91) u100 100)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3472,Z4852,(R (R Z5672 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6887,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1948 u46 46),Z3835,(R Z5209 u91 91)⟩,⟨⟨(R Z677 u46 46),(R Z7342 u119 119),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u126 Z2384 126),(R Z4383 u93 93),(R Z5356 u100 100)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2885,(R Z4785 u93 93),(R (R Z5478 u91 91) u107 107)⟩,⟨(R u62 Z1504 62),Z3550,(R Z4884 u115 115),Z5735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5844 u115 115),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u28 Z1612 28),Z3671,(R Z4943 u107 107)⟩,⟨⟨Z487,Z6973,Z487,Z487⟩,Z2041,Z3886,(R Z5268 u107 107)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z7598 u99 99),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R Z2504 u128 128),Z4523,(R (R Z5386 u107 107) u117 117)⟩,⟨(R Z1128 u94 94),(R u63 Z3231 63),(R (R Z4809 u91 91) u117 117),(R (R (R Z5554 u93 93) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6774,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1756,Z3735,Z4983⟩,⟨⟨(R u28 Z549 28),(R Z7052 u119 119),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z2159 u44 44) u46 46),Z4079,(R (R Z5315 u91 91) u100 100)⟩,⟨⟨Z800,(R Z7798 u99 99),Z800,Z800⟩,(R (R (R Z2688 u20 20) u50 50) u60 60),Z4639,(R (R Z5428 u91 91) u93 93)⟩,⟨(R (R Z1232 u72 72) u87 87),Z3422,(R Z4834 u117 117),(R Z5622 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z6863 u99 99),Z267,Z267⟩,Z1834,Z3801,Z5039⟩,⟨⟨Z599,(R Z7201 u119 119),Z599,Z599⟩,Z2310,Z4275,Z5341⟩,⟨(R u114 Z910 114),(R u126 Z2812 126),Z4748,(R Z5457 u91 91)⟩,⟨(R u28 Z1349 28),Z3501,(R Z4859 u107 107),(R Z5680 u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6892,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1954,Z3861,(R Z5214 u91 91)⟩,⟨⟨Z683,Z7372,Z683,Z683⟩,(R u126 Z2393 126),(R (R Z4407 u93 93) u117 117),Z5363⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z2900 u64 64),Z4789,(R (R Z5489 u91 91) u115 115)⟩,⟨(R u62 Z1513 62),Z3589,Z4921,(R Z5758 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14376 ok14376)
