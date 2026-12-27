import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s27037 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633913981795782049820) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 9371972912422530613306) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 6494001601647080685604) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 3288473613) (lf 7896161319033439420456) (lf 3288473613) (lf 3288473613)) (node (lf 450601) (lf 1053958869091172436) (lf 450601) (lf 450601)) (lf 1585320401323098144) (lf 3359103)) (node (node (lf 120409073868947) (lf 6863008549512073887796) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 855760903269236748) (lf 125908377247941) (lf 125908377247941)) (lf 130857655943338) (lf 116560312827956)) (node (node (lf 125905424130211) (lf 9371783759039157452854) (lf 125905424130211) (lf 125905424130211)) (node (lf 1843407) (lf 7969669061156398088212) (lf 1843407) (lf 1843407)) (lf 8121147481) (lf 125359358771296))) (node (node (node (lf 9463472261) (lf 8634031075386093895708) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 954875279242330188) (lf 3288719403) (lf 3288719403)) (node (lf 122610245066907) (lf 8191327239711350259754) (lf 122610245066907) (lf 122610245066907)) (lf 3473755)) (node (node (lf 10134659219) (lf 8412724196293774934056) (lf 10134659219) (lf 10134659219)) (node (lf 1532061) (lf 8855491115348650704982) (lf 1532061) (lf 1532061)) (lf 15772442787) (lf 1080983766396960858)) (node (node (lf 88521223397525) (lf 7822338320538517733428) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277897) (lf 7969660047360073564168) (lf 13356277897) (lf 13356277897)) (lf 140203773485263) (lf 125356540198966)) (node (node (lf 88858040197222780681601030) (lf 8265105215404137693238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430150867) (lf 7969876226739257507860) (lf 14430150867) (lf 14430150867)) (lf 17114710238) (lf 15704457322))) (node (node (node (lf 1368199) (lf 1008892086491807772) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 9371954907919625748556) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 972881980096708670) (lf 1826911) (lf 1826911)) (lf 3408231)) (node (node (lf 117108525670533) (lf 7896017206044386557996) (lf 117108525670533) (lf 117108525670533)) (node (lf 139650796044446) (lf 9371999951612480929882) (lf 139650796044446) (lf 139650796044446)) (lf 108203214782563847118798886) (lf 10469965852)) (node (node (lf 12819095703) (lf 9371900851529957670964) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 7969786148149640167432) (lf 129207314784459) (lf 129207314784459)) (lf 958563) (lf 116561923440716)) (node (node (lf 2751782921) (lf 9371972910223507357750) (lf 2751782921) (lf 2751782921)) (node (lf 102762974726248130400518164) (lf 6493974574551758274586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3195157) (lf 8043555121041219354652))) (node (node (node (lf 80999653353768227677749252) (lf 7822194198753371848744) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170917) (lf 8486484175180238897236) (lf 12148170917) (lf 12148170917)) (lf 140202699612375) (lf 3252619)) (node (node (lf 819742003734659206) (lf 8486457131592242069548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 9371999957110039068772) (lf 15235375299) (lf 15235375299)) (lf 66527500754985) (lf 139649252048936)) (node (node (lf 11476967587) (lf 8855473082258443518004) (lf 11476967587) (lf 11476967587)) (node (lf 13758931085) (lf 7010483400919983849484) (lf 13758931085) (lf 13758931085)) (lf 1728691) (lf 14228062292)) (node (node (lf 97318121808009) (lf 954865383637680186) (lf 97318121808009) (lf 97318121808009)) (node (lf 103367511432038939215151126) (lf 6494001599448057430048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375405) (lf 6863008536317934354460)))) (node (node (node (node (lf 1204357) (lf 8043699236229295472668) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 9371981919621785370682) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384981) (lf 765702103586127908) (lf 14564384981) (lf 14564384981)) (lf 3440973)) (node (node (lf 10805715085) (lf 8634031081983163662376) (lf 10805715085) (lf 10805715085)) (node (lf 991273) (lf 1144030862041350228) (lf 991273) (lf 991273)) (lf 1859683) (lf 3473791)) (node (node (lf 981886983818403986) (lf 8264961099116549947444) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630279) (lf 972865488697360416) (lf 1630279) (lf 1630279)) (lf 62129856929895) (lf 125356405981236)) (node (node (lf 125905692598437) (lf 8486421108292781178934) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679505) (lf 7969687075554907602964) (lf 1679505) (lf 1679505)) (lf 1007723) (lf 15033368672))) (node (node (node (lf 10000375941) (lf 8486466129995403804700) (lf 10000375941) (lf 10000375941)) (node (lf 3288703017) (lf 8265123241897275113548) (lf 3288703017) (lf 3288703017)) (node (lf 120410617757850) (lf 8191210149419573297200) (lf 120410617757850) (lf 120410617757850)) (lf 3375457)) (node (node (lf 10403111059) (lf 9371954888128416448552) (lf 10403111059) (lf 10403111059)) (node (lf 102266662387868) (lf 8412724223781565628506) (lf 102266662387868) (lf 102266662387868)) (lf 13134604255219359170596) (lf 94568469331996)) (node (node (lf 4228128799) (lf 8486421107193269551156) (lf 4228128799) (lf 4228128799)) (node (lf 1777861) (lf 6493974564656153624584) (lf 1777861) (lf 1777861)) (lf 1144046262788374734) (lf 12214796342)) (node (node (lf 127005875298467) (lf 8486484158687564480566) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698602707) (lf 972858890352525332) (lf 14698602707) (lf 14698602707)) (lf 3195139) (lf 7527028272577902870556))) (node (node (node (lf 1188972292462395396) (lf 8855464061865049227292) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12148170915) (lf 8634112166567665778764) (lf 12148170915) (lf 12148170915)) (lf 69825498701911) (lf 3391851)) (node (node (lf 954848892909928580) (lf 810742498980167724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 401441) (lf 9371972933313251541088) (lf 401441) (lf 401441)) (lf 127008828350631) (lf 100066832859176)) (node (node (lf 1318945) (lf 963869284357554228) (lf 1318945) (lf 1318945)) (node (lf 1053955576194228418) (lf 972852293282758664) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 974947) (lf 125358016593996)) (node (node (lf 26940786647049) (lf 1144014369366933558) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761551708356) (lf 720660609754202138) (lf 118761551708356) (lf 118761551708356)) (lf 3277079) (lf 9371720694350722990108))) (node (node (node (lf 918820095555379332) (lf 7822230227550390878248) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 99517749035156) (lf 8412724220483030745172) (lf 99517749035156) (lf 99517749035156)) (lf 140202699579599) (lf 3449251)) (node (node (lf 1269787) (lf 9371900847131911159852) (lf 1269787) (lf 1269787)) (node (lf 11953868503918561476612) (lf 8855491124144743727206) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66528037642281) (lf 116559775957036)) (node (node (lf 12013854883) (lf 9371999930721760002100) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 7969732107153134878732) (lf 1695947) (lf 1695947)) (lf 958549) (lf 125358687682646)) (node (node (lf 96768366002312) (lf 963872582892437562) (lf 96768366002312) (lf 96768366002312)) (node (lf 122610110881943) (lf 7231916398394055458848) (lf 122610110881943) (lf 122610110881943)) (lf 3424565) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335443) (lf 8633995046589074866204) (lf 1335443) (lf 1335443)) (node (lf 1351106279510409228) (lf 1080966173204283450) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1794139) (lf 7969849213937586257956) (lf 1794139) (lf 1794139)) (lf 3391829)) (node (node (lf 1187977) (lf 8265105207707556298792) (lf 1187977) (lf 1187977)) (node (lf 11585104751532957909018) (lf 8486511197877514797142) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15504023779) (lf 12080701492)) (node (node (lf 18143888236557) (lf 819754096281436212) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 972874284387729456) (lf 15503777987) (lf 15503777987)) (lf 132507192090855) (lf 12080578612)) (node (node (lf 125906229502117) (lf 8265096208204882935862) (lf 125906229502117) (lf 125906229502117)) (node (lf 1843345) (lf 7305631310497920057364) (lf 1843345) (lf 1843345)) (lf 208915397509212) (lf 131956697071716))) (node (node (node (lf 13221666949) (lf 8634058096983858167836) (lf 13221666949) (lf 13221666949)) (node (lf 91882494582086001678942224) (lf 8855419052257054507084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241869901) (lf 8191327243009885143088) (lf 6241869901) (lf 6241869901)) (lf 3514795)) (node (node (lf 14161240211) (lf 8855473075661373751336) (lf 14161240211) (lf 14161240211)) (node (lf 8523341879) (lf 9371954915616207143002) (lf 8523341879) (lf 8523341879)) (lf 15369781444) (lf 112160655638556)) (node (node (lf 4228112407) (lf 9371864822732938641460) (lf 4228112407) (lf 4228112407)) (node (lf 118760544960648) (lf 6493992579054663139336) (lf 118760544960648) (lf 118760544960648)) (lf 62129856913457) (lf 119859250413626)) (node (node (lf 1384489) (lf 8486511180285328752694) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 7969687076654419230742) (lf 14698569875) (lf 14698569875)) (lf 3178761) (lf 8264898035527627112476))) (node (node (node (lf 756683911430455428) (lf 8855473069064303984668) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282388627) (lf 1053954471044661324) (lf 12282388627) (lf 12282388627)) (lf 140202833862875) (lf 3285391)) (node (node (lf 954862087519248516) (lf 7822257251347178405932) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13356277955) (lf 1053965466160939104) (lf 13356277955) (lf 13356277955)) (lf 127008761233574) (lf 117659019165736)) (node (node (lf 123705863938193) (lf 8855419039062914973748) (lf 123705863938193) (lf 123705863938193)) (node (lf 51132458688581) (lf 7969660049559096819724) (lf 51132458688581) (lf 51132458688581)) (lf 1007699) (lf 139651667968076)) (node (node (lf 57727112224777) (lf 8486421110491804434490) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761551593620) (lf 8191147086930162090010) (lf 118761551593620) (lf 118761551593620)) (lf 3391773) (lf 7822230220953321111580))) (node (node (node (lf 81605370723245044590002182) (lf 7896044225443127574568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 1008922872817385556) (lf 100617327796375) (lf 100617327796375)) (lf 9371954918371161194654) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 1026915281094344748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 9372026979807314968678) (lf 117111747289283) (lf 117111747289283)) (lf 13355992209000575549514) (lf 125355869110316)) (node (node (lf 8338730055520019054755) (lf 7527109351664846848054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198023) (lf 7969786150348663422988) (lf 13893198023) (lf 13893198023)) (lf 8121147479) (lf 14362280022)) (node (node (lf 90067113590792198824411146) (lf 981886981401952314) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122609976533143) (lf 792721502327144480) (lf 122609976533143) (lf 122609976533143)) (lf 3359035) (lf 8855256896282189807644)))) (node (node (node (node (lf 872488965) (lf 8043735265026314502172) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 8412670172889455689804) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608357357961290) (lf 7969786166841337839658) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424599)) (node (node (lf 1204243) (lf 963862687287787560) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 8855464093750886432854) (lf 105015911211163) (lf 105015911211163)) (lf 15772475619) (lf 16107233392)) (node (node (lf 10478164982626875818004) (lf 8486340042399976734772) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023044291) (lf 1071978764957499486) (lf 127008023044291) (lf 127008023044291)) (lf 132507192058063) (lf 116560447045686)) (node (node (lf 8412490009117514285188) (lf 8855392018564662329398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728595) (lf 7969759133148945661972) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086) (lf 131956831289446))) (node (node (node (lf 188423) (lf 8412724189696705167388) (lf 188423) (lf 188423)) (node (lf 97318323159184) (lf 8486511192379956658252) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510321693) (lf 7969885257028256448574) (lf 6510321693) (lf 6510321693)) (lf 3457381)) (node (node (lf 46732801187861) (lf 1080956277599633448) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866527) (lf 1035947769116541018) (lf 140200551866527) (lf 140200551866527)) (lf 15369535652) (lf 125354795368476)) (node (node (lf 14966595743) (lf 8486457135990288580660) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 6494001586253917896712) (lf 120410416455883) (lf 120410416455883)) (lf 202317723664432) (lf 128655343566906)) (node (node (lf 57727112241189) (lf 8486529194683838267446) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 8191327228716233981974) (lf 48933972254741) (lf 48933972254741)) (lf 3293449) (lf 6715389547731715719196))) (node (node (node (lf 614411) (lf 1053928082765594652) (lf 614411) (lf 614411)) (node (lf 3557187621) (lf 8855401042256591503444) (lf 3557187621) (lf 3557187621)) (lf 123710025162911) (lf 3457393)) (node (node (lf 10256777044238822162438) (lf 9371783753541599313964) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (lf 66527500755045) (lf 126455112319016)) (node (node (lf 123156108116112) (lf 9371954894725486215220) (lf 123156108116112) (lf 123156108116112)) (node (lf 12249052438445024641036) (lf 7453178237092054122508) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 679987) (lf 125358553464916)) (node (node (lf 7046766601) (lf 8043735281518988918842) (lf 7046766601) (lf 7046766601)) (node (lf 52232775720983) (lf 972862188887408666) (lf 52232775720983) (lf 52232775720983)) (lf 3309863) (lf 8486313007608072929308))) (node (node (node (lf 1695879) (lf 7822338313941447966760) (lf 1695879) (lf 1695879)) (node (lf 100617260679318) (lf 8855473099850629562452) (lf 100617260679318) (lf 100617260679318)) (lf 53332690018337) (lf 3441021)) (node (node (lf 120409073885339) (lf 9371981911925203976236) (lf 120409073885339) (lf 120409073885339)) (node (lf 13758931077) (lf 1144042956669255786) (lf 13758931077) (lf 13758931077)) (lf 131407411962027) (lf 139649520484396)) (node (node (lf 55528357404677) (lf 8412553067204515938358) (lf 55528357404677) (lf 55528357404677)) (node (lf 16040714439) (lf 855760901994168332) (lf 16040714439) (lf 16040714439)) (lf 8523800631) (lf 126458467762266)) (node (node (lf 128654404575394) (lf 8486529196882861523002) (lf 128654404575394) (lf 128654404575394)) (node (lf 999917878962077846) (lf 8781505950983259668512) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522875) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 286725) (lf 837755300651417628) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 8634112156672061128762) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769431) (lf 7969741127546529169444) (lf 66526963769431) (lf 66526963769431)) (lf 3227973)) (node (node (lf 2214731785) (lf 8043735271623384268840) (lf 2214731785) (lf 2214731785)) (node (lf 991287) (lf 9371999948313946046548) (lf 991287) (lf 991287)) (lf 15101321433) (lf 3383707)) (node (node (lf 837756402579759250) (lf 7527091336166825705524) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111747289221) (lf 882782501033508876) (lf 117111747289221) (lf 117111747289221)) (lf 129207784521898) (lf 117659824472116)) (node (node (lf 125905692565667) (lf 7822338321638029361206) (lf 125905692565667) (lf 125905692565667)) (node (lf 1974479) (lf 6125012668180596998164) (lf 1974479) (lf 1974479)) (lf 8121032793) (lf 126458870415456))) (node (node (node (lf 10000343173) (lf 8855392004271011168284) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 9371900864724097204300) (lf 3288719399) (lf 3288719399)) (node (lf 122060489244874) (lf 972870984980430890) (lf 122060489244874) (lf 122060489244874)) (lf 3490139)) (node (node (lf 10403094675) (lf 8486511172588747358248) (lf 10403094675) (lf 10403094675)) (node (lf 1482925) (lf 1053959968602800214) (lf 1482925) (lf 1482925)) (lf 8634112179769926238370) (lf 1080990363466727526)) (node (node (lf 720662262378037388) (lf 8043699249423435006004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777863) (lf 5903651732698609958920) (lf 1777863) (lf 1777863)) (lf 140203773452495) (lf 126456051843126)) (node (node (lf 100616656707747) (lf 8486466144289054965814) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698586323) (lf 7969885233938512265236) (lf 14698586323) (lf 14698586323)) (lf 17114710206) (lf 16107110512))) (node (node (node (lf 1630343) (lf 9371954881531346681884) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 8486529206778466173004) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 8191327257303536304202) (lf 53332690034775) (lf 53332690034775)) (lf 3457383)) (node (node (lf 117110136348821) (lf 8412526040109193527340) (lf 117110136348821) (lf 117110136348821)) (node (lf 516145) (lf 1080983765390327898) (lf 516145) (lf 516145)) (lf 108203214755541699262988326) (lf 139648446742556)) (node (node (lf 14966579351) (lf 8265105214304626065460) (lf 14966579351) (lf 14966579351)) (node (lf 129207314800843) (lf 792708308187611144) (lf 129207314800843) (lf 129207314800843)) (lf 958547) (lf 117661435084876)) (node (node (lf 7046766631) (lf 8855473083357955145782) (lf 7046766631) (lf 7046766631)) (node (lf 119311307530437) (lf 7010483408616565243930) (lf 119311307530437) (lf 119311307530437)) (lf 3227925) (lf 8412490002516081475612))) (node (node (node (lf 81000834017446539126980612) (lf 7895981175048344272936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170901) (lf 8855419056655101018196) (lf 12148170901) (lf 12148170901)) (lf 122610245099679) (lf 3375481)) (node (node (lf 963857191810515078) (lf 8634031084182186917932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8338874188302428700867) (lf 1080989262948466788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642341) (lf 98967589650476)) (node (node (lf 12013838499) (lf 1035926878395613236) (lf 12013838499) (lf 12013838499)) (node (lf 112713499443340) (lf 7305631306099873546252) (lf 112713499443340) (lf 112713499443340)) (lf 15168323762) (lf 139652204838996)) (node (node (lf 792726454291169416) (lf 9371900854828492554298) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 103367511432038389123694614) (lf 747685506053357600) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3457325) (lf 7527091322972686172188)))) (node (node (node (node (lf 1335429) (lf 8265060165114212745244) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 8855491099955487916090) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101272279) (lf 7231916400593078714404) (lf 15101272279) (lf 15101272279)) (lf 3457357)) (node (node (lf 11879456909) (lf 8855392010868080934952) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 8486484176279750525014) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 3506559)) (node (node (lf 981886983952621714) (lf 8412535051706494795828) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12027736546106338197510) (lf 87968782811168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826572574827) (lf 126455917625396)) (node (node (lf 99517145063557) (lf 8633995060882726027318) (lf 99517145063557) (lf 99517145063557)) (node (lf 16175079629) (lf 6125039689778361270292) (lf 16175079629) (lf 16175079629)) (lf 1007707) (lf 139653010145376))) (node (node (node (lf 11074117765) (lf 8634040082585348653084) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672361) (lf 8412697194487219961932) (lf 62125695672361) (lf 62125695672361)) (node (lf 999919527894007962) (lf 855780693203468336) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408225)) (node (node (lf 12013723795) (lf 8486529186987256873000) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8486511200076538052698) (lf 1564735) (lf 1564735)) (lf 13134604253569890156580) (lf 98966515908636)) (node (node (lf 2080595991) (lf 8633995059783214399540) (lf 2080595991) (lf 2080595991)) (node (lf 1613961) (lf 720650714149552136) (lf 1613961) (lf 1613961)) (lf 1144046262788341966) (lf 139650191573046)) (node (node (lf 1035920284480454790) (lf 8855419040162426601526) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 8781623037976501747732) (lf 14430134467) (lf 14430134467)) (lf 3260675) (lf 7822176177757792567324))) (node (node (node (lf 1188972292932182022) (lf 1026906485001322524) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12148170899) (lf 8855473095452583051340) (lf 12148170899) (lf 12148170899)) (lf 69825364451415) (lf 3441003)) (node (node (lf 954862087519248530) (lf 7822239236948668891180) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 175926021586976) (lf 8855473106447699329120) (lf 175926021586976) (lf 175926021586976)) (lf 131407143297191) (lf 102265856147496)) (node (node (lf 2214830097) (lf 8265123228703135580212) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398221003) (lf 6124985642184786214924) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 974931) (lf 126457528238156)) (node (node (lf 57727649128485) (lf 7822338323837052616762) (lf 57727649128485) (lf 57727649128485)) (node (lf 118761551708308) (lf 6494019610548032061466) (lf 118761551708308) (lf 118761551708308)) (lf 3293463) (lf 6715425576528734748700))) (node (node (node (lf 918828891648401540) (lf 8486313014205142695976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 8486511196778003169364) (lf 1499191) (lf 1499191)) (lf 140202699579551) (lf 3473785)) (node (node (lf 32437673631771) (lf 963864886311043116) (lf 32437673631771) (lf 32437673631771)) (node (lf 13758931139) (lf 1053968764695822438) (lf 13758931139) (lf 13758931139)) (lf 13282160193960349040680) (lf 117659287601196)) (node (node (lf 15235080355) (lf 1080962874669400116) (lf 15235080355) (lf 15235080355)) (node (lf 1695943) (lf 738667311682322444) (lf 1695943) (lf 1695943)) (lf 958517) (lf 126458199326806)) (node (node (lf 96768365985928) (lf 8265123232001670463546) (lf 96768365985928) (lf 96768365985928)) (node (lf 119311441649815) (lf 7453277327278972731424) (lf 119311441649815) (lf 119311441649815)) (lf 3473717) (lf 8412535038512355262492)))) (node (node (node (node (lf 1597587) (lf 8855355975473992138780) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1144016568390189114) (lf 97318390292645) (lf 97318390292645)) (node (lf 52233044189211) (lf 7969786164642314584102) (lf 52233044189211) (lf 52233044189211)) (lf 3424597)) (node (node (lf 11879587985) (lf 8486466136592473571368) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957843482) (lf 8855446079352376918102) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15772459235) (lf 12214919222)) (node (node (lf 15944730714125) (lf 9371765743541136310324) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101703) (lf 96765278486576) (lf 14430101703) (lf 14430101703)) (lf 140203907735787) (lf 139650057355316)) (node (node (lf 125905692565637) (lf 8412670160794827784246) (lf 125905692565637) (lf 125905692565637)) (node (lf 1974417) (lf 7969714097152671875092) (lf 1974417) (lf 1974417)) (lf 2089087) (lf 15301804132))) (node (node (node (lf 13221798021) (lf 8855419025868775440412) (lf 13221798021) (lf 13221798021)) (node (lf 97318390276241) (lf 981896877006602316) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869853) (lf 972874283515314224) (lf 6241869853) (lf 6241869853)) (lf 3375461)) (node (node (lf 7748434236364146507923) (lf 1035920281325846568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1026940569861783642) (lf 69823216705591) (lf 69823216705591)) (lf 15369781412) (lf 116558702215196)) (node (node (lf 10805829787) (lf 7896161325630509187124) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 7231862342004387381256) (lf 1663051) (lf 1663051)) (lf 202317723713640) (lf 123157785346106)) (node (node (lf 26940786663461) (lf 8634085132875273601078) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043744303020015894674) (lf 7010483406417541988374) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529) (lf 8412471988117571960860))) (node (node (node (lf 106507) (lf 1035913684256079900) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 1080976068808933452) (lf 12550824099) (lf 12550824099)) (lf 123710025195679) (lf 3375473)) (node (node (lf 1237015) (lf 8412553061706957799468) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1080987063925211232) (lf 13624713411) (lf 13624713411)) (lf 130857387475110) (lf 119858042454056)) (node (node (lf 88521290514576) (lf 981883682867068980) (lf 88521290514576) (lf 88521290514576)) (node (lf 42336231399437) (lf 6125012663782550487052) (lf 42336231399437) (lf 42336231399437)) (lf 1007667) (lf 117661971955796)) (node (node (lf 3288670217) (lf 8633995063081749282874) (lf 3288670217) (lf 3288670217)) (node (lf 1761367) (lf 7969849208440028119066) (lf 1761367) (lf 1761367)) (lf 3490077) (lf 8043591149838238384156))) (node (node (node (lf 1302673) (lf 8412553059507934543912) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 9371954912317672259668) (lf 105015642742935) (lf 105015642742935)) (lf 9371954918371161129118) (lf 3375485)) (node (node (lf 87421711769747) (lf 9371972904725949218860) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 1144040757646000230) (lf 125908377182403) (lf 125908377182403)) (lf 13355992209000575549482) (lf 126455380754476)) (node (node (lf 1351717) (lf 7822257256844736544822) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 792710507210866700) (lf 14966972619) (lf 14966972619)) (lf 8121147447) (lf 139652339056726)) (node (node (lf 90068884478223274941366282) (lf 9371927876426256826426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917878962176198) (lf 7969849211738563002400) (lf 999917878962176198) (lf 999917878962176198)) (lf 3391803) (lf 819740902141902876)))) (node (node (node (node (lf 1409359877) (lf 8265096193911231774748) (lf 1409359877) (lf 1409359877)) (node (lf 11879686285) (lf 8486457149184428113996) (lf 11879686285) (lf 11879686285)) (node (lf 104576584825608357357961242) (lf 792726999885283370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490135)) (node (node (lf 1543675923) (lf 8265123222106065813544) (lf 1543675923) (lf 1543675923)) (node (lf 855786745484361882) (lf 8855473100950141190230) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007363) (lf 1106040)) (node (node (lf 10478164982626875817996) (lf 8633913994989921583156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 6051162634893771505672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735759) (lf 117659958689846)) (node (node (lf 8412526037914533249156) (lf 954863184614424630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839167571) (lf 7969786154746709934100) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902398014) (lf 15436021862))) (node (node (node (lf 581639) (lf 8486511165991677591580) (lf 581639) (lf 581639)) (node (lf 131953275011240) (lf 8634085144969901506636) (lf 131953275011240) (lf 131953275011240)) (node (lf 6241820749) (lf 8191246185913173721150) (lf 6241820749) (lf 6241820749)) (lf 3506533)) (node (node (lf 10182836931262867980292) (lf 9372026945722454507560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200551833759) (lf 9371981937213971415130) (lf 140200551833759) (lf 140200551833759)) (lf 1892455) (lf 126454307012636)) (node (node (lf 10671579287) (lf 8634031088580233429044) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 7969741112153366380552) (lf 129206509478091) (lf 129206509478091)) (lf 16175194289) (lf 131953878499386)) (node (node (lf 3288670247) (lf 8634103147273783115830) (lf 3288670247) (lf 3288670247)) (node (lf 102762974726248130400632900) (lf 8781623039076013375510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3244301) (lf 6862963500321660567580))) (node (node (node (lf 1155085) (lf 9371999917527620468764) (lf 1155085) (lf 1155085)) (node (lf 3557187605) (lf 963886876543598676) (lf 3557187605) (lf 3557187605)) (lf 140202833862863) (lf 3482023)) (node (node (lf 100615985488019) (lf 8043699245025388494892) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161600707) (lf 1035953266674679908) (lf 14161600707) (lf 14161600707)) (lf 57731273498665) (lf 128654135607336)) (node (node (lf 2885984291) (lf 8634103146174271488052) (lf 2885984291) (lf 2885984291)) (node (lf 1495245658989821964) (lf 7969687071156861091852) (lf 1495245658989821964) (lf 1495245658989821964)) (lf 111830139851395718072385586) (lf 126458065109076)) (node (node (lf 97318121824421) (lf 8265096210403906191418) (lf 97318121824421) (lf 97318121824421)) (node (lf 48934106488855) (lf 8781623041275036631066) (lf 48934106488855) (lf 48934106488855)) (lf 3195179) (lf 8633886960198017777692))) (node (node (node (lf 1695903) (lf 7896125290236420390952) (lf 1695903) (lf 1695903)) (node (lf 104465886920854) (lf 1035944470581657684) (lf 104465886920854) (lf 104465886920854)) (lf 1585320401457348696) (lf 3473789)) (node (node (lf 102815008776339) (lf 1053936878858616876) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369674949) (lf 1144046255204139120) (lf 15369674949) (lf 15369674949)) (lf 131407411765419) (lf 100067638165556)) (node (node (lf 88253503491431971867082756) (lf 8486340043499488362550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040845519) (lf 8191327223218675843084) (lf 16040845519) (lf 16040845519)) (lf 7986798679) (lf 131956025983066)) (node (node (lf 128655344107691) (lf 8634103149472806371386) (lf 128655344107691) (lf 128655344107691)) (node (lf 999917328870719638) (lf 8191327234213792120864) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375425) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 286739) (lf 9371783744745506291740) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 8855473085556978401338) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 747687705076613156) (lf 66526963769429) (lf 66526963769429)) (lf 3162439)) (node (node (lf 3288604689) (lf 8265096200508301541416) (lf 3288604689) (lf 3288604689)) (node (lf 434217) (lf 1080980466855444564) (lf 434217) (lf 434217)) (lf 15101321377) (lf 3408255)) (node (node (lf 981871590655615122) (lf 7822239241346715402292) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125908377182341) (lf 76974069186572) (lf 125908377182341) (lf 125908377182341)) (lf 1071985919098699946) (lf 119858847760436)) (node (node (lf 125906229436579) (lf 8265060179407863906358) (lf 125906229436579) (lf 125906229436579)) (node (lf 1843405) (lf 7010456383720266088468) (lf 1843405) (lf 1843405)) (lf 13872496543863466164312) (lf 128657893703776))) (node (node (node (lf 11074084997) (lf 954848890963263516) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8486466156383682871372) (lf 7449468971) (lf 7449468971)) (node (lf 122060489244826) (lf 8781623050071129653290) (lf 122060489244826) (lf 122060489244826)) (lf 3539291)) (node (node (lf 12013707411) (lf 8855446054063609479208) (lf 12013707411) (lf 12013707411)) (node (lf 1482909) (lf 9372026971011221946454) (lf 1482909) (lf 1482909)) (lf 1876069) (lf 1080992562489983082)) (node (node (lf 2214846491) (lf 8265060178308352278580) (lf 2214846491) (lf 2214846491)) (node (lf 1630345) (lf 7969687068957837836296) (lf 1630345) (lf 1630345)) (lf 1144046262788374758) (lf 128655075131446)) (node (node (lf 127004935774371) (lf 8855401025763917086774) (lf 127004935774371) (lf 127004935774371)) (node (lf 14295916739) (lf 7969903248337021779988) (lf 14295916739) (lf 14295916739)) (lf 17114579134) (lf 139654083887216))) (node (node (node (lf 9740061023700435124228) (lf 8486529180390187106332) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282405043) (lf 8855464088253328293964) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034767) (lf 8781623067663315697738) (lf 53332690034767) (lf 53332690034767)) (lf 3178857)) (node (node (lf 117110136283269) (lf 8486313016404165951532) (lf 117110136283269) (lf 117110136283269)) (node (lf 516129) (lf 1144034160576233562) (lf 516129) (lf 516129)) (lf 131407143526599) (lf 94569274638376)) (node (node (lf 14966841503) (lf 8486466143189543338036) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 8191210127429340741640) (lf 129207314768067) (lf 129207314768067)) (lf 958515) (lf 119860458373196)) (node (node (lf 57727112241161) (lf 1035927977907241014) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530389) (lf 7305631313796454940698) (lf 119311307530389) (lf 119311307530389)) (lf 3162391) (lf 8633850931400998748188))) (node (node (node (lf 95118293049477) (lf 774711502937882664) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 981901275053113428) (lf 99517816152213) (lf 99517816152213)) (lf 140202699612367) (lf 3408249)) (node (node (lf 963870385950048390) (lf 8855392013067104190508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 9372026978707803340900) (lf 1613893) (lf 1613893)) (lf 62129454227497) (lf 100067101294636)) (node (node (lf 15235063971) (lf 9371981916323250487348) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 7969714092754625363980) (lf 5302214727) (lf 5302214727)) (lf 991349) (lf 119861129461846)) (node (node (lf 96768366002340) (lf 8265105217603160948794) (lf 96768366002340) (lf 96768366002340)) (node (lf 119311441748167) (lf 7010528447911373914144) (lf 119311441748167) (lf 119311441748167)) (lf 3522861) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597573) (lf 8412634117704157593628) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 1053944575440011322) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101272277) (lf 7969786163542802956324) (lf 15101272277) (lf 15101272277)) (lf 3490125)) (node (node (lf 1187981) (lf 954855488033030184) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 8855419057754612645974) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 3539327)) (node (node (lf 1286173) (lf 8486322028001467220020) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511622) (lf 87969185464352) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 69826572574823) (lf 128654940913716)) (node (node (lf 125906229469349) (lf 7896161326730020814902) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101173905) (lf 6493974571253223391252) (lf 15101173905) (lf 15101173905)) (lf 1007675) (lf 126459138850916))) (node (node (node (lf 13221601413) (lf 8265123215508996046876) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 8486484170782192386124) (lf 7583703085) (lf 7583703085)) (node (lf 6510321755) (lf 8781532981377116962864) (lf 6510321755) (lf 6510321755)) (lf 3440993)) (node (node (lf 14161207443) (lf 8855464068462118993960) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 8634085152666482901082) (lf 4228341815) (lf 4228341815)) (lf 13134604255219358924836) (lf 100066027552796)) (node (node (lf 4228112411) (lf 8855355988668131672116) (lf 4228112411) (lf 4228112411)) (node (lf 14564237449) (lf 6125057697579801018376) (lf 14564237449) (lf 14564237449)) (lf 1144045712696983758) (lf 116560715481146)) (node (node (lf 1035927981128999046) (lf 981884782378696758) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14430134419) (lf 5903651740395191353366) (lf 14430134419) (lf 14430134419)) (lf 3482023) (lf 7895963154052764991516))) (node (node (node (lf 11342520453) (lf 9371972895929856196636) (lf 11342520453) (lf 11342520453)) (node (lf 12550856883) (lf 1035940072535146572) (lf 12550856883) (lf 12550856883)) (lf 123710025195735) (lf 3457387)) (node (node (lf 954862087049461892) (lf 8264961094718503436332) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033730115) (lf 1035951067651424352) (lf 5033730115) (lf 5033730115)) (lf 130857387704518) (lf 112161460944936)) (node (node (lf 6509830173) (lf 8486484157588052852788) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173263995074) (lf 7010429357724455305228) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 974899) (lf 131955086458956)) (node (node (lf 2751766537) (lf 8043699252721969889338) (lf 2751766537) (lf 2751766537)) (node (lf 972894631594852500) (lf 8781415875692177211418) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195163) (lf 6862999529118679597084))) (node (node (node (lf 918828892453732493) (lf 8855247895680004816936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307581975) (lf 8634085149367948017748) (lf 34638307581975) (lf 34638307581975)) (lf 9371954918371161194702) (lf 3506553)) (node (node (lf 32437539397651) (lf 981879284820557868) (lf 32437539397651) (lf 32437539397651)) (node (lf 14295802051) (lf 9371999958209550696550) (lf 14295802051) (lf 14295802051)) (lf 1925227) (lf 119858310889516)) (node (node (lf 12013887651) (lf 9372026952319524274228) (lf 12013887651) (lf 12013887651)) (node (lf 1827023) (lf 7969759128750899150860) (lf 1827023) (lf 1827023)) (lf 8523817079) (lf 128657222615126)) (node (node (lf 1400875) (lf 8412697184591615311930) (lf 1400875) (lf 1400875)) (node (lf 122609976631447) (lf 7969786161343779700768) (lf 122609976631447) (lf 122609976631447)) (lf 3506485) (lf 8486322014807327686684)))) (node (node (node (node (lf 1597603) (lf 918820093944234012) (lf 1597603) (lf 1597603)) (node (lf 11611234469) (lf 8043735291414593568844) (lf 11611234469) (lf 11611234469)) (node (lf 51133398212635) (lf 792724800862027814) (lf 51133398212635) (lf 51133398212635)) (lf 3490133)) (node (node (lf 1319057) (lf 8634040089182418419752) (lf 1319057) (lf 1319057)) (node (lf 11585104749883086422042) (lf 1008923972329013334) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15369789635) (lf 14228185172)) (node (node (lf 18143888187405) (lf 7822257255745224917044) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503843527) (lf 1071961172771455038) (lf 15503843527) (lf 15503843527)) (lf 132507192090831) (lf 102266795671606)) (node (node (lf 125906229436549) (lf 8486457137089800208438) (lf 125906229436549) (lf 125906229436549)) (node (lf 16175079569) (lf 7969732111551181389844) (lf 16175079569) (lf 16175079569)) (lf 69826438225983) (lf 139653278580836))) (node (node (node (lf 7231862348606289805445) (lf 981870488727535644) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030833321) (lf 9371927886321861476428) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510321749) (lf 999895881279586352) (lf 6510321749) (lf 6510321749)) (lf 3391845)) (node (node (lf 1220629) (lf 1053934679835361320) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 9371972930014716657754) (lf 105015911309471) (lf 105015911309471)) (lf 125909249589412) (lf 119857237147676)) (node (node (lf 10805829783) (lf 8265096207105371308084) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 7969732104954111623176) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792662138928) (lf 125356808634426)) (node (node (lf 2751782949) (lf 1008906380142968886) (lf 2751782949) (lf 2751782949)) (node (lf 1744981) (lf 7969849206241004863510) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 756690507358601244))) (node (node (node (lf 221195) (lf 9371981903129110954012) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 1144026463994839116) (lf 12550824083) (lf 12550824083)) (lf 123710025162959) (lf 3408241)) (node (node (lf 10256632915856606773254) (lf 8633913990591875072044) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 1144037459111116896) (lf 14161584323) (lf 14161584323)) (lf 1071983720075411622) (lf 123156577386536)) (node (node (lf 123156108132508) (lf 8855446060660679245876) (lf 123156108132508) (lf 123156108132508)) (node (lf 1495245658989871172) (lf 7010456379322219577356) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 811091) (lf 119860995244116)) (node (node (lf 7046832169) (lf 9371864826031473524794) (lf 7046832169) (lf 7046832169)) (node (lf 52232775721043) (lf 8191210137324945391642) (lf 52232775721043) (lf 52232775721043)) (lf 3522845) (lf 8264952078723155656732))) (node (node (node (lf 1695889) (lf 8633913988392851816488) (lf 1695889) (lf 1695889)) (node (lf 104465887019174) (lf 1026937271326900308) (lf 104465887019174) (lf 104465887019174)) (lf 9371954918370892693662) (lf 3391869)) (node (node (lf 120407194837147) (lf 8855473077860397006892) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295867589) (lf 1080992561483350122) (lf 14295867589) (lf 14295867589)) (lf 13355992207350703931434) (lf 131952938975276)) (node (node (lf 55528357437477) (lf 8043618185729653817398) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 8781442889593360089100) (lf 16040714443) (lf 16040714443)) (lf 8523800679) (lf 123159932829786)) (node (node (lf 129205167038635) (lf 8412724206189379584058) (lf 129205167038635) (lf 129205167038635)) (node (lf 999917878962176150) (lf 8191210140623480274976) (lf 999917878962176150) (lf 999917878962176150)) (lf 3473723) (lf 9371765730346996776988)))) (node (node (node (node (lf 1409392645) (lf 8412670146501176623132) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 8634031101774372962380) (lf 11611185293) (lf 11611185293)) (node (lf 104576584816600607743361050) (lf 7969849217236121141290) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359067)) (node (node (lf 1812111379) (lf 8855419032465845207080) (lf 1812111379) (lf 1812111379)) (node (lf 1532085) (lf 1035945570093285462) (lf 1532085) (lf 1532085)) (lf 15504007331) (lf 1080980467862077524)) (node (node (lf 10478164980977407000588) (lf 837768494790950964) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630405) (lf 6272523563778688778248) (lf 1630405) (lf 1630405)) (lf 140203773485287) (lf 119858981978166)) (node (node (lf 8412526040113556504708) (lf 9371900852629469298742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107603027) (lf 7969849205141493235732) (lf 6107603027) (lf 6107603027)) (lf 14093884496544365527102) (lf 139653412798566))) (node (node (node (lf 1122439) (lf 8634085118581622439964) (lf 1122439) (lf 1122439)) (node (lf 131953275011216) (lf 8855446073854818779212) (lf 131953275011216) (lf 131953275011216)) (node (lf 6241820701) (lf 7969903271426765963326) (lf 6241820701) (lf 6241820701)) (lf 3539301)) (node (node (lf 117108525670547) (lf 1144006672785539112) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015844192414) (lf 8855491117547673960538) (lf 105015844192414) (lf 105015844192414)) (lf 57731273252903) (lf 128653330300956)) (node (node (lf 12819095707) (lf 8855392017465150701620) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 747672311913824264) (lf 120410282221763) (lf 120410282221763)) (lf 16175186096) (lf 12483231802)) (node (node (lf 26940786663433) (lf 8855464076158700388406) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726248130400632852) (lf 6125039693076896153626) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211535) (lf 7527046286976412385308))) (node (node (node (lf 42333143932933) (lf 1080949680529866780) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557072917) (lf 8265123246295321624660) (lf 3557072917) (lf 3557072917)) (lf 140202833862815) (lf 3359091)) (node (node (lf 118209782145171) (lf 918828890037256236) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 9371981942711529554020) (lf 15235342531) (lf 15235342531)) (lf 66528037642343) (lf 131952670539816)) (node (node (lf 2886000675) (lf 1026919679140855860) (lf 2886000675) (lf 2886000675)) (node (lf 13758980293) (lf 6125039685380314759180) (lf 13758980293) (lf 13758980293)) (lf 1859795) (lf 128657088397396)) (node (node (lf 92919941079177) (lf 8486457139288823463994) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232641372183) (lf 6272631663363885400096) (lf 52232641372183) (lf 52232641372183)) (lf 3244331) (lf 810733702887145500))) (node (node (node (lf 113260302041222) (lf 8265060171711282511912) (lf 113260302041222) (lf 113260302041222)) (node (lf 855784546461073558) (lf 9371981933915436531796) (lf 855784546461073558) (lf 855784546461073558)) (lf 12986944728738600517664) (lf 3506557)) (node (node (lf 120407194820755) (lf 1080958476622889004) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295801989) (lf 720652914045222924) (lf 14295801989) (lf 14295801989)) (lf 130857656139978) (lf 102266661453876)) (node (node (lf 95119098552483) (lf 8855274924974350483510) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695949) (lf 972854492306014220) (lf 1695949) (lf 1695949)) (lf 7986798647) (lf 14630715482)) (node (node (lf 1053944578930204834) (lf 8855464078357723643962) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1777753) (lf 972865487422292000) (lf 1777753) (lf 1777753)) (lf 3408193) (lf 8412553052910864777244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822338307344378200092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1035930176930496570) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709622509781) (lf 7969759141945038684196) (lf 123709622509781) (lf 123709622509781)) (lf 3244363)) (node (node (lf 9731940489) (lf 8486457129393218813992) (lf 9731940489) (lf 9731940489)) (node (lf 991285) (lf 9372026969911710318676) (lf 991285) (lf 991285)) (lf 123709958062240) (lf 3441023)) (node (node (lf 981886983952629915) (lf 8043600170231632674868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412670172895966150788) (lf 972858891627593748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 123157382692916)) (node (node (lf 95119098552453) (lf 8412634131997808754742) (lf 95119098552453) (lf 95119098552453)) (node (lf 1974477) (lf 7305604288900155785236) (lf 1974477) (lf 1974477)) (lf 1040507) (lf 131956428636256))) (node (node (node (lf 13221568645) (lf 9371900838335818137628) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 8855401037858544992332) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 7969849220534656024624) (lf 122060489179290) (lf 122060489179290)) (lf 3318163)) (node (node (lf 14161191059) (lf 1008898683561574440) (lf 14161191059) (lf 14161191059)) (node (lf 1417373) (lf 1144031961552978006) (lf 1417373) (lf 1417373)) (lf 13134604255219359170628) (lf 92369446043676)) (node (node (lf 2214846487) (lf 8412634130898297126964) (lf 2214846487) (lf 2214846487)) (node (lf 14564253833) (lf 6125039683181291503624) (lf 14564253833) (lf 14564253833)) (lf 1080995317913796814) (lf 131953610063926)) (node (node (lf 127005875314855) (lf 963870383869182006) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295916691) (lf 8191327227616722354196) (lf 14295916691) (lf 14295916691)) (lf 140203706269886) (lf 17046683768))) (node (node (node (lf 1188959098322862084) (lf 8634103132980131954716) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550840499) (lf 1026932873280389196) (lf 12550840499) (lf 12550840499)) (node (lf 69825498701915) (lf 8781650096957661364312) (lf 69825498701915) (lf 69825498701915)) (lf 3359083)) (node (node (lf 810733704834072708) (lf 8633886968994110799916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228259873) (lf 8486529217773582450784) (lf 4228259873) (lf 4228259873)) (lf 131407143526567) (lf 98967321215016)) (node (node (lf 8191210140627843104918) (lf 8855401024664405458996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 981897982156300482) (lf 8191327221019652587528) (lf 981897982156300482) (lf 981897982156300482)) (lf 1007735) (lf 123158993305676)) (node (node (lf 3288670245) (lf 9371981917422762115126) (lf 3288670245) (lf 3288670245)) (node (lf 117112149942421) (lf 7969714100451206758426) (lf 117112149942421) (lf 117112149942421)) (lf 3211543) (lf 774704905868115996))) (node (node (node (lf 774704907479523460) (lf 6715425583125804515368) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148056213) (lf 9371927890719907987540) (lf 12148056213) (lf 12148056213)) (lf 140202699612319) (lf 3424633)) (node (node (lf 963870386419851398) (lf 954857687056285740) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042086981) (lf 1144039658134372452) (lf 55531042086981) (lf 55531042086981)) (lf 66527500738601) (lf 102266124582956)) (node (node (lf 11476983971) (lf 1053941276905127988) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 720652913172807692) (lf 7449731147) (lf 7449731147)) (lf 958565) (lf 123159664394326)) (node (node (lf 92919873962120) (lf 8855401027962940342330) (lf 92919873962120) (lf 92919873962120)) (node (lf 119311441748119) (lf 7969759139746015428640) (lf 119311441748119) (lf 119311441748119)) (lf 3211569) (lf 8043600157037493141532)))) (node (node (node (node (lf 1597575) (lf 8486421093999130017820) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 9371999934020294885434) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123159866687700) (lf 792723701350400036) (lf 123159866687700) (lf 123159866687700)) (lf 3375445)) (node (node (lf 11879456905) (lf 8043744278822639026216) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 981902374564741206) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7181492323) (lf 10470088732)) (node (node (lf 18143888236565) (lf 8633895980591412068404) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430036163) (lf 972870985852846122) (lf 14430036163) (lf 14430036163)) (lf 69826438324327) (lf 131953475846196)) (node (node (lf 125905424130181) (lf 8043735279319965663286) (lf 125905424130181) (lf 125905424130181)) (node (lf 1974497) (lf 7010483405318030360596) (lf 1974497) (lf 1974497)) (lf 1007709) (lf 128658162139236))) (node (node (node (lf 11074183301) (lf 8412697168098940895260) (lf 11074183301) (lf 11074183301)) (node (lf 7583703081) (lf 8634058123372137234508) (lf 7583703081) (lf 7583703081)) (node (lf 6241869909) (lf 8781560002974881234992) (lf 6241869909) (lf 6241869909)) (lf 3490145)) (node (node (lf 12013756563) (lf 1026913082071089192) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 1008926171352268890) (lf 8523341883) (lf 8523341883)) (lf 125909316706469) (lf 102265050841116)) (node (node (lf 6375596059) (lf 918833288083767348) (lf 6375596059) (lf 6375596059)) (node (lf 1777801) (lf 6272631650169745866760) (lf 1777801) (lf 1777801)) (lf 1974385) (lf 117660227125306)) (node (node (lf 1035927981061849222) (lf 8412724203990356328502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569923) (lf 7010456384819777716246) (lf 14698569923) (lf 14698569923)) (lf 3514795) (lf 8043537106642709839900))) (node (node (node (lf 11342585993) (lf 8634112140179386712092) (lf 11342585993) (lf 11342585993)) (node (lf 12282388643) (lf 9371981929517390020684) (lf 12282388643) (lf 12282388643)) (lf 123710025195727) (lf 3539307)) (node (node (lf 7822230220957683957892) (lf 8633895976193365557292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033746499) (lf 9371981940512506298464) (lf 5033746499) (lf 5033746499)) (lf 130857387704486) (lf 116559507521576)) (node (node (lf 123705863954589) (lf 8634058110177997701172) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053962173398212802) (lf 7305577262904345001996) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1007715) (lf 13691191372)) (node (node (lf 7046766629) (lf 8412634134196832010298) (lf 7046766629) (lf 7046766629)) (node (lf 117112082825364) (lf 7969786158045244817434) (lf 117112082825364) (lf 117112082825364)) (lf 3375389) (lf 7527082315773431414812))) (node (node (node (lf 918828892453707908) (lf 7822257249148155150376) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642841239) (lf 8855446078252865290324) (lf 105015642841239) (lf 105015642841239)) (lf 8265145767599913156766) (lf 3187075)) (node (node (lf 50031738724379) (lf 8486529189186280128556) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543875) (lf 1080990362460094566) (lf 15369543875) (lf 15369543875)) (lf 61030076604459) (lf 123156845821996)) (node (node (lf 15235113123) (lf 1144013269855305780) (lf 15235113123) (lf 15235113123)) (node (lf 1958095) (lf 765688909446594572) (lf 1958095) (lf 1958095)) (lf 8121147495) (lf 131955757547606)) (node (node (lf 58827831877675) (lf 8634058113476532584506) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211661586583) (lf 8191147090228696973344) (lf 118211661586583) (lf 118211661586583)) (lf 3522869) (lf 8633895967397272535068)))) (node (node (node (node (lf 873787397950718084) (lf 9371864809538799108124) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611234445) (lf 8265096220299510841420) (lf 11611234445) (lf 11611234445)) (node (lf 52232909840411) (lf 972868785957175334) (lf 52232909840411) (lf 52232909840411)) (lf 3359063)) (node (node (lf 1450129) (lf 8855401018067335692328) (lf 1450129) (lf 1450129)) (node (lf 105015911276699) (lf 8486529212276024311894) (lf 105015911276699) (lf 105015911276699)) (lf 15369789603) (lf 15033491552)) (node (node (lf 51129505521677) (lf 8264979113515059462196) (lf 51129505521677) (lf 51129505521677)) (node (lf 15503909063) (lf 118755511042136) (lf 15503909063) (lf 15503909063)) (lf 140203907735783) (lf 112162400469046)) (node (node (lf 6641602578041397330052) (lf 8634031089679745056822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1080987069697327248) (lf 7969741118750436147220) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 14093884496544902529118) (lf 128658296356966))) (node (node (node (lf 73735) (lf 9371927859933582409756) (lf 73735) (lf 73735)) (node (lf 132503030800529) (lf 8412724216084984234060) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510321741) (lf 7969876249829001691198) (lf 6510321741) (lf 6510321741)) (lf 3424613)) (node (node (lf 46731190509573) (lf 9371999924124690235432) (lf 46731190509573) (lf 46731190509573)) (node (lf 140200551866551) (lf 8855473103149164445786) (lf 140200551866551) (lf 140200551866551)) (lf 125909249589412) (lf 123155772080156)) (node (node (lf 12819112095) (lf 8412670159695316156468) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 738665112659066888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 202317723713584) (lf 126456320278586)) (node (node (lf 22542605918217) (lf 9371954895824997842998) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076869) (lf 8191210135125922136086) (lf 51133264076869) (lf 51133264076869)) (lf 3260681) (lf 6641602571436743295004))) (node (node (node (lf 352267) (lf 8855491083462813499420) (lf 352267) (lf 352267)) (node (lf 1482805) (lf 8486466160781729382484) (lf 1482805) (lf 1482805)) (lf 140202833862871) (lf 3441009)) (node (node (lf 10256777031044682629126) (lf 837764096744439852) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235326147) (lf 8634112179761805312100) (lf 15235326147) (lf 15235326147)) (lf 62129454243941) (lf 125355600674856)) (node (node (lf 123156108132496) (lf 1008905280631341108) (lf 123156108132496) (lf 123156108132496)) (node (lf 1495245658989871116) (lf 7305604284502109274124) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 811059) (lf 123159530176596)) (node (node (lf 57727649128457) (lf 7896161328929044070458) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232775721031) (lf 8191327230915257237530) (lf 52232775721031) (lf 52232775721031)) (lf 3227941) (lf 8412526031313100505116))) (node (node (node (lf 1302663) (lf 837761897721184296) (lf 1302663) (lf 1302663)) (node (lf 104465887019158) (lf 8634112170965712289876) (lf 104465887019158) (lf 104465887019158)) (lf 1843297) (lf 3416479)) (node (node (lf 120407060603027) (lf 1035922480349102124) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369609413) (lf 9372026982006338224234) (lf 15369609413) (lf 15369609413)) (lf 131407411962059) (lf 11543707692)) (node (node (lf 55528894341157) (lf 8264979114614571089974) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 7969849200743446724620) (lf 14966972615) (lf 14966972615)) (lf 8523800663) (lf 125358956118106)) (node (node (lf 102266125508770) (lf 1008908579166224442) (lf 102266125508770) (lf 102266125508770)) (node (lf 972895731106496662) (lf 855771897110446112) (lf 972895731106496662) (lf 972895731106496662)) (lf 3506491) (lf 7822257242551085383708)))) (node (node (node (node (lf 4630814725) (lf 8486457122796149047324) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 8855392030659290234956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066955) (lf 8781505956480817807402) (lf 122610245066955) (lf 122610245066955)) (lf 3391835)) (node (node (lf 1812127763) (lf 981877085797302312) (lf 1812127763) (lf 1812127763)) (node (lf 1532077) (lf 9371981935014948159574) (lf 1532077) (lf 1532077)) (lf 15772442819) (lf 1080981567373705302)) (node (node (lf 10478164982626875768844) (lf 9371783757939645825076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14564253893) (lf 6493884492663606050824) (lf 14564253893) (lf 14564253893)) (lf 131407411994831) (lf 123157516910646)) (node (node (lf 1368103) (lf 8043744286519220420662) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 855765300040679444) (lf 6107619411) (lf 6107619411)) (lf 140203773386943) (lf 131957099724906))) (node (node (node (lf 1237127) (lf 8855446047466539712540) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 1008918474770874444) (lf 1466419) (lf 1466419)) (node (lf 6241755165) (lf 8191327250706466537534) (lf 6241755165) (lf 6241755165)) (lf 3359079)) (node (node (lf 117110136283283) (lf 7822230229749414133804) (lf 117110136283283) (lf 117110136283283)) (node (lf 139650796044470) (lf 1053962167626055770) (lf 139650796044470) (lf 139650796044470)) (lf 108203214782563847118798918) (lf 131951865233436)) (node (node (lf 14966579355) (lf 954862085102796852) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 6494019600652427411464) (lf 129206375243971) (lf 129206375243971)) (lf 974965) (lf 139650460008506)) (node (node (lf 57727649128487) (lf 1026920778652483638) (lf 57727649128487) (lf 57727649128487)) (node (lf 102762974726246480931749908) (lf 6272613645666841002010) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293455) (lf 7822194192156302082076))) (node (node (node (lf 42334217805837) (lf 1144000075715772444) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716796102272647188) (lf 8412697198885266473044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 122610245099727) (lf 3506547)) (node (node (lf 118209782210711) (lf 8043735273822407524396) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161633475) (lf 1053967665184194660) (lf 14161633475) (lf 14161633475)) (lf 62129454243881) (lf 11275272232)) (node (node (lf 11208532131) (lf 8634112153373526245428) (lf 11208532131) (lf 11208532131)) (node (lf 13758980237) (lf 6493974566855176880140) (lf 13758980237) (lf 13758980237)) (lf 1859763) (lf 131955623329876)) (node (node (lf 97318121824393) (lf 8634031091878768312378) (lf 97318121824393) (lf 97318121824393)) (node (lf 103367511432038939215151174) (lf 7969732118148251156512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309867) (lf 9371756723147742019612))) (node (node (node (lf 1140957193) (lf 918826691014000680) (lf 1140957193) (lf 1140957193)) (node (lf 450613) (lf 8855491114249139077204) (lf 450613) (lf 450613)) (lf 1585320401457348640) (lf 3539325)) (node (node (lf 120409073901723) (lf 1144008871808794668) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369543813) (lf 720652914447876108) (lf 15369543813) (lf 15369543813)) (lf 130857656139946) (lf 112162266251316)) (node (node (lf 99517145063587) (lf 837769594302578742) (lf 99517145063587) (lf 99517145063587)) (node (lf 15101190349) (lf 8781623033578455236620) (lf 15101190349) (lf 15101190349)) (lf 8121147497) (lf 139652607492186)) (node (node (lf 128655344099490) (lf 1026922977675739194) (lf 128655344099490) (lf 128655344099490)) (node (lf 53332287348821) (lf 999887085186564128) (lf 53332287348821) (lf 53332287348821)) (lf 3522881) (lf 8486340029205837201436))))))
set_option maxRecDepth 524288 in
private def p27037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de03b85849a03090414a411b829a046a67fc39500f933f624684f299f70dd42934cf9873a1072044c08900f933de24c84fc99eb0dbc293445f88be33ce1d4842299e304ec054810298ab108462a4cef875211342114121814604cc090810299db040c08380b1084533ae101815b03e533662508cd899d3128c2b14ce785ba0b6c2b14ce5854a0322671c51b0b41338601f814100f9337e22b85a499bb050c0704cdb8a421682669c493096133262898500998f0a841604cbb807e334a659c1450579180e0a28602990705146414ca988120e8465145e78a2a01f22e1c141007e179a2ddc37b195109be13785628177124c281406180c202ec2e185ba9953167c2954c978bb619ca62ec16303311a0e168831a8cff058c0ce467d86d60c6a33dc5ff0b2108c6143870e83e7088411881f28cef321419b430d897a0c3233ac2d705aa158a2eec037196632ea2ebc4570b4105ee0bd85d70bb911ee33c862f08f519c630686788cd312140ab46618b0e332200dc09d0035189e2c38cc680a7010c3134005824e0012000c1270001012e029804a8cb7163433844f58b0e32a2022c587192d00de01b8044809300dc02444f38b1213d2278c58909e512ae2c484f08833162c20c43378ace12aa0f9c05703e503c602a80f0861700ec185406180a60182186c03b0619035e01c80d681b300e406c405980b20cda12fc56b04bd0f062b483c0877f15a41df43bd8ad20ef22cbc5870b2d0a3e2c6828e883b162c20e441b8b16106a31bc58b18b90a562c682948527163414942918b1a0a421ddc569077516662c385988b3b161c2ce44ad8ace12b2253c567094d12a62b384a88c3319a430c46318cd218da300c6770ce9174633b85d08baf19842eb45c38cc2170a2ffc6010bfd17e630085f88bdf18042f745e58c0217922eac6010ba918be318862e8c4718c431146158c621852306c6310c19174e31885d28c9b196c32646438cb6190a305c65b0c1518e632d86388b571a0c2d546478d06191a31fc6830c7d164633f85908cf319f42c846758cea1642339c6730b21197e33d85908cbb19e42c8455b8cbe156a2d5c65d0ab5001e2d580069977027c01c8cba999f162c667459b8b0e166a0d7c041035d06ae02081aa835b01040d640e1807e0382073c03f01cd039601f80e481c700fc0714c4d8082313266cc49f002d178e32d85e28637010c18d4cd7875210a266ac013060d11e623c89b499a704d403e4cd1802a0c1a65ac15f03311f8618b83f68c4f025c1b5807c8c07025c1b6807c8bb30ac43f0408f811e01f22e5c08d00d916f604680668b7300b403445a9812e088e020807c834300ac0374063871201f2025c01900c5001601b80d6800700dc0254001810606f411180370002189c2ec81a1000a000c65a4001806e16e42e5800080e3001c03885bd0b51177e31385de8b6700fc0a183e901c5011e33086028037006c01b8083021e011c2d980ba8b6b16d42dd4ccf885a0e7c221841a83e3015c0f84ccd827a09f22f9c685043319dc2f9408b811608646604ccb82ce07fa476c70d0eba02e435e40778b22199433b867480a301cc03b80508d03102c24345af8b5e185230fc6770c3d199e33486668b7f16fc038461b8c3618c434546118cee18422cdc5770892166a338c24305660a422e0c6830d0232722d9c5c10ce216ca2f8c8ed089623aa2f3c36f00f9021e1bd84728043021c01045b58cc216d22edc6830be108c62ed85e7046131ae2ad859118d61972664ccc50b35331e2b28c9d198b164463586809987315c3194cc18056019a010c02100cd035628588f48003011400080d48bcf19c42f34cbf826e0b02028c02300a119be1b4807c8b8b19bc2e24cbd827a0b0265dc12b01a932e601e80508b9b19c42e64cb780e60b02302c66f0c0916f633885bc996b03540228cb38b8a19bc2d84cb18d0a192633b8648995f00a40334cad8082057c0d54cab8d12196629a85ad8b5a1962654c56d0b32316662c8584994f0dbc2964ca58a2e168a651c2f5079132860b4816b0ac516be2d7866c993f03bc08c4c9d8ada324a64dc145058132562c8847f192a19d264cc163002d325e2bc859a992b19dc3154c938b0e166a309c6690c25324631186310bed323e307861d8d06187230bc3df0c1e1a0c30b4c8d9916158a2f4c6690bd1322e0088013094531e60b781f8948b1a0434186528c5b199c334862c842b058410a81f694870b6463c46518ca2290c26b84e31499290e52984d9149519465238a4509ba290a2e4c6510b91322603c8016990f159c2568c858b2218dc334867882c7058c0b2856299070dec03e4c81814e0eca63fc55d07e931f6223847e82b30284064415582b201cc0aa4c7b812608f263cc371068d11c60c684b886bb0b4c1ae446d88e201ec2364c778272121463ac36d08e50d761ae8c7386d20d1a638c195030a005a637c4310b160cd420c8c6d8b221874635c6830ce531a60b381f698cf199431ac6770c6931961058c638b22178c32d867a98c3158409d813d04ed317e2c58431066a107262ec42d0835316e1c0839100f931663318c578d061a0262ac0b102092a4e62a8a6f08022a4a62ac403080a2962629c3a5074e005a628c22d0a71313e2c68243055a0a3a626c167035d312e216858b08860e7c20c4c49845a082a2c2c5650b09) (q (ReplayFast.packedGroup 6 0x2f8c6c28bc69bc315ec2b8857715e5377e6ee842f08761d126eec75508661aca524cd5b095212345244ddb892213326ecca7b05ce29326ebc4ad0cae14d220bc0b1082d056601181588f871ef43e182e70f7d37560b081989ba70e8c2124dcf827e034264fc433193d37362b186751b4b127400b4c598ada31642cb4d6382ce07e269bc00d05a61a5412280589a0b057c0d745df885e0e741dd41f19ac6120202bc1f10bbe015a5f1c115021e2d6a5f0c4b104db15741e7400184da00025b1c1ef189d12fe28684be96af10bc6d24b3d892212ca594c55d07ed26964d28b3c964f122c2534abd957a2f140898b62957b04540878b56956f0e8469b4aa18ada165a54dc34109f92a361578c9c94b305dc2564a27886a11f24f3c42d0cc126ae1cd83ba836706cc0db8b40934b06cc5a1497d8086010428b84d290af2c9c0df8b288d4b07140eb8be08c0f010c02082e989221342066c55d0ac205c202cc3c90199011e02c82e9008e181a351cbf1037a2f8a350c6c10d3b0a1c35546998a3e1264266442185a60d1a20bc421021503c620b80f08d2b0eac340c2e10ac5053e2b9869519be115c0a7868112fa0aec2fa46818d2a15cc66f82b70e4d17d62058d6718b5053e34a85d708ae15bc34c86810d462ba429085f5029e21422fac69519be15bc340869d156e17d4155854d0a8e159435046818d2a337c2eb86990d3a17d4155854d0a8e159428e8abd0d021a8442b46818bae148c28e86a508ae053e0a786808d3315cc34c87268d4303bc64b82908d331a542eb836f0d2a337c34e82bb0bea1a642b286950bae141c3bd8dcd0e991a661c6869900f91a7614586a08beb1a542eb850719be0aac22b856f0ae61a7c34e85f50f3214743cf46a18d2a0ea422b8d530bae33bc1ba840b0d4126661ba84f705c20d22350c4571b220fd46b3814f19e11a7e22b8407074234141f9469d8d3e10c42178a1f13321a7453c82bb0a460e3403e469f93562adc3508a630576148c21d807d071a28c22fac3a90be91a562b785710ae6269434f8a9b144e2a3422885a50b420aac15d82b70a0e148c28e89e700fa2a846e785f50746296421d86948beb15342a48425084603a419982910bea12aa6e7c5650a9a151c2a485910ce617e43238291095603a41998426944f15bc2b88a9b0ae626942a6854b0a8e15242b28dcf05760adc51389e69b9b151c2a48dd2944f1a7c6e685a10a0e148c28e807d15420e3451384311ba70cd46e8c65f0c9a12aa6e6c2ab0d3e110422d859f00fa373424c8cf709fe0ccc0f6828f0bee188c20c84310d29373e2b8854b0ade2a6c34f85650b4a168c220845d08b614746e6807c8c4319343104dcd954231bc34ac38d144d1a3e347869501721a426e5c03f00f9372639184d90e41371e28b85a09b8b15bc2c24dc38742158a33ec67d0661370624684a69b7f15b42c24687886a1a1a6dec215017536ee1a083629b731244258435b80be197c305835a9b6f10b422384189b6b142424784aa9b670bbc17f801699ab002466a402d805a01ba32bc6310cad36c621a856904860acc5c74daf9ac611f26d6cc570b31156e2ad8dab8c2a0eea625c335189517ae31c85ea9b53101c695411d8b22175408e4da7891a12a26d2c39d0779368e24681ef066a13ca6d0c3a30851367e00c80369b3b197c2d685329b3707bc14a84f10beb19342fa4d998cb2197a6cbc65f0c72129a6cac64d09e1341e68384f09afb33142cc4b8f8b1a35f25aacb4d16a92d865ce811316ed2d365a68b8f02262d825aacb551785364e2fc82909b23115c2434d8f888e106a6c6cbd317e604445bb45af8b5e0ef26c5c5ad0cbd362668d83ba9b0f15942c28665170b18d4300854f09512d565c2811516a92d360878111169936160898b649b07059c0d54d8182be076c0d54d7f8b0e143c30086851aed35f60f786730bb60a3a0b6c16d02de158a2dfc61f0c5611f202bc057044216fa6bdc06b054e01a26bcc097072d35de2ba85989aeb04dc03e4d73827201f2109c21302c207da6b8c0131aba314c0644d6f9ade2d0c0e08c149adf07540dd81d3167917062e086629adb0c3c00b4d67807e359a68ac3a91a2935ae24683369ad314d42d6866a9acf010c1fc4b59866a2d626b2c4cb035d358e31786789ac300cc00b4d5f82b6081c0f84d5d8936158a60fc1ef0a16307a6adc48b095135661cd83ff07791a1e1cd86869aaf11f46aac62f0d151a1e1ff859b077a184c3434045856201126a9c3a90849034605181028197034400480ca9aa3142c2cc4d4f85ea0f426a6c3a31945352e1d183c89a93129c318864a9a8f197c2d6853880d702340354d4587460f2a6a1c34119dd19c633883589a830bd41e74d3f8c2218d42538555077534f620683ca9a770e8c1e74d3985f60f3a69bc301079d34d60c682689a670bec698c3a1079934be17d83d09a5b197c32684f29a570e841e54d29848a09a2693c341085134962208c9c9a4710341e44d21860212da68fc441084934761de8d1b8c2a19e2149c2af052534661a084229a2f12542584d1581f21092689c2fb096134462ea85909a1f08bc29c4d0d85ca129a685c0c1079d342624b8495002d33fe1d1842299f310bc67c41518a3633fa0a7c151029e01f2683c64d0cbd341618e83c88b9f176c2e741f583ea13fa681c4930965) (ReplayFast.packedGroup 6 0x10144d7405d80ba0e1c35247b78abe1332352c369069519c6745863a8bdb10ec2c485ec8c1b11242cb460b886a1fa2304c2870fe515561c587e88aa7093413c43598892289a1abc5691b110a2e21a884080bb0e1c02e4225846e01f207fc14d0e0d017607f8e7f0542230c02e82250fca09fc3e8422581fe230c02e8e7f0516265c73f8333050e29d41ab843f0ad608921abc27f13050a2e07f88c300ba39fc4828283127d017607f82a11cfe0174145835704fe1fba1abc3331cfe0a84143884b06ae09fc3f14357887624c2145c56905420ccc3e787db0fae10ec493405d81fe39fc14f805d051602e421e833306ae0d6413f88cf00be154a1acc27f13150d5e13f89ba85170a7c07f805d1cfe0ccc143843d0ad23894112cdd10a0e168202ecdc70666017421e892b118e256c4af82e700be122c1ac86090c62129c26c896680bb39fc145833300ba10f4497893112b9017621e890300ba388207fc2a101fe08941ab80ff044a10fc490828714410896150843b087a1f3c150843d08760a1c40a40ff854203fc11283578fa20a1c4124225853e03fc11288e3143a017c541893b0666161c2b58356844b230c07f829f066608942aa856b0666162447386790c1a3a5451045558b1222fc490893700be159c1ab4225850e15942c488bf1d2e248207fc2a11cf20a7c07f860b044a204442d87c50aaa230c423455582ee0b9c42c85870ad219e432e86150c620cdc2aa882b07750896461829f054203fc3058287044a162419988150bda212a112c56906661ef43e182248c1715a473c83330d4a1f7c3db87db0c16393c1a483751bb604743ec460b8fb61a9419987cf0fae17b617385690cf219744b4860d0c620d641038de281ff230c14f80ff0ce20a1c05c833311f6294402f8adf0aa715a40bb82e70bda0d6412f860b0aa6197a340c2df0d0119c619986a5118619c207fc8c301fd047632f864d06a903fe07f829f050e23742c48d5f00be04740748e8e9abf15a42c4865f0c9a39e41998a5506aa291c6e8850706d20d2417084cd1499237619988dd11e224c62b4892785ce089207fc0ff1187393c7404355891e143c25542258b1219e4306835481ff03fc14f85890666230c2c485690cf2183449782e706a905ee04b823880bb15a402e896881ff0a7c19989270b120a2c46180ff00bb0b9c24685890ad219e432e8dd10c1a18c411283591bc6129c02f805d02b6357c273817a81ff162446183331cf215a44988e891ba2141c269853d06d2025c1a4822305be03fc21248c38ad20ccc4614e9780be0d5e33c860d06ad249e2c4856912d2230e33c89271186183474ac05f06ad3a4e3188de29d23318c10746718ad219c2747c42505be3a02338c8c712b624ac173805f0ce1202e4058e8f100e10dc40d4e8f887210fc50b480b887610d421e880a9cef209421f8a209caf395c73b893e9caf0a1c72b45eb8bd6097a746c27f13693a2e30a83c09d13249c494850f1ba13a1e17084a2921f0a1c48749038506240a742cdb309613a0e1d88101084920ae1fe84010bde20aa740c369069117be1d483f28bdb17b42f786150b2215441df4e7f856e169268dcd1b078139f60a68e7b889236ba73cc2d906e20d2273bc27f133539d613f89ac9ce716242468e71990a12a26e8c589091a3742737ca0d10b203bc55f4e6d829a1e02735c0bd002d39a624484b09ccf15dc2258660869f0da41a74e01802e031c7004e658a96324a731c14d0d7918b623e862d0b0939861818d0a9cbf15942b3895c824304842434e5d99220a52434c28910d101e600780789cb70eac00b4e598af20ac42cc4e578506241272ac283120d394e0d384d280f301e41a74e51856e169a6ffc3bf0a87185431d45419bfe15042a184f30c4210726ffc6731a5a18746ff4e4f85c20b4c2584cf981de33e2726c2f71b71392e17b84b89c930624259490985062422723c4e30a6931b62c38c6c9c8b344408f4e438916135c6cb4e41831212e26dbcd1b077d31b66368db69c7f15d428685969c7b29fc2868a769c77142c2878a789c7302e43614e37829a21626dbc39d1b6d38d664085629c670eb42b14c8f873a33e464783ba9c630eb406e83fa932f09fc4cb4e2f850e1e22314c61d0c5119ee33d82ca9c5b142453e4e2b855e27fa513c59b1aaa289a714cc571c35389e28584f49c4b09fc4df4e238c9a1a242cc4e218506242a70fc287142538762b28569127d386e2868d769c3304cc0a94d2d8b1234b270bc14d03e138562c386010cca36fa709c6650b0938462b389689c1f02e40a68b929c1b0c8c269490f8506243a705c4030ea538260a681189c0f1c4414186fa92d316242468d2c823b15a405c811c923716342c4891a92270a0c48946a58b0e16244b446a3880a1c421adc43f06b512fe2ba84be825f1a9435140f1825e03c263ec42d18f9381609a80e29ab3135c6ad4c79886a3562025c07f0095105e09f841698ab04fc62a44f989f231e2701c34b06920e8c700c2d3079d37fe2aa841c9bfb03e46e94dfb849a09d26fcc5710b0937de20483c89beb10346a54df38abe13426f8c56104f137be1ba84fb0a4d37b61bd81450b3e11ca6f5c4611aa5202621788089bd3138c26e89f89bcf0a1c37e4de589c6137456b4de385ce35aa404c43d087620226c2c2870fbd2d865b08bd297c7))) (q (q (ReplayFast.packedGroup 6 0x7bc149420b83de082a7b1c44d1aa53d8619a88dc941f16342c48a0e93e7162c2c689f2980f144427f4b6d8a9a324a5b4cb6918322dc41038c0c96d32da4101820916d92da65b48205180d3d7e15782909ebb3cc47ac4f5b8882354a788c0f71e213d661d48562827704ec0714239996e08e20b0c16103f93d5e16980169eab0b7c1a34f5384f209d40a080e29ea33d24762ce331d8938762b58e1c9e0f37847834e8f9d1e10a279ccf3911fd3d3e50982ad13913d362498f4b8a06058479b4f49848a158a7a3c2890dc132261d880f719123d1675284289913108c212834901ee322207ac0f508493d0e13a8ce104f13d06798856289e3191c2784869850e21a279fc2791e7b02b42b14f3b855e35fa79ccaf903de284a79bc1f70a053cd6124824b002d3cc61278f309e670f9c2b14f3184a2005a797c449151d3cb6506850f140d3cae1d682510ac537b66298017017a0f2a239cded08e6050c13e4f298b3a35dc55c844715993c9e1f98f258ac209d2791c7a71e430a1c3894f1f93e2313c4d64f1d85860b145f64f1b855a1cfa76bced70eea112c3b34c298efe110c3b94bef97de0b0c1648bf497df30a41628bee9c43388438846c785121b1a140c72905021b7a6d6cdad13351b2614182890d913c6615882af12fd3c5e06f83fa9adf35bc0ec81d503862ce2052c0a5014e158a739c56d1ce53c56128827482af055c0914f13855e386a788c3b108492a7e2b78a9e90cf0a1c4334f0f875e0d22786c75d08021db2785c6e908021baa75bc39d085e3ada66ec3f719ba0fca552c56d0ae22a92784c77d08621d3a783c57515393c1647b817712c53c0e18b840b066135a62858d691b7d3c0622b8dc69a2b113468a4eb79d6e19ca739c5770af2269a62fcc5f085e10c45104c5f94ca10ec519415182a216821c6c4d70a1239ca1bfc38d06fe01f2310c62118bd3bfe20187688bd705dc2f58d6a9dfb10c451d4dfd8b1210c46fe4efb8ac6369624d8da49153139c45443e18c360f822acc5590835267e2b88573133d34ae2048d2a9df305fc0c580169def069c24d831109a13bd6141871c9de70a0c38c4913850e244a778c96f04fe2722777c3ab1ab9242e141828712153bb62718d959b2a3122746ce8d12ad39561438e549dd7145c6e386030a7939d673a89529dd311a42d04e738ace18043398e730caa191c29a82031da9015e11080569d27159c2c48e929dcf16146338da69dcb10043b34dad85061d82329cdad0ca53b8e1728489066d226e18b84d290fb21f4218889a9dc311043304d579aae324a76fc02f19693b7618b8e529db7142c76a4ed98af2198276bc44708921d92711ce231dab123427840d58a1e0352107c177041e36566ca8da69da715d43304ed18b1232146e04d958bca18f21bec65f091a3652031c37d00c5368631084aa81f303e46d04e939d261972767cce706353b362b38e729d970fd41fb837708e53b2617284b09d8f01d423a4ec5875631c2761c3ab061e0b8a760c40f0cf93afe0c684b49d7b08ac29a4ebb8756158a75cc22d1b313ade30e841a9d6b112471f4eb3866a36d2758c22d0a693abe17f84b49d5b10ec51e4eab886e10d44904ea98c021a142cb4ea78b0e162457c4ea586e60d22751c4910969323e22085a4942f0c5c26847c58f8a285a31bc39d0c6d297619a8c8e942f285c21b842d1429285e50b843114b93a862a583569d3f12442b14ac18b122b026c7c39d1b1d3a760c784b890cf0a0c14488669d3715cc2b789949d3308ac6a34e97886a10bc5574e958ade29f2710c2850dbd381e7108e069d1f0dcc23a4e8b845a351a647c42f191d3a262168a649d07123c28484f0929f162c2c4894e9c9f14a42664e258e0e100c381496189d213844b0425384a6095400b4e21850e09fc39447438eda0cd43a14e09886e10b43a24abf8b16162455f434f869e0d8a700c18f096937f6339861d18bd37de21b847a9b570e846fb4d89834e12442674d5f850e3a326a4c2fb1b7132c618084b09583161c2c58ac09553068c13a482b8b1620aa54ac439086e2042530c2d30699293e1628660948310dc2168a2e906310e42168830947f10e47044a37886e10b45154a35946a10c42168a3e946b2abc21b8a32945312742b14a278026003406348418896111c54a407980ba2abc219884080bb10b421c8834801f003c1c3834d05be0034009801500f201741508e00937712341aa84d91a91252e4dd87d50866252a4ddc42d08721f4a4cbc997085a10dc51a4997948210c4558498b946e10c455449698952259e633858492bb09346e140778aca01da4adc2e5079d046e02f811a927f125c0c084b2927710dc41d49378ada15bc5274183892e060c259400f80ba37f41d18e83070e0da41a48015001e003470049319262205421b8840926310fc21c8a3e925f24bc21b8439101924be51b843f107124ae4958a41087e210a495c4370872205a493c927124a10fc3ea4927886e10e43e74905874600cc481c02f079d238e5308431143523762878355196235da40dc8dd085a10cc40d48dd94ba10e440c48cf849a0a6a31dcdab0c75231e1ce839b151d20b621e882c918710bc21d8a2a917f0b9c1ab482d885e10d441648478a1e15d42cb482b873a0d5a3edc2e71a7d1f660d38dfa8faf096c63547c5885e10ec21a8a288f87) (ReplayFast.packedGroup 6 0xa2e1458824956310e421a881c8ff31fe4219842f0fed1fe63fc843d13b12ab655689eb08721fe2556c433085a1fea227c83708722ac219cc339089e108a520ca411dfa2ab2418c831107a10cc5564fc388c216826ccc56509ba36622dac4390c01012e2da804a9daf067c2604e2f850e1c226fcc4d90f3116e609b827681b3026c06c436186c216e26cbc1af03c536562458d969a0311a46714cc3880a1e0a614c4050f0d301676b8c290f1515e620483f4856715e42c382b31af91d9e6a88cc31b4d1d1e24c85fb8a3a13fa2f5c1ef1b290ede0ba8da680b7016c3c442538576038a02dc05b0f0a0a1c38382830e3e0a741298732852b029400b42538b1a126412285630a3a33dc71787810ace168c2d082bb0882301420f877508de0a946e186b71f861d5a107c27504f2050479f8dc301c5016e7ea805b05461bba02dce2f0f0216247e6878709c6159c02d8e8a822f1954628405b84a60b947178781091a3f343c384e30bd61ccc0f7805b1a0215342b985710e3e1d9c10786330bc217ec254817502ee1b5438381a7048a0a9413a86b7055608b470081170419083e2ed86470529016e17284ed07fa0edc3ab8d4b07920f443ba8fd1074a10cc3a386b7069e030c02d820f0e0d340671787811f9a1e1c27185850d2f19ac2d68c508bd738bc3c08fcd0f0e138c15086b7086610f43ba87571a960ff42f58ee702ee0a7438345eb8ae615c438f8767056e11842d242539c5e1e042468fcd0f0e138c2b38dc1169618cc31c85db0c8e19ac12983fd0b0a0a242a685730ae21b5438f8767052a1ccc20ac2b70fb10a560f7829509e603a420a8deb0ee9094e71787811f9a1e1c2718dc10c7219ac31986470bb61234129873303de13cc1998fe10d6e37e43ab85eb0d2e352c1e887750186105468087068bd7158411f83cb016a030c2f587069bf338bc3c08fcd0f0e138c217877519221d9c7ed8df88d2f1a5c7f18fd105ea1d1a7f1c6750ac60f2c24e80311bd93f860868433087a1dd43ab8fdf87460f2c7eec4291faf373c21142538d2e0a8435b843f086610f43a387750eae0e8c6a583cb05e20c0c1298fd71b9934fe69f8e129fb73b943c44fd98a3a13327ebc0bf1fab0a1c3834fd3805201ba7e6cca51b8e051428b86971f9a1b547e981a709a60ddc1c9807c9fa71e24141871e9c5f1e2471782890da93f46218843b0eea0e8c3ab4fcf83222cf2717ce2f1f5a1c1a7e6c2890f113f2e18083c89eeb3dd400b4c1588d61692602c37b06e633da59bc51d099d26961d48f54836f06dc4d28b36836f30140de81b7181d301660281c91829257e20683069233218411788e4918b231448c81ef12bd3f26271884487c315dc1f08c929f8f0e6c2bb859b08920ffc1f04fc5915630d27e0cda9080e3efe01883c88c2f26ac1cd8616980f0dec2944b918932301a5c5c0a3014e10925c3c6c116a70a0c356410f822a043c5a941c79f2a1e9a0e1c5250a4e0dec2d241b5836a07540e781c3180106d65c381b5038e30525c3cc0f037630125c1c095090d2d3e2b4843d0c012d2e2718ed0915f22bc5a748ad915a2d2a458cb51171204445c948af972204445c348ad970604445c548ab91563efc45788b909ae22ca455cfc1116222b426e88aa9f8703bc75b48b189b2138c4584fc189c2139c2748ad89f7f3efc57184df15b53efe26d84e515dd3ef604f80d6853304f414c8cec975f05b40fb412982522eba185c2cf06ca0c2a7ddc24305213ee609f810281cf050c0734c758e0e1c0c22487128277050c63a40a9815204ea7dbc37105b20c6a361c78b029a1b0a7dac2e10852109425a82d31d49130e26c84c29f67114421240e5814203927d8c14101cd0da62278369084533460198cd103393ebe21c8dae9f5b063459e4fab89360c642684fa989c63e9e2b38d870a92151c73842e18aba109421482e11d493e961b983469f4715841fa4fa18dde10143744e479e161bda32bc50d1ab2195c7234f9f8932133a7cecc5307913e6e6bb86430d113e661a284229f2f091413a4f959c36330c6ac4cf380663d5a648c46119e519be648841a86fb159c1be4133826602543374f938266040a003c2cd003e001a0b7c1fb03ee05bc27e44fb89f614a27c8c08d06d20d7c034800d068d3e3e2498e489f1b124c27f4f8b8a2614f27c4c51309fd323e1558c8e8bbb01fc00c85dc9f0f07bc2794f8584820a422d5c58d048216aa7c1c041007e091413c4c679ab6319c6e24f8188760d5a2d7c5af0b0909b613684b69eff132c0d5419b833620b61518198903720b440d49f38b0e27ca507c587141d397e2b58e5e9c0b02847024d71802a35c269bc2df1a6d3df62b386009a3715a468d4b858ace2e127bdc4310cb939a6258893f1b65380611682ca8a37146c03e447d829a10e423e425b8cba184c1de835704b60b947348c6a8c0f0944127860709223bdc6d98e011e6117062e08dbe9ef301d42944f7781ba2ca27bacf311c653dce0ee82789e3b125417984b09abf3c7461382c917e524266af89089ee317f4165482b885e20aa7b7c2c104e93db613d81db09663dae2af82769ed3068c0b84f078ada3c1a7b3c441090d3cbe1578714955f108c214845f027e01f2085c3a3074e042a420c8411e5e2aba6f0c49709652a7e6f08a9e9c433884363c2870d8d3d961228d5c8527)) (q (ReplayFast.packedGroup 6 0x35d61b78d74a0370e8c4828c5c9de3099c0654cab845a13742868cab1c7d046605c843d02312bbe7788aef0a1e2bd2778c50b0a1a2baa489c9131de140665798afb0a122be280bc48f0a1e130280ac467084e04f42d34aaf955e0d0c03e8c6388c603d2108c05f087e318c10850138a3a33da129c27504a609e210fc21f053e07fa808c38f081d403e1a08fdd0762032401880291b75403629584fca01701d478c852aa0130fdc0508cdc84bf090412f4f2f9e5e09e2714ce290c65401e2458d729ea309147a8500588c20ea468c435987fe0d62564c3ff159135b6157859a993b33642814b978abe09441278e8497030e8c1a08fdd079d2c8622d861f8a4616822acc3f507e603746b64291993a1a1410c861f0ab20a42000cb9d17362e045908b9300022e5a801c00b00220322800c6bb0eb602e43854fff8b1a18027fec2bd0b493fee0a082bc9ff307bc7414ff7896622aa7ebc65d0a9e129a72dc0a71cb5335e7eb8cd69feb344464f4fef850e25627f6c3b1075e31c2746cf350ac524264848e8c8b7f10b422385bf08353fae4208ad49e7b00540fb4ee5880a01da757c0110012066274ecd09096939a628985a29c8b39a449f8d091b663a726b9c2e7094d330e2488eae8ecb152c2a3843d1a390386070876493530c5c174499f853a32da3b2c56d0efd03864d487750eca267c22b8cdf062e102c1fc83f302820eb407047658eca2dce22b8cdf062e102c1fc83f304e6157426847658ae21d924d4c5710ade15cc4d48aab151617d666f82bb08ae17d25b7ccc30eb52dae1b98d72840f081c5b98b6b04062dba705ce0b0f121d841ff87709c17382c77287569c1710147054aff829a2c2470b4afd95fa2bfc7224eb780823cf246ec0e9051a10a419988dc9d23017c21f8e909d2f0f2c19483ce95930e6c173843b077522a64548ac894e30d04281428b851610f421c8a709d133a5c7448a70981316f41b144f18b1615a475b42098a12123c27841ad835a0ac403442078412306c1038c0e841308241028c089eff14ec11e4f4f8a4a14ac1ba85029e7b057c6b04f2f994206aa794c493096d120e241846e9e3713242b14f19898e158a6b1c29f1ac60a6a001c5c90b6e000a6c0c4cb1af70de418d40ab81563cf2047c03d011d358633a8d6097d3050c07146b782be07740d5419b82be066a296c141007e316a16dc07d06da338a11bc23703bf02440f541698b120b6a02cc4cb06f201640b4831b1f6e005416e81af0a060aec296416980b2132c1bc8169057614b45f4855d0752077c28146b38d661adc20286c09acb00bc0644d058b3215b47944be980b205140b4832313dd15e638482870f2505a602c8145028205a41d0857882d3132c6b281690022002c6828be91c0d271e50482ad138d27064e082ad140133ae15882af12f125ee15882af12f50f961f2856280d33c6c0d64059899601647db806919521024521831d1a9506b6797872a80d3132c02c8fb700d206b400581af01be2fae1228276835b132c02c82d91f6e01a40208f35035a3594682801117d30a94064826896a33c647a744c38916130a0d6c2d91e6a3faa034c0690082016416c84cb1f6e06b406f8f7f0016033a034c4cb00b23edc034846303bd01a65a8806896bf3e8437b4b3996721d8a5a8c3fd099601647db8e0701be1a0e7d1827680d3016403481df870e290a067cf3104ed01a602c837909963edc60a852d00e60ea468c80f5019e08d419189ef1aca34140058069043d033e26580591f6e0ea407a8379182a14b468c81b109da01cc297806d03be0c8c19289ef1aca34140058011019e1a0a4f7c0df07e91a0e5b4868317322c845ca8b9b16a201fc67546838dd21aa405c86e283bf132c02c8fb705b201046c081df1c0e0ea407a80df04ee0fd4798831f019600d202cc4cb06f23fb418d82dd0a06016216dc58b0b1a27ba091c4d900ed01667f684cb06f20c6c006805900e60e1c6bd40599fda132c1bc852d063600540d785a5027204fc0a18f9f0d060b6c00680131fde076c13b8387048a0c8c02c81230d422d5416282c31fe62d7c5f5835317d13fbe7f68f9f0a763fba7f9c74f1fe30a1c37f4fef864a07aa7f6c4cb06f2305429685030abe05ac0d78feb81be09da7cfc3791efe132c00a831a9bb3376456d4e3988b6338a595c277027a02ca42bc5111f3d04be097885716552ce671c8712933b0abc1588976837f10d421c87aa83731b540a686a6836f02bc08140eb836e06e407581bf036e06e40758b3083a3267415689e2837306dc0e581d103722ce20dfc1bf16593fa621e843f14353f9e0a68c9e971b124428b8b8d09993f9618e84b09fc70bec25c4dd1886e07c25f1c05f0172047a12dc39b04b522c65f188b09b430bec6d54d2f881a34ba627c2e51b552f0619a8da108312e3618e8db896bb159c6e845e1855e35f2278c20b03de13c42f04b1f834e07a258ec40d194507162ed8c4e81db2e345af8113178103ae0e281d703a23002038c0eb01da01c255ec11316b922be55e88ae96372c747f18b1b04062c7a7f1c205040e2cc270bc4391c2d3f861d0840707ed2cfe0d384d1165f157c13a4b1d963a2cbc1048b3e9fb312647ec4fdb875210aa7e8c589087e18023fdcfd10ff610d43fb4fd1887210f44ed4fcd80260ebc7dcc4291f72108a77ec9671b81) (ReplayFast.packedGroup 6 0x1f2a01bc901050e25fa00fc7f50bb1001e0be8187002d001603f8d9e80030a9c151840b0002006418e8da91dd6031c0508fe0800300143ef840b00860a9c151829f0402032c003845908aa041c000803f07e200dc5c48ba300aa00ec24288b117263e4410b821d04360d840928ba517322e545cd8ba106ca0b3c110815b003e02140388056806f0a7c15381070546032c2c98041011200dc1608b6080830a7c15182a7020e032c458808d00f900e63aa80b90e09000614f800708b200142c982c1000e116422a80050b261f7c2058000806f0abc35786fc80030a7c02182a7020e0a8c0658c771162086c046807d019600f4020868f0001001e15182a7019600143ef840b00860f4c14f8119090e1f5403d8135026e01a402a8037176a2d8401c809f1f7a3e4410b821d06c2172461e8c1d182230dc0ad8006806f0a7c205800502320a9c24387d500f604d409b82a300861f7c0348c7f1f460fe40658593035a09ac13e80370126311c5d3811316f63e4410b8c4309fa308427788ec8127010c1e982a70b2a2eac5dd8113013603645bf85c71f22085c2e68c45184a0a3407840699f460fe42c98bd717a616540d68bdb04fa00de265838f0a5500163ef840b00860a9c14f80050232121c3ea8135026e30547d1877f0e7e03bc5e9827700d1001648a87df0816010c1e982a705460a7c22c8457020e024c48b891d0efe03bc002801901962ce45c4401987420f22002c14b06560d8459288b116b6006401880c7013202845d880050b9216dc1428036923b245c2058093053e010c1538459020e115c3ef891d178d245e14f84570e7d024e021829f08ae0a9c22c87df0816054c049873f08b2115c1608107122e2f4c48ec0ef0efd245e3bf80ef05862f3a48ac2a3122a115c389491588160a9c15184870faa04dc60a87128fbf0a9c15186a08fab2e0c0a984868f9b05247b34119854e2e0c70c84868087010c205811882671d8436080b90e2104660218f63089a33bc2438d670265010e021829f054e13141518f2280870ea4021842508820a7c15382a302321f343ea878907fa35141d4903101420fdc350873d08720abc3ef8da1062e397c76989628fbf053421c85870ad632523eac58707521094220829f054e0a8c48e82af0fbe1f543e682a7195224c23efc53f0ad6324c4ab8d550fb91f562c387890c0218ac23e86c08f9b0ea421282a3054e11043c485870d820a2c70e814d192917ce0598da4823315942c383a900861094220829f054e131415182870232245c34286010faa1f7a08cc2870b0e0ea4021842508820a7c15382a30dfa2a3415786850c4e1f54493843919521f42021c29f054e131415180e9008611046e781190aca17cc2c3891f0c0218ac342854d050e245c3e6847d07fa10146a28914923f0a9c151869d087210f414382a705461f7e4938ca9126917ce08c829f054e131415185f31b0a10e47f745f3854e0a7c26282a30be6387c48f45f38232159414f82a7098a1634300862b0086373c22082a30be625643ef847d07fa10146a289408be70a1c08cc2a7053e010c6e7844101d2131415185f310be2b544b78a13029a10e42b5858d1b5e19e41fe85d31a8a046454445f3853e010c22080e916da1cf4157854d0a7e151464985f31ebd153615785870ce619842ed854d1ebd2db6153893119520a2a48ec9f7100624740a6904885b32db47af4043854e0a7c67883a90546108c1fa83fb00860b648258409063e0c9c06582a7053e33c426282a31c423fec09e80cf030e07ac10d8034a09f10dc21f883ea09b0ab47dd4a73904e10e4539504b8546381a3fac2af055a1fd23eac5690c022d3c21a87d4a09315ac7d75047836e32340815045829a3eba81dc55f04a23a127fdccf1036e40ea6f5cacd15a2211c56a44c5875211847e18deb1ff6108c1ba8cf1133213dc1fd84c5070e149a821cd5500891abe35780b90e5941061d484611bd633c41fa503f9e3609e281ec13d1ff940ee16082769cc7398c3c250398f0e053435f4ad395a6053442e50379332108a80bc329063a2ca27fdc3a908c237ac2d28563027a06da48bc917151a25627e6c3e919d733c46a949c199d627022e7c5cf1efd3f067b1844d0241347e0748d1e9f0b144c7e14f7f855e3e120ffc56102da07fa057c0af021135d64208ac4991302546ba46698aea405a306c5770c190cf619e8fcc898715bc2614139827219a24bec011191111de4be8ca481c311dc0704f3f84e63fea603c0971efd167e2cf8c06966f126459b44fb86ea13ea699c4091a653c1e2c98f069dd70e847e04361811a0d82762c2451d89156e2b4855a8a83162c2a0447384a23cfa1bdc37b08e532260048c88871b16241c6497d92fa3baa54fc56d153d40d636482809b1f10bc6c75033849e28a273ace551ce932660178c98a063031c06580311a953ef60958fbca05f030405e8da49967371c6598ca4a05b163433d4d3f886e0b9c2028d3e9d930e642ae8ec907753b9621a8ee4890310dc240454389162b2426b85431ae53c9e184819f1e4d39ae1808f1d0962157424b83cf1cc239aa6aacd5508f940ae2ed8fba824715bc0914ce388ca338a814c1a902e1409e2b48d1ca04b12242534e158aca3852811c2fd07a140860d385268cb30b0c32c501f8312392a3edc43b0fb5407618b83a107e5)))) (q (q (q (ReplayFast.packedGroup 6 0x8925b6c5b719392dae2db8e9c96c316dc5cb4b5b8b6e3fb259dc5b716d52ce62db8e5a966316dc6d24b258b6e3bea2acc5b70ab12c8e2db8e8c8bcf16dc2f34afb8b6e358254dc5b719e5033e2db80ce85b716dc16d4a438b6e3d0251ec5b71a1127be2db8f9c8a3716dc28d49ad8b6e39124bfc5b71ead259e2db8ec492b316dc7ae49578b6e3d424a9c5b71bd905462db8150929716dc79a437f8b6e0dfa4a0c5b71e61018e2db8062923f16dc77c491d8b6e373248bc5b71b6524562db8d70922316dc638407d8b6e01f2483c5b718b5005e2db8016920316dc62948fd893e3aea448c0a904ed20562288d188feb04f408183b1208d1f7e2288fb31e1e109a3eec5130b411f6e289865a8f9b33b421347cb83de384231dc43b05ce34fc2a4854b0c76129a3bfc7db1c251ade0b986af816a34a234ec55f049207dc7c443d987b2369a34dc0ef205507b62f18639189212a40f6848909fd1a4e0f78c488c7b05cc13443dd834e2cda1ecc3dd0c7905be0b783d9175d18a666486291f11180e2db85131f1616843018e688d233f64521901287b33d541ec8cda8b770d045388501093216ea14cc34114e20a64213468f8b6e0b3c7cc80168d1b11442ae842309ee196a345c6710ac51a0e143870c8ce316dc66c466f8b6e1144094865b88a2168231bc5b702fe3be424f82d88c53127c7d2462588a2121a304c46107e917de17883c88be706a426745d98142038a055c0ab01c516be2a385510b5d173e1cd90268b9b259c25645c98a123ac22e3c561079d17160c68d028b7f162c7bd4505887a14122dbc5b70d360a1c7c186908b6f1a6c14186928b6306ec59845958a1214ca2c9c4331ffd153654d855d1a31141620089aa8393072459d44fd8916135c25344ef87463502242c5671c8511565d78502888b0c045f0441f892e057c25943eb857630521eec5e504150f6e55585df14d50f6620f83731ea90f4e1628bf0845f08a411788fc86cb159c2b48a74850b0a144114361881a0f421a8cc53079d0c3675d8f7485bf0b7c1ee83d918710b7e61d83db187d0b662b182cf87620ebc00b429796aa0b0c5aa82c501d90a5616f8f64852315742f941dd804a077435b832b1b72066a142c809087e287a13fc401080a2242139c6c1046b0a243534221917208b4432413181420144071412d878e3202095c431091e14245e041298b4a322424341278b1218d432486011b820d446da40d78b0e163450940038006035a092c1250256049c0988bc2824b04a4092812d176504a60948bac843f10043af421da09e204c21c8a3c843705ec29e410182020ec405941b7827a0a5c0db401f803e1fd44024217801e33fa01ec03d00460a52100c0fd08c6354a013c027060d05f613981ae82b70ea41fa41539cee10f421d881481731afc05c870e82971c6439484010e3504de1d183b1019102765798afb09ae2b9a030c343084e10a4641855d0a09007600e8081040a02740898060826b2bbc80c40d9947e10e468840b788760b9c3388d728137157c267408980ea01ec0a9407f88a21692022cfcb0aba348201cc2350312340c01c40438ace3ffa01dc5671da100e615381891c82060c01d4001854600e4388829f00020a8c03440018072010c3be87df054e010c0008039008a1e240a6858d0ad601e47fa404580720a9c15180450265012615386a080730a1c024800100860a8c153894b0072159414f86fd0e0a1c1c2c6814d1fe9012615182a70d3900e600082a705460a1c022803f00721a8201fc707080a1c0201cc00105460a1c07f804500860a8c01f803900860a8c1438705008a0a1c1518701016e0e74044828920960a8c00082870506010c153829f02aa1c1c03f85bf0882111479085a50576041c5e3809b0b6201241978b2281370f4c30285c501b22eb41f58273178a0c345de4089a09601141518001050e010c153829f02aa1c1c380839d0b7e3c8403f84410b4a0aec0838bc880ff18dc314847c80ab3cc400b84a11b85011605a8d2a807f0a7c1518de6806f111c01f400180860a9c151829f0002015401b807f008a0a0c05a8da91c3a0ff408c89f304fe25bc4a987dd086603bc64b865a808b00dc03f829f00020ff402a811900860a9c151809b04fe25bc4a987dd01de196c2fb85f90ba61a3404487cd0089026e141803680770d8410f40378546015414f82a70086000401b83fd0232244c157803b088204d414387f3135a10cc077809b1efd04d648387cb007e244201dc3fd023227cc2438149026a02d46d486fb007602e472b4135826a241c3e58911086615947fa41359cea00ec07785cf193d046622b85a51b2204dc7fe40f18c4a188c2fc868b05b1026e2fb85f90c461a34732841a813311644f740938f6a08bc42e408992a6327c3ee405580020ff415382a300aa024c22b8f22807303bc01c405580fe0a8c1538043000202241fe80550882024e24387d501be04dc3414055855e024c38887010d561c1421e805481270a1c3b086c10efa10f4077839d0cde3dfa044c3fd07423bac6d480c701420fd42208089012615ac143877d0d8203bc219854c81270abc38886ab007e1c12044c69f1e4502162af855d01ba02ca03fc2a300e30a7c034cde70e79015e0c18e84808310f4077839d008101560778290808319bc7dd403f81de10cc148403b8c12) (ReplayFast.packedGroup 6 0xf8403e814304ed09c61228e2083eb022c1c1814f0116327413884991722144442b81f5054631a2138cc9d048a022c1c983871a1609c42078dc7029e30ec6aa81a9053a336c7cf8d41084e32f42b18c3d1d02359a213c2451ae209dc16c80a9001a3a042134d718ac60ecc61ec00d1879336e045814f19b5359e21383b29ac33abc1d94c3d85aa30f26aacc9d048a022c1c98f42987732740458dc7029e0a7461d84c719b530ee1228c3b165d35060048cd5187b32e419841f583ea086a2ccc2b500f909c604583831aaa022c18b8271193a30f42638dc7029e342c6a085111e9235841f38f59141e141c2b283870f8a09dc155867318ae15fc2cc8f46987b0c5c266855d187909c62b0827107f5358618b83f901be2e4a6aac08b029e350418b8dc71be613442ae8f171edd350614e86c69a430ebc1d883491f26109a688c00d1229342e1c7808a9a13157424d8cf7967e0f2a679c29d05812cfe0628b3e912309346fd88911ac5336e151821a90333f442df8818993b053c3634c5b8aba13241fd4b978996131c1fb80df04e23d6404344639f7e0f2a1f7c55d07de13421bdcb97079d053e045814f034e0c5618b8edd062a37cc28b8c5b06f601f41128c9c86f71164231837a98b7285c2ae81a7062a0c5c61ecf1717270e4c03e43e38e021004381414f81160f8c1c7814e8ee70a8437e45198ee610043b143158a320c542694713848a186e14e8c3c829f0a1c0a78bb30e0d053e143814f17661c0a0a7c7130b0e0a1c30d81a70aca1124201814f17262ecc82286aa97273bdc0d382a50e022e4c3824713850e2ecc3894b9399da316c5c9820e99b30ccc67f49058746241230dc08b0c360f8e1c983e297670a74621461b834e0a1c30d8bb3048a0a7461d461b834e09d4122861a9767069c143861b9e421c0c30d870687c731246e38ca507c3051403e408b81160f842718df881170f8427384e30dba022c1f08cd9034e0c5c6f98fab188e09e44398c9e81170f8426c84e30f32022c1f084e309ce1b721efccb51839022e1438cdb034e022c1f084e30aca1c3c12282a3053a09d413c86f50e7605042c680e30156028424c82690f3e05cc0f78e91070a1d32106c0a30211053e1cf820d0896157c1ef40d38612034c1f1410d829e2a92045c3e109b2138c3cc83e109ce138c36e83e10116138c3c3408b99b610e404581a707c2138c2b282870e1e091414e827504f2310c64f82bb015202ac1ee8253031605fc05f8bb306a218e417a865f05c205a2045c3e109c61e1c20781a707c2138c6648cdb021a0554679870f048a0a7413c8c430152327c4228253163e028404588b099e7043412b80cb1c1e1d7a30dc39b0892100c30d4ced8ac2250417e8d0a8c370f7c2af8b2f04f20aac0698fc687bf15b426884cf0612141c1ef861b1541336e1f08cdb09c61afa66dc2a507c23366271823099931e1c201876e993f069c42281e698ef115c09445ef889a17ba1f0c3e10f212cfe05f80168f672cc426843e189ba1e3427486d70f660f8463b8b3e993b013c58f4c99890e114c4834c3988021d621f0c4e918721b5a106c44b073e09d413c82ab01a60f82088c1110419325e21e842f105d30e661c8e2e991310346a68d452062028c052849905c130e60d38245053a09e461c8b3e9907121c22ec45d120d31de15d890698e306a42684c5b874640cc1e782fd05ea0bb400b8a43093225f2291c52300f91ece3d98c53854a38ba623ca171dba1264622c36f0a512416482867e967f069c13d82751e2a2cfc77b83171282038c0268073163e079c003823c8f6722843d94c2587de158a450c29d1c5d21ce06e891e908b312477b81a7009a013c4a08f428f6715942c1879109d221143d988a110e6163470b48458d7221143c88c251c5e1e040d3824504f2311413a8c4919c2013c67885650872311c32a8fff0c0227ee2c489fa98930c542918e52988f3bdc0d3824504f205542c18b1f03ce089c045891f014202b406e88b1081e0f3c18f8e530a0e14da622ce2f1887069c1228c3d84ea30ee13c8c3982820b02563c0a1116121163c884dd0b0630942b28de5158e21142c48e16984b1e442748c250dad30de1518be0984b1e4426e8e2f048a1e3424c8c21834e285c60ec4731ea5304615784491aad285e0d38a1697c32cdc634874690732ac421e88388f67212427487b297b710f48134bd39672158a5e4c3ab16492f1e05180c88033101c00c415b889a056a5e2c3fd1ecd2f0e0f78e2293cf111c4f3469983de3b6a28fc51f00f90dc628f869906e233da0b6c16d03f92f060a68bbb80be2bf20b7c51302dd2ed62378ffc8c4303bc1cf8620883b0cd41cf80ef1cba10725d9c2451a5205cc0c5817f12020d4477185628c532bec13446218c42368a0b7c16f0c51070e0e185a2976318cc3238ed4975b0e845924bab9a52062c0bf8ba592020f2a094c1290b4104861d18d451f6611440904ba39c063ee2119c23300f911a6234807c974311742d2461f88d2187a07cc34101f12e660a083fa8b6f068c00b408f83ca023c0f343518b6e0d4216cc5b705b10b3e2db82ce852316dc14841298b6e04a2186c5b7061901562db8054972f16dc64c40078b6e001a030c5b700c1015e2db8056972b16dc81d4b938b6e40ba557c5b7155d2e262db8c8896ff16dc73542258b6e)) (q (ReplayFast.packedGroup 6 0x33fc50786a11e463fcc602843f18a6324a01cc03707de00e4080803707de26b40048387062603cc05480a101b60e4c035815681e70c4c61083ef006e040407982a116c226b4009840f0446340c7a68e0b081e26b41c9835d1e22326c59d8f6d1abd03ce189803707de26b40098387020225f42368b611842103c1118e0b001206c41358c0516f603cc4404b7b80d60cac2ee4313820200dc1f782a106252b1e2498f2a86272d844d680dd04ee00241d6893f0582326c78b83230ab104061f780370072160c01b83ef135a00241c3806f03622d841358101081e0c4c238818d0966340c134829d0aba028405182771f6a326c195857f980a1772189c101184200dc1f789ad070e2d8418945058b8614f2189c40f001201bc0aa801306262b1c3504313881e202c79186a10b0e088c17282870e02159432e86130a0a1c0a111c4b91ee619f2080c03707de26b406e810108e2063480b84b2820300dc1f789ad0012004c06e893f01962e842498b61070e0eb40598b7b02022b0407d880b0aca15fc791827704f20aac3008685192611041c98e310626088a5bdccbd04ed17765bd8b47177217745eb4c538aca3312610c03707de11d65b0849118410fbe01b83ef08ea344c24b82fb0d8e12e40ca8c8e88eb1b1c15286c7006e36940c88195070e01bc1f7815508ea103c0c28d911ace36bc6298ac781522b1a6d7c6a709c21aea23ac0370d8e36940ca81851b220fbc5b084749b4b00dc1f786c71b3f12e417f8de10966323e6478cea9b23245c51e84b09b0b03746754d7181ba3cba6b3cb6f09c21b3c20286d49aaf125c0d58b2e87df1b1c1528037070e2d846dc8b3d0d8e0bbc4888fcf1a9200b41f7840f1c1605542488e9f014a02c4458823493af275c20189da9aab0c840ee82e89a4b1aec0a687829a170284063802f19b5003e752800e99d7157c20f4cdb897212cc1828a3c991f28f406d829d03560b045974c53848a107a61cc911092a255a23ac0dd083f09e420f81aa86db0db423a4ba192820c321f7c4911d3e3cac75b83ef04f12e5e64580a496cb0aec5d048a198721da201bcd0b006d1d2635c874900be1bc2407c75b08021daa09dc43b101d047619a811c806f00dc09d82a51c5e136461e478f83ba0cc239ac70b05461bca045c435086e286a01bc7350f021cd435c8583006e1cd404583590f1e16240a6808b0aca3ebc220847b0b491cd609d84d90e6a1e0a3fac47b0b451cd601b84d90276228439a8aff0fea1aea57fc4030ed51fd6045835909b204ec2b282870e16091414e83870fea05a470b47f58b960b8467887f504ed228626c813b16de055439a840f0d76159457f4735811600dc16dc3eb07260b6a384cc8b1e550d6623d8e68806f2e5c3c08b970f2a336c647856f172e00dc3b48c530806112421c814d19d6355a01bc037172e0d6469580c31c5d0d6601b8b9702aa160c35c814d050e1c24151840919521cd43788749055e017c5f98b65196e01b201bcb970f022e5c3ca8b970eb22e5c01b88a10ed20d64629cc530d710d660a6835919d70abc39a4037806e336e5cb88a0806f2e5c01b8c9d8f0210143ac4037972e1e046478b970f2a15bc1438037054a1c2201bcab1050e1cd438486b9055e053401b8d570eee11041228ceb04ee32f46a94c8f972e04ec3c64c7185da254a631c2ab1a492e5e26c813b0f06136409d879d0b0604ec26c8b97187b0a1c3854b97854a1aec2c385651c2d2a8614389448cf716346d78c8f0cf527ee00a800d03312456054827a915310fc50c487d8b1a27ea1b9cdd306e60fda2f9c3a918c50fde1d18fdc879b24042b1431d81be051a0fac0731d8d053e2ae8d3c8277327412281f50116053c18e80c5017e2cc42e585f3079a0c5c1d0840907ee0e3c09d45f3818a02fc59880c3048a145c48a85f3167d0c760a78c9d048a07d4045831d194a11ee15d8880863b0c742e5847a863b15741e78329063a0bf46a28b311eee0f3223dc3cd062e0e8420484cd1b522e5c26843cd871e11b20a7cc9d048a07d40a7808b079a0e4c23d80c5017e32e4598887d154240741988c3d1f3e170c13c487d818a02fc59882ed063a31c459f447b993a07d46aa83d101160e1c0fa8c9d048a371c1e68cdb029e0e4c1c185991aaa0f3c1d089f3071e0aac2b283fd054a301443e847b0c4e22a243ec92f1c1221f26aac245063a0bf46aa856309a206a44804d558652131a66dc3a31ba60f3c09e8d2b05fa2474054810105812a861e2856289cf0cdc49744c7893a34221e6c08b1b8e327412281f5029e0e3c1c38cdb0a0e144429d83cd0812131c7cb81a90b96139c06280c3122a2cfa2e5c3a30ac5139e5608563074e0a8c14e82a50b9604247a3856509ce18043428c051541139e0aa892f09ce0a5c35344c799b6131c59743cd8116336c4408c9d048a07d41e68563074a35546b38b3e9aab07d464e82450116336c44083cd1aaa359e0d4820e9aab07d464e82450116336c44083cd0ac6408c48043cd848a157424e849b098e2cfc13e83cd01b60bf448e4cdb99b6327261ecc3d03520c4418e8b3f07a130f626784d30aba127424d8b3f18790f861c1839307c135060778dfc90fb139c43e4c3d9c1a0c741e64c3b9202290a440c3831725109e18883b31e3509c64408403110907d60458383029e09c40fa808b0726) (ReplayFast.packedGroup 6 0xde415d852900c6022a294c645007200dc37a831305d2177c14383db031a0de415b818909621224294833319221c3430284dd12520cd44a64645807200dc17483790c2f0aec03145298e1a159469688c509ba1c3a1edc6f5062600dc17485df007215942fa8e4b0972022c17282ff0a5212cc14e8d29054a185c2628a3d016a05a406e8d1b0cf2191430a844107b613743af4529850e00e437a8313006e0ba42ef85f51c961c3430b858909720bbc17f894105ca022c11183570732158c51e80dd0c8a1184415870486bb14a413b4313806e13ac174c287006e0ba437a831306ba30e46c2895686bb00dc1ae82ff0e6a037451e84b28e6b0ba401b8ceb096513860dc84e11a490c4e4b083128deb0b6c01c42e9806e124418b8f2b05d206a448b8ea312ae3882322c4b3135a31fc18f8e3087b70f6c6fb8a1a8c2f2dbc26e860e8117191426e808a86f30de4294c0dd13590de625c8181172a09da163c55f1e5d02e61f58d01010f08dc03e405785e6021a01cc0370072015c05c828705f6334c2388379058e14a2168c2fb05a114a601b805701720bec238803904610dee512843708622a446fa8a8a85a3348c25c83a5074e0c2a13fc437198a183205cc28700ae00dc13f8d03031a14a426e80b905a224e205cc27f06f614a426e803704fe334c17280571a06063414380b9128a2594200839b0b0e1bd2294c03704fe334c17280571a06063401c8287017224f44b689470b0e10041cd82f71f0224b213fc0390a5209fc3af84dd0eb509fe294803700ae0a1c05c861709ba09fc385880f0ed6063469482a5073602d45ed86ba8deb0bdc1ab843b1251185e29480370072015c14385650f321e943cf870f031a0a7437a8f3b0e750dee01b805705a3124c66981a705d20b44239837a8a53015c01c803706f3069c6c482e906f214a205cc03700ae00e427585df0a4a02e4143861709ba177c3ce87970e161cd420583850a160634151829d1a520a942f781fb0e6e1aec106877903de03bc5e64617806e015c2ef80b900720a1c27587990aca1c3c3a5818d0c2d1d2e3af842f087a1dec35f844d1e2226b22f7ccef1cf217ba37ac75f0876392c3a646178c2e19cc32387a50f3e0d5472583330e9a33bc08e877a817300dc02b803909d602e436ec18d07830a1c38782c789ba1c2a05cc03700ae13ac2ef8e4b01721374163808b811628e421d8a6a858f09fc5b785650ce6197c62b85ad0f3a15b43a587830f2e37442858d51058e14da13fc5870b122bb205cc0371c9600e402b85df0aca185c322860f017234a405a86790972185417283c10ebd02e601c803700ae177c30b827f092a1594143896d12aa24f47258645097226b417280b912fa25443028c6c817324f405c8d1a8c8b19145378437143d191621a8eac8c2f161c2c48af68c1f30a43af4605925a1c3419a89508bbf124c6818cd3158e392449f830b15362bec16a824d08a913ae2488a1686f72cf4185c93f031e005a02bc03700ae0c2c1bd84eb1a5e0bec2068d23097215841d2867d03ba04c6098827889d70c2c6a4803686f7368401b430b80720c2c1bd80390b320c2e18584e90d9e00e401b80570d8e2cf40ca81851b221ea418584e90dba12442588e4d048a0b642ef8ac109d5177e59e81850922065416c84b106e2108414e8dbc89d706141228491032a0b64152880909770b941228e9f07320d5a185c0370072015c3638b3d032a06146c887a9092212c4726824505b20b947e784bb094a0c2c0b9856503aa0a943d286f50e9a1afc2c3821086172a9444e88bb111613ac36e8897073a10bc2ef86450896183c30286170c3a0c2c20c47a9958e0c5c6ed83810a511b76367840103e91b6643c843f0f55111621d87a886f713a4270879880af0dec02b80250123024465c431390d6137443640578d8e00dc189803900ae0bec25c819119a61b6422282a502e6159436e84e909c20754574885111ea292c2c482108dbb00e402b85988db334cc05f8c38888b12c422285dd8abe157479780a101c605046ab45998db2137436e431380ae0dec01b86c7048a0c4c1f78599095e30722ccc3ef081e345c33e43ef848a09e41f0c0dd18710dee189803900ae00dc36382451fee09a424b82790142245c25c436b8b1222da1aec4b9006d09c613884e909c229e421a8aca8627015c01b81ab092e057c01c80571fed09fe259803684e309c426e88a3086a221a138c8a5086a222a0fac76f09d21b420ebca9309d2065e13f8270832736e401b418392023a7a043c491060a30ea02bc037092200e413581f5032e060c25984b103260cac72680571a923f945ca83291af20e5c6ed82e905b202340398f792016021c56380ad0162382c6028c310bba075c5a34197806e00e40cb41f586d60dbc6ed41979c9a124459e84b11a923f946aa82ff05de0ca46ed82e912820dbc0d48529072e364416c8197158e02540fa900b04ae02947058c0501622f5c5fd8ba700362d1a01cc38f0071088e143870082030024182810119b5055e219843f1459040678e84b10aba0dea035c3a1080e026201cc03707de24fc4d6800900720bec480806b01e702f41e7406b806e00e41f782fb08e226b4004893f120201ac68583ce80d700e401b8b6107de26b40098d4905f609dc6d58a9f055611c4669838707060e4c74083e10b32))) (q (q (ReplayFast.packedGroup 6 0x20ee42884d91091207e2198a1487f30e041fc85269027204c21a843d1075204e5358439103d04ee4098fe902751f4643087d108761f3a430c43d087e2482408c861104210ec4084861887a10fc50e41838306218241fc4050802250a3f5c987087e1faa1b5c58706d512060a684808b87170c411843914dd170e21a843d107d149e29385d687f30e4418b8cdf08ae175c20585c307f1218e2ae8e4e90c3287c21f882282230e0c1c983a102211fd62048d30828f0afc0aa81468e830bf401783d08c8b031c00b82ed06a110ae26c81f8857310044d04255864a0774269400f801e0a8c17441f992f6271a007c6450fea003a088c4090a3601f4670846b07e9003e1c7800e81f7017c0778b58801f00dc3ae83831726003c0888383070e19144d68013069224fc0fc80fb08560aa43a0818d08e20b940b4880b006e160c13480b51a363bca07dc255057203ec14d442b8762119c07e842a821f22b40878abd1779146e60a851b0b4520e62c6858910e9205e4618a190862297a36cc6d9102d13862a585730ade3a6c2708988905f0ae460a44e1917e26e2080c56f09c103ce080855d01e628f23a0c55f0492092c48b84b0801f1d04007480d806e2032007c38f001d205e454881c90273fa440f480d936213644d7400f8c8a003c3fac11105f611c4174411182221f8e01b82831b91003e2c1800e8f4b29f42028ace801f1e9401b800f0fc51fbe42a8b4f14f91f8e14e8912801f0e1c40585870fc61e9408880370aca0a7472b89090fde180432e84d90d0a184c48589ad1d92004c007890f108e110422384231ca91fbe141828712191f8e3f187a48fd326545a787ec8fc700dc14e88668f5326c420289948f4b160c01b874b006e04441c387a5101615941418a0f0c021a143d48d770a1e1fbc70b89b28f53007c70b899c8f4b283c2b2879f0506385c3f6479f850626c23ccc2fd05da252a3c1c31708120e848048d2a8ef33aac49a843b124903360d280cc8ebb0a94703455b85ce156a3aac013075633723a6c561049633723a5c2830e5504460888741854a0ba2088c38f02220e1c01b82830c47188c21c843f13091cd639a88270876205a39ac43d087e288a387c2830c091bd614186dd8e3210f43564039850600e44c884390fc91b6621e843b10191b1e0778a5c822311dc0888037170d04461c782e9053a00dc0fd82bf0506044416182c902aa1c5439286e503de2f92088c565050606b450786010ce6197c2fe85db0bc60b2c0a689b712ee26cc466829303de0442322c0370d91188e3f184370fd1182e54a883c8c0b18144c1843f0fc9181621e843b0fc5111636c843d088906fe558883914d1028e05181bf1109166621f893a8a5316342c48a0289c315c42b989a2897710c421b8aaa88f7110466c441f85061c9a1e0c3c1102610c441943c1887e10cc51841b788a206dc2d243bb8882085a174c0371c0d0a1641784311019072e1418720832710cc515418f8b1a16245054183887a10ec40941818aa20eea051c43d086a1ec2045c43d086a210a01cc43d0c1500de01b80390116072c17d818308e2028c0c0818f0782124477b8c3a830700dc01c81cb032600dc0458fe3030638820e5cb6108f6220413b81430b49060e1228185032a060a0c8c287124d028e0458fe3006d022e01c80370322022c1ee83590dba340a045c191007200dc1428245031a09a415284710062032405082770576241c01c8191050a00dc0c6824504d20a9423880310192028413b82bb083e028c17282a320060a740fe84b30aba02d40e582e9081e382c72581f5011601bc7da8b6902d2346c47084dd11c910862c6858911a9107e11b851b0fe90de62ae8451206e196a142c1cb050a0f02189c0130cf90a1601c87f5050a0aec1c9851a850b00e42d2803716c20c4c13b427181b609da0fac0970479072e0e58191006e069c24884731dee0c2a0e5c039193e06461bc819103270a242cc4191832200e401b8b210326404c28e8cd30cb60bdc210419380721b1c01b819116ca124417480ab17d60adc2c1803700720ba43638b3d032606445b283791f9e393415282451d3e2d6c1428169092202ac5f582ab02e612ec30241918d8e091401c80370396124c6818cd30ac606440c282ef05ee2d6c14e81f703af3e3405d8521068d072e01b86c7048a0ba40fa81cb03ae158c0ca81851b2202b420f41d7832a1254257840f012219f20e5c6c703ea0a741bc81d70546072a0ebc55d1fed072e01b86c7048a158c24b81fd06f21b1c11d82e9006e07d42078e4b04e2075c2b284b905ca0a9401684e102aa2da45ef8b0917da19740e589190c2626ac43141f58d8e091401c80371d3e07d48098d0319a60dc414a8b5b05ee0d1a0fac0370d8e091474f852903ea1f145ad8b3c8c0b15942c885e50bfe191414482c910c221bc105888886af029406441f5806e1b1c12280391d3e0ba459e8b5b0c0a0adc0b483790a520e640eb85651b720b9433c83570c4607d402d875d0e82312c3aa464585960a2448c822d1115181601b86c7048a3a7c59e8195030a0f6c6c845299c9a00da274c3fd06610a16404828487b702b413b42858db213a41424379807200dc363824508f62e342d2841f0627050c44042e9806e368401b82e907b6060418984af1e56245a189c0390dea0c4c01b82e90bea) (ReplayFast.packedGroup 6 0xb946a58d31053a1c7405a88e50e291c5e14187210aaa0ff43ae86ad0e8a10fc21987171a9a1c723a2c2831c0e40d408687230aaa1c6c201871f0e9a0a8c37246b18b7e3f4421987448b7f1ad42df86b08e9b0e341c7841e8aab155436447258922370a36ec75f169e1afa179c2f31295155614187250506155400785890eba1fa4703810d0e9a368436e47e98506381c08687f10eba155400785890fd2199431a874d0dea00641728dc119521faa3f8ce07021a0a0c3ae8589001e22943a647e99b8a1c8a3a6c0770ade1c8a39ccb9701911aae3618bfc8c0b21b41c3880a88d71d34187894a88d311ac23445558aaa172614187248aab1624355800f0506381c08681010b0a199433585ad113a15543ae904b169e1fa439c85c90fe1155644e800f1c0e043408085850cca0a0c355875d0aca18142c48b4f1dca1552302c5890c0a1802486c18d1c95227614187190d572274080800f0b0a199433382831c0e18ec39285891c0e0a945a986350aca1c846e0865d05ca2294219840d1a961c7231dc2fb08e103fe07f86aa8b5715ac2d542d5880a18ea096c2d5025904e62c4870c812b025409c490b802625f21b2c56506c924262c48d0691eb159c7eb48e58b1a3fd23b2c0131a6d14fe29f876491ab15744b348cd87522aba1bec58906f922ee1d48cd6916f10fc5f1480f901e1e6a456c43b1d25046e21c811a913b043470347879cda1ae2397c029069d1cb621989228d4b0a0c38a461f8e5a1004397410d85460432269ca411b8228dc4c5437387ee0d2403d80d106e506de2b081b71f650dde33a818f80620c1a086cfad031e043412281a704ea09e40a08cf3034e09d413c81410a2e371c26983770726372a24dc561074e0e9448f826885d7200469141a5874236a477580bf1649063e0c7838f0219063e0d2818f054a00e212ac2eb05f22c8a0d2c10d031e0a7465988b6831f063c15288a4831f0a743c1810d08ee003c2b28a0f031e0ff43c083870cbe0a0c31c87251b4e37040b982e507a2031405f86a5166209240d2418f801e0a0c70a872a821b1e1c12281a704ea09e40a08255001e063c24d80e3183a0a940088009014202b42448d2902e6227430f821f021a25a43c8489d9a120d441fe889d021a1614332863511761e4244ec2f50439126e24d861f16e62eca30fc2a50b85063e3c38245034e09d413c814104aa003c44e861f043e038c60e829d014212240c78d2902e6159403b865f0ae218e42548a988c3f1e1c5d98787048a069c13a827902823bbc06e861f115922763c38245034e09d413c814104aa003c107849d0936038c14e8009014234240c783511a520ff4172817300ee321c2b88a98893709140d38279041e126c06e889c8f0f095420f477b8ef610b43c348c596620f32426c84d08662ad2421c245034e09e406e8eef123d208653684391041113e227842d0866210a45dc489093612742538b3f12b522b648f808e913b247c43147e7913a10f421787e6913b263c21987e490c70e846e18a2904d2126c59f425584aa218c5d9401d98462f645d48b7d003a30ca30dc1a70c35218e12a8245034e09d462482790282372c0278097163d006e5ec8ba917fa006c5a44255854a095242dc2af1c4d1ee65418b4f10b5095614e8254898f227403b4255898e1bd412a473991962d3c3dc4255915a0e142b28739141e180432a88ad098e003c45d83fd117e0c5c3a688c51e060e0429988630a0e402412a8268918b0c5c66a838110c6337239cc8ad098e1ce41c2800f11760ff408c88bf8506052a456c4c7007222b245bc565141e1804332800f050621846df874a85730a0c15c48ad898e003c2b287390c02199445b88bf115a230e1418860915b0c5c2b286010cca003c2c28fa90a9615cc0b987191a3a02d413488ad0f6d22fe2b286010cca382c44e8584916f327445b85849177159432e86310c0219942c285490ae622dc38c8d730e2d22de2b98720915b141c6ce44c7854a131a454c433087e28ba263c29d098d182e54a860b087e28ea263c4c71152348c1b0855d0ac20e9c1d280c5002e247c0d248a985fa0bb44a58801093a05fc0d2480185fa0bb459f8623920234f2210c58d0b121084582880100be274a263c00f0aca1ce43118245034e131c13a82790812050405580e30aba02fc69483cf02e60b9417a832d063e07a472982270a0e375c29a892f1b15188e00787390c461e0c44e8077114b0a0c35684390e3d22762b885730e351ce62c685890e71188e1fe84c70c4506960d281fb02e1131e12281a7098e083a311c62302fe222a311c3fd113a188c17283d10d4b02fc0628d4b167e240459883110d4a0b8a451c3c9112e0f42311c3fd113a188c3c187808c471594141862316961c9244ecca31a9e225e1d28b3e91170694444c1e503ce013c11e42e9940a13644fe400f85d200dc141800f09ba1c8c01b86c91f5a00dc00784e303951e0677f8780910f1d6421e86b8910b0e94488487995ca136457848758abe092412589171d7d21be194848690db102c63b400f801e00dc20f4369881a352c6a683a306d23f7c176834890d737e43c848678812407241dc01306911dbe0ca8cc2850b20ec26e8fc883270a1421f8192843f087c3b748618e3e101438c42b990c20ae44c84861880a100c4c648518b12346a424c5890b9d)) (q (ReplayFast.packedGroup 6 0x243c1e882a50b7a0afc0aa8e0b035a2ddc5f98b9d048f04545c34053893209a40298561009a2c8c123831106de24ea057c727015e05fc0c5826106a2243c20740af89321c9c238829d057e0a8c15282690b8e09241b2899500420134193824712960554266880b135e141c4f980af0c021a140d68b5516a61fcc72c885e8e4f11c415182a5053a099c3938a25131228ae4458a22944b0a8c133832f138b07d40f5472784ce098c15182a5053a126444587271446014c0278155047a01345e98e0b1389014e0f5833112e2014a511c0c513dd1c9e151826704c612644458727132a01345e9840e932b12640f58995081d1c9e151826704c612644458471054a0a740628901167e0cfc3934a1f8912261a27bc4ff18d207d40f1430589ee13ea179c30505e513ee27d8f4e943b0a8c14e855f049224e250dcf791355286624d83ce942b12647a54a0b93fe07bc4784a05857e403c4b443e589460f920b3c075039208f40b381e294071e843a78793115a1d82158ca81151235fc53d41c7838e1ca415887a68d1f113434749ed847a06bc0f249d38f421cf43c987a717861bda4e2c2bf1abd26764ce8c4091ef281c47b8aeb15e62b346d889c4938f3cb4509481d950220744f04981930238ec71e42e38ac20b8a4ddc18d1e510cfe79e833e8a5701d42954913922607aa4dbc49f1e6d0dbe1b78397009e0cc24c0ca871c5a2a0a3f3c5871d51074614187e6803f007c21e81d0903320645328433104910ae4ff8ae315ce3c4c56d41f996a207e4215848b130e161c2c68283130125ce12489b283a3074415782b112e526ce0d781e693632b545538a5515922a224d7c013068a0b3c7dc48d98b0e1634580880513aa017c46c499d933a072a4a6c8bf0dea1d8421e86c0917f06b41b288bf01ae1cf43d186f70e521e9c3608041048608b47398661059e253410884411a321d3a45fc8bf083e3ea40e547218e42071e3d1879b038e1e4a390c2830e4121e67398d7c813b21e404e49ab8f421cf43d186f7183e1e9a343c6f90dd21bbc34386ea8e970d943a588c305161ca476c87a68e971d2c39487a70d82410c3c4474b8fc61d2a4b6cb0d00ed21ae4b6886b13471e6c26b87a290d7138c435498982960a2c4c449a19c16357a0a3c0e5041a11b40a3499d89c6107a4cac317180e13323a5c5c10e95259e039896685d72404175442b938210ac5a849938916261a395cbff059230d2393c98b167e127c2b142b385661e9a391caf3159a112454e47218e4e1c8c3908f950e5526360a586209317052c49889898e7a1ca4121894d829606b437b873d0f261e842b38b8e848f091c4a58f3d1299261e2b38e7092fb36345c341cb83961e4a4bdc013126925c6039823c92db0afc0aa81ad17ee1b0c81c87871f2a34924b4c46d180a30fa4b3c23d1b2d25966d38d5915d518863d086c10ee21df439e87930e9e188437b4961918e409a3c2c4ad1ab60b9c525476d8f0a1d743b645438ee21e243b087930f361d3c2a187a292b70d141fb49558a423ba24a8c58b0b1a27c24a6c55f067e252a4a3c58b0b1a27b24a2caf51d9a2b8a491c92300ed250e7668c871492356c1738a76927b04d429a493b86221eda43cc87909ba138c56e493983ee072249ac3451f712486407892090eb1b640c1813b1f2a1cd2020c6c110ea1df4394876100821cf235acddd087a10bc35a4933881611aa496c561028a2e6219fc33f0a0524a66ac8792924f0cb40f444d19d1e109222fc3110cea1e3c26843438686117a492c2e71509248e0df8ee70e31248655c8b5714f524667738d5b0f2d21064208feb1aea110c553491386de35e210ec60b043a24c46b4892a8377305c0dd8c32813f087403b4003813e000a293c5d706de149a487c49911b738cc5e48016915312646e1489d892217722dfc5bf0d6222a22f8c5f111fd21d63b8877d08961e9a430cdd5037920fe2b4821083933d3c27f41bd8ce213fa0d9c1c903662cd40de8c0c8393304c0e48c02907b00c41ab4835820201da413c013001a0322411c5691ba107060e981cd03823002171c55f05c50ace39482b30e79039e7d880e70b49208643f8335113d207e0f78908903b07bc4734819887a10bc41a40b789ae122c05b4807881617ba3f8ca630866208a25dc4bb145a10b451c46ff8dfe10c438247eb9032207c40347e9904e10cc533472d9a9a17ba37dc6fb087e1cb23dec7bd087e10c43e047bd8f7a10cc46d47af96ca1e94228865b0f9a0dd41a487df0026040a3d5c7af085e1eaa3d2c2b700fd155664b8a5f08662072214c3a30aaa0b4c21443679aba2cc452142cd8ade15b43d2404799fa3b541668367008d1f4e29f80768f9f0b0c29a47c381de0a4a3afc0ef1ebd1d762b8840300ed1d3643a8d3489c3138403b45c78b8e09a23a2c97312ee25e416a89708e3b1f0c4c94719904210d421e883c8e2f1994333863511e918261d486088e2b10043bf46fb8f9e10c43e946ad88fa347c51f45c9907e24cc20189348aab0e8c7a28dd28297172414185550e2e1c64430814b0b121d743568b4f0d0a0a1c37d886d0e5640d414e810d071e1c543918f130e4d1c5e38b8e070c7640d238bc2830aaa0ff400787210e2e1d743568e07206a0434391874500321a7c172872b007626ec219833319de1c723a2c6ad0aca1c7c452814d0076) (ReplayFast.packedGroup 6 0x59e54088e713c22d8c4cd4147885e20da092c2ed167d01b610f87a2804f12646348f1909fd00862858aa28007000c010874d070e009a029c55f04d1009e001838f00da009c66a832b054a009c0108053053a0a8c072817f123e2a6c4db898881cb25cc134406d8042126c74b402780060e1c013800308e2008402982a3054a0a74036838f057e06b446c836502aa202c09287e30cf2174c0724125973e2de41238bf680db068411b806c81cb1b043c4874f0dee2d3408d402794320086152802104ce014c01390030105009e010832b00a600841e3826703ce32844d9402180060e3c15280272006209c13380030972014c14e82a3136601340ac8bc70192008425180a4804326cc0108155057e06b40728e0b081e25f2072c32f07060e1c1928b291e6e22041008346804f000c1c78267000612e415182a5053a009c15280c50546000c13380bf00a60a74072832f1b56352c0a3888081cb07ac0f38c4d011f301c0de405380060e3c029800305460a9414e80e5011e04940c68988824b0a9414e800301ca023c02982a3167a2622072c0e500a6000c1528031104e3eb41c3830681cb0a940298003053a0a8c23880e51312023e151829d0a222e44047853d0426092413440e580a6000c23882a3054a0a748018989011f07dc5c8405380060e3c14e82a30006007c6a482a5004f0e1c4c5401f893214445c88c69099d000e00182a5004e014c00f814b011e05cc0c681c6811f020c124900304d1020e19589b2803f014c01382a5053a17140fc85c500a6009c1528003003e04940188827070a0c1a029c027054a000c00f829d057e0bd4029814b0a4a04d41b48b51162a3c24159405380060bf400f805304ce05fc311405380060bf401381670249009e001801f06560a8c14e8053004e0dbc0bf818d04c22bec1c28cd4804f007c02982a505460a742e2802702fe062c130890f06c5009e2e28499003e014c001829d0546020c134856106e2115412a82d3004e079c0f589710b51020e2e2849905460a9414e82630062209c80180c9060e029c79b833b03ee13fc78c81e512e2023a029c00305460bb43cc880102fe014a00fc29d057e0a8c15280830396007c0a58525026a2d4458a82b0803f020c14e85c5035a039414e82a50106072c2e281ad00060afc1338031104e400c183900f03fe007c7058968803f000c041826703960a9480181ff053a17144138031060e403c06480a70142098c15182df009e007a16fc9671d9507fe19689b283970a94001829d05460bd417d898b00060bec0ff82a5053a072c041886b02e604920ffc00305fa059e13180bf078e1a2a041cfad01060a940b3829d054626220b3c0030106059c14e82bf054617140ff817f0316098450a890f05a6103c7058307068225a20ffc0030106059c2e281ff09320a7415182690ac2115412a82d3004e079c634891309fd07fe24c829d054a098c018882720062f4c183840f1c1628120b3c29d0359020e001829d05460a9417a82fb13160a8c00182ed09321e6402982670936158a029c26911162cfa020cb8b1d4a3f7200fc16704d1000e14e800302962d44020813508e20a8c16f4003808211c414e82a5000605cc1338a19003d000e02081250082000c15182a500a6013c1c2808302cf400c4f64083881a0f246a5855d074a0e04639900c80a7010415280830082000c151829d081a031405f83c9139215740b3900d060a13da020c00308e201040a58053143207fc0b98385140507fe029829d05460104134855f03fe0c9c026894b062224ec17183751c9d0c9e0a58b51057e0c9c0f54053853a01040a58b51054611c45078003057e0a94133805306ca0dbc0268159070a03248018153014e07f42c885f9099a13ec43c8507135513ee20587e086df052c5a882bf03ce07ac6348327943608f2029c40d145501060018471053a0a8c152805314320c9c0268385008205cc0bf8261121e22fc37a815280830a8c2388003054a0c9c1c28499009e01340298a1906ca0a7415f8269132a09244a589330a0e26bc4f981ad065e01046ef899d10f21462193c00300a6286423882a3054a0a74781832702fe062c1b1c1731299014e24c82a3054a0a7413182671116014c193804d009e032411e8995014e3c640f2432783d625c44834053818a0baa001c471053a0afc15182a500a6000c0a58525026a2d4458a82b11b560a740a58b51057e0a8c152815517f21b0c73989d28563052c5a88a0f05160ac4300859111ee1a142fc8d7709990b7e3cd87a70aea274a0fcc173003f1c844e0801f03f1000e238805300060a740d680e581ca049650e826881cb05cc3904003854a03940019003009e0a8c029826713d90396001826700a60a94041d0031365000e193826700a60a7415182a51b5603141e48d4b02aa03942ae83a5120208340018021009e08f44ca81e51b0213ec1b1836e80070afc092846d0362059c0d68c0506362fd45db8bd5168a020c16f8002864f099c0298471053a0a943938327081d27263388938864f400c193874b819201344d94327835a400c05080a713660c9c1fd84410e95265611e84ff18d20792393c263018a02fc1e2868a80a70a94393829d0546014c50c8471131113360a588ff02962be45098b63139102be0aa89a080a70a8c14e8727015e014c0bf82610316))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e0b480370aca197403b86310a92072c62784a689c70d8c2e583f704a6068c74344cd857609da080c039006e040426681730572062c0bf8053054a09142408901017e158c2448d2b095213863bb84330d7112a627084a8820313340c581730072014c1528037048a0d8c2e581010562122405f8a1905ca13bc26e84e709c318e433581cb0b0913760aa8fa70f0e2c3426cc1cb00ed133601c8053098f091469484c1818a02fc240c6710ac6083c0d1890080a70a9402943bd9e26143475888d286772b745728a0111e63fe45704325864a15bc2b6879c864b161433286351231060e15c818318ce205a15ccfa7037f251c03b856f0f19060e471842f087628b20adc549130d014e01c8245037e186c029411b848a403c1a0826902fe3cdc2ae8d271a3233c408d8f6a80a70a740df8039006e014c4f986b501173854192807680a706fc01c8053011615bc2b68a7d087a2152045c039037e014c01b85850cc6315c04581831ec633c4205815a830706fc01c80370b0a1994029858f030612043f786650b1e1b743318c570cd616b415c843d077a0cea240c183007200dc0df80530b0a19942c786dd0cc6315c33585ad0cca163c2ca82b90f7210f4789833a830700e401b81bf00a6161444386650c6a09140c1813b201e0d04134817302fe12a4142c4891e6d060e0df8039006e1614332863500a6356c0b98d29201e0a140c14053806e014c70a83258ade1e720dfc039048a06fc0d38279021a147413a81410932135461280aa837f0a7401c81bf0d6a0c4601b8565064a19946e285850f1a15242a3854b130e05cc69480b5204e1d6a0dfc4c5037e072e2b8856f0ed506fe0e58039006e1614332866b0c6a190c2d681bf02421c6440985950b8506fe18881bf05321b62188c2450622196c34682990a0e307409d819f08fb122c26043119026202c6ad900f0c79072e26283110072072c20fcb65120d0dd62b78ee686df152c81342e98a3e133a142ca9f0b0a198c62b866b0b5a0dbc21e828505d23c4c1578a8d05720dd409d42e998a223a2142c28513c60ba44ee436f953e16143318c570cd616b419d836f077b216c78982af151a04ec427837583f213d21b7cc510f910cee14288050ffe0ba62868eb080a700dc2c286650aca385430082e90b1a28044f180530efe2752045c5c310261fec789808b14e50c9631a86110c02153c2c6894709521adc19d410182020482188c039006e159417486651b8a161429485490a9615c432e85910c62184c2f2831102e612a44fc8ad911de1a4c56b43119a5202d426283bd14ad0ba601b85650c6a18042a7858d0b1221f425489df02e61abc2d741cb806e15940e58dc50b0a15242a385710cba2a5c4148a570c6212a435b853e839700dc2b286650cd619b430085ad0c5e16342a382e900a60dd44fe88d30882072c75842e98aca1994300858d0cda18bc01b824505d216bc05a826902e62e144e789f509021ff2174c9db0fee12044e541478fd210f40a342b993023ac446888e11e2623a2142c7bb087a2342141c7f1087a10bc41941d1864a10f421988de82432d94228865b19f61f3208dcbaf0b7504061228b6508a2196c34687cd05b237bc0bf8f6880730a741528003029600e45f0828502020ff408d841f16a6159414186a51dea1b942c98116823719bc00141018006052c01c8be1050a040434f8b53024213dc41a84331de9040601c800302962f8423e8285020207444368834820311f4142800302960a6438784e080730a940a5829d00062f8414e836f0006040408d88c3050a00e42b280770ade15cc3f68e170f3d0a161428283137a13744dc428589c6136414189c28237052c2c685470b1e13dc174900502360c44029c5850682361c38b817305ca36ec2de800b0052014c79b411b93ae100420289e482030a741b780030aca202c08082b9098e19742c886310baa0a142c0858305061c743d48745091613346b9898f13221f9446580ef023513364c18ee513090a16405828509c1131e2c5858d0a8e251c4ec82e9139a34fc4f542b9901641041fe82b90fc6138215cc58d098d0406080880b0aca131c2c686010cca0ae42c28285850a15941418e171019131e17482830e890dbe152814b053a000c5f084c7053a0dbc4528ca90fc613dc266883485d337a417444f78b1616341418974898f0a7426387830aca107c3f188a50d4a3ffc32a828318a21b92263c14b06de000c348829d098e1336141871f08061c6a263c7e3114a131c23ec58d0d490e0617a8a1886eb27d423e87fc81870e8c0618fdc86df0a9414e800306c6052c14e837106de0ff466487811a960b9445286a50b1a121457f879e86e30e8c4bd84990b96092459f87991a750dbe14e83a30aca04045a987e30b0a199433686670c6a174431788a506de3ffc47a82e5143202d414186ad12ed0dbe2b286650c021634188436388124102090c40d024105be2898f8502dd0cee2c58551077a2762193c51302df05bc2d043258f7e10bc3e0429988a21a3414c85a486230a0c4bc43058dda2d5c37442e38dde10e435442df83de1e8215fcadf148e2b6c5738f611565036642c80d915a10ace2c3858b15890ac633885ca84ab1b0421c8788848f29ec21e88528403291475841f98882072e283854c838f0b9c6ff8d72835b1d443b182d50f15) (ReplayFast.packedGroup 6 0x7dc04a80090046113c27f850118e6131e2ae83cd1ed633c4240cbe9084902560298d29053a0a9480181f7104e3f4c05a821f001a00dc06480a1012a31cc8088f370a023dac60382ab1712326c10384870d0d02560298d29054a032405080a7053a400c0fb8fd3043e003401b8b8b012a13fc1e68f6a812b404404a84410a0e301c11b82070bce3c2c2298c590d550cfe338833f002d113e60381ea879b32f464d84248783005c1a28b6c843f00341ac8052813f027c1938002813f00e40014053801a000c14e814b00720e1c19340398fba119c23282251f15003601c8245001a027c0294099817e031412284ac80a702640c5817f00a600341fe8901079604940068099031605fc480805307fa0f2204cc039043e091414e8099078205c60d1817103c90f0601c805307fa0034178cd29024a288a10fc039001a014c1fe8245043e0bc40bf818b028e1c2457d88a285e3003401c8245043e370c24483a10d3e0a9402983fd006e1594694829d018a02fc26283c905ca139c24081c302d20aac16e84d3094e1e1c3c885650c0217f470086f085bb05a431986390c8e197c55684bb10620f047fc87bc843f00e4122800d00a6087c178817f0203062c1e68c8b09460b5c16e81011ea50bc60298039001a09141fe8d29017e3d4c0d182cd817e031400b86751445087e0298039001a0ff404c817f0316051e1228481120202fc1e540998072131c006c039001a04340d3824504ea09e40a083dd048a33cc13a400d853a0a9404c800d141e00e401b8053043e09142b282cd02e605fc0a381ad089e15543ca86010caa1a14178444f941e1ad41f6cecd130e0a0e2458796835b0cf42518f58828f283c1fe80370aca06b42f784f10c021954342814705e21e520a3c565141e19743188283028e3b343c28a7e859b00e401b8053001a087c04c83fd048a34a480188270946158c7ac82cd06760fb410e433b8faa121c06f85b88507159439a879d0cba18c428e421f853a08020a3c5870aca087c43a81470275087e642894282e325c40fd82c1165e05c2006c29d0072026402983fd048a087c0058009001a0a942518563064a113c1d9421f854a00e404c805307fa0914192873904d205cc1658c770c3e3c344508e4709ee087a0e8c4a305b1026614e8098828f0b0c32b4099854a074401c803700a60cec1008245028e05fc0c5830d0aba0ff41668099020e19c4289808483a30a9401c803700a60cec1008245028e05fc0c5830d0aba05cc1fe811b035a11342ac41ad8c1e3e845b78c9d045a195c0d64147807200dc029833b04020ff469482a5200613744f982cd1272157404c87d508820e1428f81d10506051c655813a8a3f159430086850a3e1e7454687368a3f159432e86310c021a1428e8a8d1c7e1cea28ec7950ea2401c3b1451987da1f52289c009014e037410e8558859b27cc2b2881b0c1e3e845b782cd1d7214343b18ee50f15137601c8d29016a0914152803700a60cec10083fd0aca046c7ac8fc10912183c7d08b6f193a202c26e8eb90a1a06b2100c5190c3e391c10f880f1e26143410044f18ff2051c157887489c305fc1678935123d13762c3858d0aa227540e389e28677014c1fe8039054a0c9419d844f85960ef65b284570fa90b2e01b85651036183c7d08c9d045a1acc1de85fd0caa3ac428385a30b420aac22082cb029a1d5c3ba873301de13c21decfff1efa162c398433b9c162d944838e0a864b0ff433784c51c1504061fe878e80d719c400b86811e6d014e01c824500a601ac04fc1a7021a1264107406b853a014c01c806b02fe04040c5809f067600dc0b982b9054a0c94270433b82e60a9401b8245077a02fc227833b095b19c46e1433b953e16143318c570cd616b419d84a909122cfc19f83c118a21ef2227c03705710ef60b982a5006e0d441728d2b153e1614332866b0cc618d42d68c57057212b419dc2f11099027e035817f0072014c1528245013e06fa178c78d077a1e4204fc053074601ac0c5817f020200e41528037048a25ec59f809f1a4e3464678821d993609da04fc35105ca35141d1897b02e6257c20484dd153e1734497406b8072014c1528101006e091404f8a0f0a2601ac0458385089e20c4556885b0ef5055e178801680d700dc0ab8dc306760f043de822d043a0064035867509460b04554433b941e159403b86731c2a15bc49b864706762bb45048abb1b4623e2289c09f0072014c69480bf054a091427d833d167e068c6548f5289f70fdc3408372813f00e40298d29017e031408082a5006e09143388dc3013e055c171cd29067e2cfc0d1888882af2a7c0ab858507821a5c3de409f820200e401b8053048a34a405f80c50ce2370c54f8585054a256c1fb8b3f0682068c0ab858f09f60b8c04f44fb8746348c4af832b193231ec0f142e38cc6315c34b86f90dce3c4c37941578b0a19942b286011c2a163439f4101853a00e402982a5006e0914080815702e605fc0c581bf1202158c24482b909c212a434f8831155a0b8c3bd84f783de3bb20dfc3a30b9606fc0e5ce871fb906fe2e58d3b19162bea0abc1010072091402982a51a5202fc271803709ce055c0c981be82af00dc0ab81ca89cf34a405f80c5054a09141788b3f034632a412942f185e21a04604415789ce37140ab86ba89cf159433286670b7d)) (q (ReplayFast.packedGroup 6 0x1ac2e2817d0072003405a8325016d089e801845117161d2a0bec603001a0a8c13481a1028e1714261414780d6051c05f80c50561051e035812987463a5a035c06b0b8a0a8c193810f801a254462f80e78f4614543c9406b801a01ac05a82a31fa6027c05f80c50ce2158c1e2845d0251027e0aa84ac80d70a8c006826902e60634193849b013e09ac151832704d2062c0bf800d12a20bac51a82a304d205fc0c6818b03420bac0b9800d143201ac0a382e501ce05f4087885c82fb12ec087c155021e076c0be8296821f055418f88af07fa249c0878227097a281c56d8acd1a4a159c33d40e787da321c52388f106b6212a04fc2a304d2027c13580e700d5027e0c68173001a027c24dc95118be0d94059c65d0c6213c2035c269031605fc151849b016601aa1fbc00d07ee0b9450c45158e9e1e6c3b082e7090913de1d68c8c89e31e8c494879a89db15a43b04443957e317c4b0867314ca2a045108a7b0c8e3aca121c7290e7a090c22144e3990a0cde19b8d6b09162baa1fbc79307ee321a221c7290e9e1e6c3b887610afa122c1cd855a82571e8c3a7879b0ee21df43c487a1073e110c09540b78f461d3c3cd8761016e1e4a211c7db08464044312442388a2022469087df084620ec7c944d38f8e2164429838d1095130e1b281530f461bdc3a7879b0ec21e4c36082e709ae017c5828e428977214c26b884a895b24c437b874f0d822f043c4446785ca348a1fbc7a307eb1e4c26b879a87db05542b3878716150f961fe8c8286f716342c48a0c84d7041c09e813f0b490036151800c843f005c59c80a107e903d601189b280a7119c07a400d801a24340294213869e00a42de4053801a014c23841b18aca01dc2c288111012199433387ea80a700340c680531a5200c410f8245054a3f4c109829d04d606c41bd8827178e032405380a1008212cc13b8cb707820e3c194832b202e382c27843c1847a0cac0f5437b85f6003210fc00d043e11c2179c7bd09b1087e0298245001a06346948031054a0bec06480a104ee0aec19581eb03ea0e0c11242138b8a0032086c2f31b85014e00685c5029500360068053021a11dc0018125834e215a029c29d00a5040665b8274810309141bd801680b334a4384891e80a712b4029808104260e840068059020209141c7821f07fa0f2c6d5812506f7068c1bac27904ea037c16042f182aa1e1c3a48b6685070e842b18dab0912343210fc2a5006e05542048bfd0d861e1c731856d189e3bf2109c081043e0ff4109817f0316228c48081250795084e02980811a5202fc10f824504263d4a10fc10100b2014c040800d071e2a7c01b85850cc6315c33286490c6a0a945078077125624bc305821f1b8205cc1728d290506134c28784ba85070fdc199835506f616644e88d6d1471087e4978ee70c150406029800d05b604020c9c3eb172504060298059048a020404581a303260404109c3fd00a6068c178419380a6091402c808b034602041528037042605cc0d081bf084213640c984a9091a0a0a109c00d071e01640298245010234a415280bf09c605a401b856509b2182c25d8dc50cca199c3584081854a020209dcf591d0e33ba040c05300b2084c507808102e600dc006838f0276202c1f68c9c8277087c40886d906ea04ea189cca709ed084e1528212843f087c03b4309861e0f92109c05900a600dc04081a10842084c00681730c0a0e3c1848b6f13263272184c1a1084205cc491821f8a9215bc4c3878c84270a9402c8053006e02040d0842102e600341c78e0b1016248c2a485710ade261c54b408b84a6322c60e408180b2014c01b8245001a34a415280810e260ddc0cf87390046283c2b2838f1016022c33983fd16de327431f83310612130a0aecf591d0e22ea047c2cf07990206029800d0172014c1228d2906ee0a9402c800d20061ce441380090046128c2b183b30f5e338c207831b06610166256829d010201640bf818b02ba023c0f4826712020d4419683ca811f020402c818b02fe084c0f080bf011d0786480835106520f2a040c05300b205740f0829d010107860c5817f048a0c3413c849f10e50206006805902fe062c183815d00a600dc15281a1037a13b429781b1071e103c70581f7010106f610981e1180e404418981bc82bb0a7402c817f043e062c0ae890100a600dc122800d07820c3424f840919ed0f0663481db031605fc480838f1d2e0a940aa80bf078211b4602872a82bb0a74006805904ce062c029824502fe0574186849f0aba0816122891f11020374595415d801a01640bf818b060e07740ed853d02ba07ce808833082bb35ec7db89b68103305c5be8c23186602040ae820503e50c1e66a8307153626da27bc1db0a7913c6236857e80b30164256c387001902568078e3480b3014c6948245012a016406280bf095901660298095048a0a9414e8d29043e0034801882703ee1c4c27884f70a02157480181f700b209dc06f83930bcd01661608c9b00b23c5a280cc730a0113de7a48f3709fe14544d244f187520f3413b80df11010256029829d1a52091404a80c5017e19c410781a318d2240479b897f037a0f24197844e89bb34a412282a5053a0e8c4bd8b3f03460f3413a44d393e62a7c2c2866318ae134c5568997055e3412269ca9f00ed025602982a5053a34a410f9003104e) (ReplayFast.packedGroup 6 0x91403080af02fe06340c581ae815f003404080610072000c122808b09f61c4c0d180af06ee059c1d781370046039c1c78ec081cf054c06b80e682cf3f747438562815f11c425982ef0aba023e7ee83491d4a01ec068842480c3022c133808b0072000c12282a30b8a02040b783770e26018413b808f0aba02ba047c0a1048a131c2b14061854631a40d18cb7079a32f4047855d075e018401180bb063607ca057cc69017613fc1c7844f0a760cbc057408b810200e40018245001a34a40b9817f031a062c0df81530116059c189827903260b620b3c36501ae059a045c0390102000c694818b02fe0b3c0458cf1000634a40c5842509c2050c48381bc8117000c694818b02fe091404541bf801a000c694818d01ae0e8c5d58d3d07fa24c43d386c10ee21e4c3c485671cf906f667880db09a106be16781cb05b1064e67882e082df000c1d1897b017e247c26e415d848a400c0ae40e5800609147ac83a91a5205fc0c6809f0e123a1c7dc409f800634a40c5817f048a18dc06e808b811e09da040c0390006022c040800d05463f4c05a8245013e102c19d8459120d0206040800d02a600e4001808b13e60914694817302fe06340c5819301ca0c34244816f130e06fc18983748327003401c8003054634a40c681a1031605fc0458081048a0c342ae849f040a130a0a3c7130005020601c808b1b56102400183a10796031405f82ed010104ae503885311ca2ae2045c12b04ce022a095c00d0256054c0a3803913e606f40728365035e0e3c42086010cf21a1430a89b1038a3c1c4238193192506be00680390546022c05a812b035e06f601c8003001a0a8c0458fd3016a09144d68471014209dc65b83c1071e027a0c9caf9055e2832095c08b001a051c1518621017e26b2045c1470072000c1518d29031a05cc4f9800d025606f41b28153071e21040c9808b0c0219e46ec86850c2a37ac4d88f070fce211c4e38d6d154506f601c8003028e34a4095800d031a062c0bf817306a20b941c78193926205be4f980e50ace138a072c0e5057d04ae0a38039000634a40c6817313e60034095836502a6059e300865f0d0a18e40b3842a8257003401c80031a52051c0c5817f05d604aa0a3c1bd0072051c0068153054617141b2816f2006209c3d381f71e0e14042838192837b00e400682a30b8a051c0b780b5035f27cc0a983650c021a1421586790c2a19543d387a312423c4c28684d71d62235a0b7c1470072000c15185c5001a34a40bf818b02de0c1c0de87a70a7a3c1c283815306ca1e9c0c9c38f10821f9a0b7c1470072000c2e28d2902e6003424d41478072000c12284c10072000c694817f0316078207ac5670ced03967158ae68177068c49c4039854600e42628039017634040c980e503c600e405d816f028e1ce4801818b01e9039601c80bb1a02064c01c80bb02de051c680834b01ca062c0d7846b09ee247c6738754835f09840bf84f70612247c1d58393110211a45cc851a81cb09a4072855f0492092c026801708d607fc76141479a0206343a68471096600c416b8237127e11a428d807d043e0aec0ff40bb83b6075c006893103c6085405d8173028e00340eb81e3042a06bc01c421583c600340eb8039031a08540a3c1471a5108560c68215200626cc02789ec842b063413480e509721584125832d064233720f1c00d03ae00e40a38d2a83b7076c0eb800d028e00e412288fd1a5205fc0c58215098a255413583470a06021400b41db8072076c2e281d7001a06be2628365101625443d18515035d076e01c83a1081234ac05f80c5201219c41878b2283af21b401c41c5953a29ec5268ac9159906fe6ec865109ae24920d7c95113fe212c4df8ab3035e1a6c33941af93fe0ab44df408b86f6291c42588f101163a4205dc36506f619cc32f86470c7202ec0b3c3371bb2356457a8a531bc62a1205dcadf15c62b6c0458e82816f291c56f89ff10962acc04580ef066a1502045ca0b15bd01d61518269049206bc03a823d03c500e60458039016e02ec1518fd3016a1ebc006809e811702dc01c80bb0f5e05541228d2902fe06340c581bf0116076c192840f1abe0b6415d82e11916040a087cfd3013d02ee00680bb021e0a8c0a3c155016a3f4c256410f817602dc01c845117160da4413891f044d02ee05b8039001a0dec05d89310252382c3a6816681770a8c05b8039001a06dc134818d03420da421184c2816f051c05a80b700720a8c12281fb017600340879003104e32042b184a3031a071411b89ad07060284266807c838b103c7058a3502d21e8c4b08443103a2c3a0bec27717d2169205bc0bb0072051c087881b02d2003470580b702cf090c3c940b7854602da087c039001a18ec087414780720a8c006874d0c4102ee00680bb0072043e1518620810709a42e38249010502ee151838f001a00e431d818d0e9a02d423882e5065607ac63d83e50176294c5088a8515ea2b0c363885c8177317c0b4844312c215145408a6514b628844f08825103a107205bc0b5001a317c0b484ed0cf219cc30a85db02ce231c1df82e508e100e605b80390496158400682a30d3a02ec0db8fb9068a247c681854281770a8c01c824903ee02ec34e80b7021d02ee4dd81d705a602ea05bc03904c2098c3cc85c680eb01cc03a8bb480d707143394039828e))) (q (q (ReplayFast.packedGroup 6 0x1ae0c2819505f60d42030c003050200e63648003853a000c0308039034e210c64f8712801b03145d640038006018400682a50989003615182a5013a003404c8e8900ea02d44a886f7200608340aa80b703fa020c1b2806b0b2219cc33c85f90c3a185439e87a103de1df408b904d177e0e7420d847916ad02de01c8be10005027e2468f86813b000c436806080eb026400680751d120a8c3a6803900c2000c659895106ca197c2f186f70f461e4c39e831717c21e840f7837d0a0e027c3db863c80eb0a8c001806100723c042eb8cdf057a05044b8813d00ea092c49683190996247c0f24075807209a40bf818b00e90266030878300710206134856302e6287a03ac29111b5018601c80750132018400181a7048a09e413a814101c602a41d884d080c301841228039034e09e413a8141013202ac054849900c60b82030c2a5054600e423b800d00ea02046d68e0b051602741bd8061016a173c3b84061801a01d40408dad0ad20a2c37b87a3013a0dec32f864d0bc61e8404c874d0f26123439e81ef121213cc199809f02e60184134409f9d9a14c41054081854a0a8c04c812901320e8c04f816d001a01d405a80bf018a02044a5833d021d027e04c8371007102765f08038813300e404c8c430005026603a803901320a8c12281a704f2094c06d8c49108a11bc58f8c070b410266152800d00ea027c6d685691d12254404c87a10b2219cc2fc861d0546027204fc039001a254403a809f054609140d38253054a3eb460e8011001202fc03c848909320d4469482e502e60bd407a80b6813f0a940068075013218ec151895100f21e843c985670ce618742c885f9013b1bdc39e81ef00f21df45b18117136a333c4d34099986e00e203ac03900ea09140d3808f84f214b413a408b8bb2053a03ac38500e9020601c8b31118a158c0bf80cc80eb0a8c01c800317c201d4152808080eb2c8403a40839f5a00e2040c039000602040c684911d4618ec41e874c81032f844c6407588a21f7c81e85a480b3398c2848d2480730a7415281190106020402c800300ea026401c882701161ce40ae80310e5d020e03a80590132000c12282a3007234a40bf818d03160392040c08100eb023c0418059013200e4006808b00ea0e14145407581ae1e9c783813506ca02d432e8d7d0c260abc1c28074811f020c13380390106026402c8003048a0a8c047833d02e22cfa047c059001a026409a852500720e1403c846d10822c643d38f070fcd020e04c805900060a8c0068d2902e606340b38365011e04d406b865d0ce618c462b80830856027c04e8f070bc1027e4b289448133016400182450546039c04f8099028e02ec2ae81370316046a09bc05900060a8c073809f0132051c05d855d048a046c01189c48237400c0648513014209dc160814506463c5a04fc003048a34a404f817f03160c342ae8671010a04dc08340e780720164151800d01ce046c0458365016a035c80788190f46197433983f50f4e184c62b89211c7e143475c85f0823700e400182a3017e0314338833f02fe0b8a073c05900060a8c01c81670236059c0068059000634a40c680e682cf0e0401c413781b62caa095c5d904f1039638480e480d70d941bd828b13c2266c40e806a80b3016408cc387007101661518058822f254478f806b01de1fca072c30d002e0cfc74382d71811023e047824701ca10f4425885d0f8e12ec2f5885881cb239c53a8a85150208b426b83d8811f200c21e89e08107281c4ff8d59142101d64f089e918f227da02cc03900ea020c045808f01ca401419e815d00b10396047808b001a0394073c173015d0396006808f103225440458365010601d412280391a52083441380e50f461e6c3c98e4305ca07d4073872f0e71039e0aa895503be01f423482bb0639039622b840b0675023e040808380ea091401c800d010605cc0bf818d0316023c057811b067a0742047c075048a00e417a8a19017e185c0be408380ea091401c800d1a5202d40458083200607dc047811b064a059c090837b0e720e64207828b0052409c0fa8b6911cd023e05a89510166382c04740b396ca0dfa047c81912c21d82041c07509ce00e203ac075098a020c006808b00ea023c145836512a21bdc3d1879b0cbe16b43c984d718a1023e2058118810332a401c4075801a022c01c808f0f461bdc3c983f50106382c1458075010202cc0b9828b170a19542b38eb10a0e039432f8c8503da2592072c58d0e79020605a900f01021d82059c039067a09a42b0824b12963ee402682f906be00d203ac00d011e022c0418e0b0f261e8c14586f712a21e6c057838d02e61e8403a80b512c236b203ac03904d201d4124824b009a0cfa041c08f011600e4041817302fe02cc19e8b3f09dd02ce00687930ace1e8c1fa895100f2261c1fb848b016a3494095408380720034047808b0f461e4c37b8083016a02cc1d180c3068235341fe837b04aa159c7be867909a618ac2e986ad159a0e3456840b3811e003404587930f460fd437b895100f23df408b40af86ca254440c80b2811f0e1401c408b921a00e2040c37b0ad219cc32385cf153a27a47fc8aa280c315841258fb880730a9414e80390006020403080e5048a0ea445d8695011e17140b7818f079a09dc6788fcd02b2354c1f8833080c3022c01c80810006) (ReplayFast.packedGroup 6 0x209c00187af19023a7c11d8621001e081c14486c481230a8c04840b7892202ce41e84b68123018400e804520060914001823b03ee0244207813103650276122809196ca04aa039c493107a3ca202dc01d008a400c00181ab003a000c030824500b6029c0508f2e80b701841228f52808b0a8c0308245003a0114688805b0aba2cfc0d48c1c80b70114030801d018a02fc1228b24808b0114030809d00e6000c11d801d018a02fc12288ab0122020c651805a812303141d2807b878e024202dcfd300f62ebc07d404580c201cc00e80bf048a011402d8d111222007405f8061048a01cc022805b1d3e0f1c75140459f962214022405b803a031405f8061048a016c15884fa80b7007405f8061048a016c2b183a512220074030824500b6158c09684b680b7018402d801c813b0e140308245003a027468880730cde02cc2ae869103f6099c8148b3e8167031405f891d07910276001801d018a01cc066806116ca1f5422d80bf01c619bc1228ecf013a04b4198409d80c209140018f2e80e7018400e80c5017e09141e2807314522312039c061048a00741e283fd000608ec06280bf00e622ac041807b018a02fc12282531942055a041c00318b901ee7e9868b02da108427d820705e61882039c061048a00741e2856300b7000c2ee401d853a0a8c039838700e6016c05b855d03260184122800304ae08ec041807b0bf602746a780b3076206bc06d80e1003a33c420b81030576169c13e84cb03ba3adc198401d9c160554458801d006e1e4c089c4e510b903860d7800300c202dc2ae809d048a00ac1ef40b3800602dc02d8073013a353c0de409d80f63934039407b81060554001823b00e6016c05b855d032601ec705816311562c5c5fe8c3303721e1c04e8a711cc612340d781731d9a12a4145409d9c16206c26c822e812700dc360408380e602cc030407b80b6353c039c2a3032602dc0be874700b6020c0398dc718aa024c04e81551016382c0d78173034222c436086b90d7a003c76640738106016c001809301c2055470581af02e6068475781131162040c039807b072d044e705880b032d03860498083013b016c05b80030cde06f2049c061016e020c02d855d1a5209140018c1d196a00cc1e8408382fa2e3405b81af16b605f404181d70006018411d81af034205cc0c980b70e8e382c405815500b61574122825702d2117c1d980b11162007401b809d10061f1c0f780928107064c0be874700b6000c337838f02d208ec6978b3d02e6020c0368e47045a03843b086c1107e1d3a070c00f1e1a187c0f78c1a810706840b9819302fa1d1c001823b00b619bc0b4826b01c2054c08d87a1045e2e6c5888b71179e164408985e5010503860c980b702fa1d1c0308b6500b619bc0b483990aca003c35a87d5088219cc0d8861d0ae203843a184188397091400181cb035d03ee10380fb0ded072e6568c1c837b06bc4fd8d6080b70a8c05b855d02fa074420783a300b6064c2fd83c3074a06f40d7405b816e074420783a3032605f43a38169039606bc0b9805b0c423824007876d0eba3b343b441d79a9205f20e8c2a3070a06bc00181cb1d5e27ec0be80b70326018420683b30e8e1eba0e5c0b70aba0ca425841bd869e0e24660417d8546058c0d78061048a000c75781be82c702dc0d78061030a157412280030356307205bc2a300c202dc0de8163048a28a40d78003033200cc0be4163837a02dc00181af02c60a8c4fd8199004a00cc33e41b39c1605540d981b90d8a2f7c5f3820317d905f61228a29000606640128eaf04a6072c79f817c8397091481f8330837f32b47a941bd80c209142b181bf081e2d940e88379039632840de85a108b6120a0e8c1bf070a103a0e5c1af016e0a8c030824500063abc7a941bd800606f20dfc1bf079d071613e85b30b4906fe0d78163016e000c17e882c837b3c640d540b780c209142b180b7092a3a7c0d784af032a024633e80030121036e705815501b602ea090c1550236036e0dc800f17f902de03082450ac6125c74f8003035602dc69c840e816f0184122856309263a7c05b87af070e048205bc061048a158c0d784af079e40441978061048a0a8c001823b035e158c25783cf02e6124c0b483fd1d3e02dc6b780db001e13620d7cd2900c1064e1518192832f1b0435c8fa90d7d064e14e8061048a31a45d7855d1839063e07386de831b23ec475884911cd062e5d88da6816f08ec6b780b6826f058c67440bb847622d405d886510ee088409b417f93ee27841ff89e882e3148403e416f9586139444f4167911a29d42728a8482bb05cc456414f9fb2003c3d18793028f139436f4145950223ec2b48e98821b0e84249810d0ac63ca41328d2a827b21dc50884e513fd04de0f78c18823708ec43288b510ee1ed4110889f03de03bc5e5409d95022944568811b013a208a094c2e71b29046e5518ad107fe2a0208bc00f022d0466007883900ed045e2c685890b5e277a072c00f02d206c40728f0a821f2a6c66940fb8dde100c37540e78daa100c36840e581ca100436740e5911e1eb444a887b01f621c206dc7ab086610f444140cd872232e205bc0b7117102ee0cb88a711320ffc44640b7916a22cc432887704420822049c8250f8e024c2b48c64813b38dc56840999d5e2182041c7c70416200a03ac4df10a5)) (q (ReplayFast.packedGroup 6 0x2ce681802d001e088c35080b301a2036e21e80bb0b1223b42d740bb887a01dc3e9856f200102ce0168d030176088c350843d1fe6159406d83fd0bde02cc1fc8f23050e1c34385811d0e0903864d684b3127e00241d680dd0ab2318c7b540db805a003c68180bb04461a8421e8e1507f23c8a05dc02d00e6003c1c7880b1c42088c05c8f230b0e02ec068c4051fa902ee2b68076816f15c42b78aa081670a1c4a740af850e1f42053c55d058d028e0258d3a813b093c81440918aca15b46be408f8286374a025ca2706e50016025800480830604300403999e23334068402d85460a94144829d097200e4681801d0006023c122800f05fe0bdc177802d013a15b404883fd1a52400c0648bc7014e01042898a6101c9027600e80030dc102462b68003003a0dac2228076811f0bec13680c5017e2daa042c01d00063d1a007cd03001d01ce681814a80df144410d40618512111200ec2a50039016e14486d680b308bc1104045947a0b6200ec29d008a11dc1518061003a011402c805b00e6000c76f801d098a016c00e8061008a0164634874700e602141b28169013a206c32f8639041a000c18b814f00de2d7c051879302361e8c1db814480df000c042809d00c20074022805900b601cc037802918d21d1c18b814f02d2206c1b286790c2a08ec05a805918d2081c182406f80c20074022805900b601cc1228eef18d21d1c042836502d2027440d865f0c7219e430a8003047602d41ab80c9091213247bb814f07fa0c14103806f04260b9468d84a70eb10216030805900b601140d4801d048a3bbc59f4073848a12443928357107a065425b405b854600742628085035e016400180731d5e31a402d8365003a0114084881b062e053c3a381690cbe16b40478b5f0146046c3d1822f0a71023e02d807306ca021440d801d008a0164634874702d2197c2d68003035e3abc0848317029e05cc0578d0f05121e8a042c1af00b2000c0398cb5006607740228f03003901ce0308045003a091474f88d5035d016e022801d035e0a8c02d405985460074022807300b2011400e800300b6023c7578d6500c202740478003003a011459b805902c2016c1b28eaf048a131408481691036197c2d68091062e053c0428507099e15740408c9d0f2502165af881b02d2021408d8ebd0f45024604e801d008a016402d8061098a023c0018b3702d2091413c8eaf0212058411d8173062e053c04881bb015f206c0b4811b0232056c36b40919036000c1f3808301020094048409d803a018420583bc811f00744d4804480b7018412287250742020c062805a80b30a8c022801d00b201ce28b889a80b30074262809d035e400c001801d008a01cc59b81fd00c208ec05a8365048a08340b4827901ba056406480290d6a023c18b814f00b22d7c58d80a3015d016611d80eb00b21b7a047c061048a023a051ce8b0c1d0276030801d008a09144314073803a018412280450e4a124405981ae808b000c0228cad00e6011400181af012b400c0d540738006011400e8061048a370c0b581aa80b31b3c1b78076808b018400e82db0546011413380a3000608ec022801d00e6149c8208059115602548018739013a07f4014820716bd025600e8ca90006011403080a300e60074293904100b2091445583ed1fa60b7414182f080b301cc0228095200607f4030801d0146149c001823b048a083440d816904ea06d4155812102362d7c0078058815f070408d40598aca183c0428601045a01647b840959b420072039c01d098a018400e80a3008a091447e8073015e0ef404e800304760b2c04a40af817e031402a40a3808a099c00e80610146091413c83e919ea1682051c3fd008a007403984090816131404ec81b00c2000c11d8311012b06d436f4073803a0434039404585460112048c1550f0e04bc36b404580c2007416d804480f707bc0c5404580c2011400e8003047606bc0b9809100f622ac26283bd015e206c04e8b5f193a183c5b7822d09162c4c4c3407b812206bc030801d00f60f843044091835e05cc0228061003a091400183fd012222ac04a840b013a3d64802816503590276057881b0571025600181af01223abc0b9804500c2007412280951eb211840e28fc3057626640818fda812b22ac1fe8183015d02460d7806107de007203dc245187201ec4ab40858aca3ae430740458546011203dc08501ba041c15d827c808b007403082451b86000c0d78165008a066402dc0330fe90116699801d853a00741338045003a000c02d900300f611dc0d5407b803a0184022824500f6329415d812a80f70a8c0308245003a016c80181f7013a0114001807b012239a47c482bb0aba17647974091803a103c0018739004605ec0d9407b803a01841228003113a307202dc01d00c2091403d8d1100b606a459f407b803a0314001805b0356005465083c500f5016e0308245003a02fc7a94045803a099c1518061003a011402d80db016e02441228095199602d400180e101760a2c14480a28177000c705840f047602ec007811700ee152c2b890270ea502ee05d818d0f2605d41178c0c81c30e1406d4095904e126404a409d80c2027400e40db8546024402d8045003a02d4001823b1fa631a43a380db081e382c4058b690d8a0a240c640db80c2091402d809118d21d1c00e8fd3008a) (ReplayFast.packedGroup 6 0x8c40b28c3c817338544368f22808f0a1c21d842f1fe61c146a18d1519de3d8c3418069066603a424681ef09e6193c43685f905263c8a021c223000e0a1c371803701ca1c0c0218571017210bc2c28ff30e0a19ac2d680471e462d9432d81090a0e3ac41184047850e00dc3b982af027e011c3414015800e0a1c371803f1c4200dc2b3801501763bac6d4869f003202f479182e50b0e00ec6ca8683187a015433881a7071e0c6426a82310a0e3ae205dc015050e00fc710804307fa03e417682fd02c2254a021c7030ae200dc03b858d0ee5005600382870dc600fc01b80431b521a7c00c80bd1e460b9400a86830166370438286330542315c2ed80690526104c54640159dd6101c02a801501061a3c37f4043800e0a1c01f8e21006e010c1fe80f905ca0bb417e82f519da056c37f8011074619bc1b38f23187a122c593863502060512021c03f070a010a023c85b071608c2021c2870e0615c401b85850cca18d400386e3007e388437f83a3081a03e423182e505da2c9c038812b187900fe7ea80470d4210e40aa80070086388401b828701fe048c111803f05aa38547d38ff31e4605cc64f80bb01b6162c802870482470a1c37186a1087212941d08ca9005a3fcc0d0805f15fa010405a82fd0fe9045e21b80f799523fca023c2871faa388401b8047044600fc21a8e151f4e3c8c0b982a1193e05b40918c3c808f010c7ea803719523fcc21b8dab1a560b9417682fd017a00ec02a8682808700dc0218fd50d4210e40aa814f050e03fc381857112d9010e7ea80370542010c111828700d21c0c2c685711dc9010e7ea8037050e1c0c02187050b1610b43ae40439faa0a1c00386e3029e00dc38185710b0a19940218ff30c920ed420882a101ee01a434180711dce07bc0bc8046808710dc02187728207143432a81171d622302038c5850cca18d477e8a590e19001e1518006806b32a40164005839a0012003c001054e001c07282231c4201c401b86a1087a05f2003ce2102c205ec2068007006a056a003c07102f6388477b8161034e10340b48683091a00dc1c28c89005a040c0b98187000e0544480855301420f2a038cc3d006e060411180e5054e37143508665087a010c0384181987a06040bd840d1c4200d40b0815a830305ec24586a1070a3fcc016843f02e600dc14f815082f73f54710817b054e1a8421c814f006e05f670a8fa71e4605cc64f417b829e3f5461e80371b8a19942b382a70d4210e47ff807081cf0a24073417181ba0874718416d8b1a379a0b4c4991876083c2b08462822f1904342811682cb14342c38d99058602420b1c2b71bf5019614385c8806b01940c3804d05fa030401a41618022093c0d18f5282b731c44f7415780fa0aec1384151930e1634034414f850e389207ccd2306c215742b083a7074a03042db820e81ef0e8c07c83411cc2349c07b867108a9052e0778d8e82930ff46a6413f89ea07e42e0412f9a9a1034097408d868236ec04685330a0e153480a846500f904c61d1834117023ee41728011050a129a097c341074632a467f8d27027e0db2016c12f000600b4007805a825f003c0168e2e823b000415440b98ae21c52016c02d0172000c07dc2890d9902e67f8802d805a02e40c88437087e000c14487b0817300b408e81550172000c6948235054602d47e9828903722eec36240b9805a055408e80371c4202e479182871faa03fc16a8223193e30f42b780fb1c4a25b207dc287006e159407d87050b16313c6ca40b9805a047401b85650b0e3854300865d07fa18ac318812f050e3f5407f80b918fa1c12016c02d023a021420f8f22815f2d940b885a108b601f2016c02d000602bc21f8234815f00b408e8d29016a0a8c14e80030b0e00dc2b285910baa0a2436286a70d96017c157811f02920342016c131023a00dc05785870aca180432a8683005a05161c78230815f02bc098c43f0d4102be71080af023a00dc70a83fd026212640d38473041e158412784630c8904c62c385650c02190401b8e1507fa15b461e848b1b2a0b941e4838f0aba1584118820f0a1a3b5a057c11d015e04be71080e18b0e159432e8631006e38540728223025235cc0708c3c820b0adc652882f0e120412095c4991485048624c8a16823b1b240018e06823705dc10841198802385208bce3f07ae12fa070c489142d034670a8bc50c4d02e66a28d4b20620b9481280a48167101c396409d893a0272041c3a50bed01ce18b8426808b162408e4041810619fa016c50b0a65003e59e800f016600b407984b4805b0bec007c4b901660a9c172802d001e02e40688222801f00b408b800f10da0392007c02d1a0601140838565022e01041118ff30876180434280731c420ff4007820101c23c8a08bc2e5017300b40078116808b0a84059404185fe00b468182e5016601cc2b284b3054237842af8107008a0e3c3e2804107fa18043428e211c16038405c8f208083003c016811b00e6046402080b7017221a208dce150232010474a411980ee0a1c3bc411784463fcc21d8040808b242c022410d99ea196a084c45102a1041e143891a81673f8c0594103850e1bea07dc36308c232444ae89991ca1038e1b18461042d01062b280410cca16142a38ea08083184402040b3816600b407180e5850e0f8a071c02d04461a84681800f01b5)))) (q (q (q (ReplayFast.packedGroup 6 0x14342f0404b8006040c2b38096808f000c2528063008e093402582b702c60a847348d63002a038c082404b8006012c07b800700060084023804b01821e6c79185750b0e018c3c485670ce6315c02987a1008a211c1dd877c80a7257400385670942127c0418409074235142318055043e0aac770404b80063c8c0238063000e00843cd8789022e1dc407384490aea000c00385670cc20a7c05c85870ace1c4437b82c30235011e03180470222011c003800300421e6c03181170ace035c7918ca91fe619cc62b864700a61e84022884700960d52029c003008e001c010879b1e4615d43c4856700a6020e3be89e70556015620483a11b56118c17680cf01ba0152029c4090742352c6a2846305da25044ac80550942144a025c47b0ef9011e0318387000e000c010808300c61dc408b87890ace12947f983590f420dec339861d008e312c3be404780060e8c02980a3009610a402380fd208d014e67183a300060a9c0298905010d020e031811700063c8c003878901ae159c04141198a1e15d403482af1aee388c34281ef11ba08641538f7f1191045e00180070f1210dc073c3871fe5018e003800300421e6c2b387a31346018c073824d018203447918dab056e058c17682fd04ee068c06e801681cf018c00380030042268c3d1878901ce045c001856700d216346ce8d470a0e0b2464a84410b41045e2b380d701b23c8a073c0070006045c3c44063800e000c01089a30f46159c031824d0182039c79182b7053e09dc05488cf1cfe168c0a184f90155039e2c380d98ce6180462b865501121e6a060c789087202e615086a080c7001c001802113461e8c3c4806300d21c442c687710f36122c2bd80b8812f1e2406b8f23010719cc62b80691ada1dc2031c00700061e2421b8439085a3fcc350877d0746020c029806281071e2421b8ff3085a1df41d184390d42268c3d18f23025e0a9c78387a115de01a41578d510ece388c06c86851e0a237446482191efd01360418953060603041e84021834e008418a8021009a1054623404d8042069c50b8edd062e15742af8499165e167c7188f1706ce0b040268523012e07a204dc1a7142e3b7443384990b3e2cba010c003000e159c01081250f42026c2c484150fb23c8c1558119034e026c2a980a90fb20ad41558003082a3c8c0038021024a1e842b3803f01ce210433083870a9615dc7f98c6f151d00860d38003000e159c3d1809b049a10543ec85531ea63c8c15582b5015202b4004858700420466081867318ae1e242cd87708043161c77b80e7007e04ac339884118ae19842ce85770041026e00380030e22069c0b08ef7023e026c00b8f15128200b40a082ab000e000c081856700d216347ff87890ee219cc342859b0bb63c8c1ee81188137069c004804d1ea607a40f3809b030e301a08fcef7000e000c0b081a70ace039c0848901002e25040958f15005a0dec15581410ce6315c2ed87110233069c001806904820a3c3c487710f42166c0f78f230dee3124422823303d1039e77b81610212240400b89410256039c01683cf01520bd42148a348213069c004804d05fa3d4c0f385611205040e3c484350ec1039e12880a100590386319863518ae195404440db855e143406cc6531d6103462c380c280e315ec2868070818f0e6c3eb85ce818715d4286865f0cb235f2044c50d011102f62bb84490b0e293c73d40bb930e097481340b98ace19e44c38d470c5e0964164847f18d60f540f8409f8b0e143413f40898f9e386a038c4490fcd017e4a88e6f01b1011e1d18ce3174500fe1d184d08077339469440358e0210d4383402d834e09e2008c1a705d1001e0088003005a08d401a80850b0e091400e80370512001c01d86cf053a10f45a786cb1c2a1a141578a8d07fa03442208089197e2e0c65d82768077091400183a11dd636a400c80bf05ca011c34586d30db610cc01d400780060a2411a8085006e1b4400386cf087a0462003c003000e0914252803f07fa02ec7578741196a3d4a01fc00700060a2411a80850ada161c01b84a51b7e01dc332843f086618d432480fb0da6406c00186c5053a34a4365813101861b6c199809e806b004401a802d000608d4042856d0b0e001c01b8567051200fc36286d503720e8421c86791c2a174c1fe83cb016a32a408f805f01f500fe14486cf1dca1b5201ac011010a161c001803701ce36fc332802d046a159c14485b50da900b61528010802b0adc4484011894a001c01f801500e2004405c8037050e1b8c1c282230d4212940168ff302e633440d0805f05ce2c0c64340119dd636a40638011033a00d205cc6a1087e10f47f98ca9044501c601f82870e0615c403880b301ca00fc00a82870e0615c403880b307fa02e405dc385005902e67108007094a1d040b0819c816700dc03b8e150b16163479187050f4a1bf2038c287002a1a8401f8e21094a10fc21e84331fe6088c38283a30166052403840b386722d940db87a50532196c7d9904719e2145c810827880e30a1c3818571006e0054350843d044610cc38283a3087e3fcc00386e3007e04bc2338070812309e40508f52808f36a47758407016633bc3b28054808712640b08f36802b0a1c01f8015008600dc00386e30446011c05c83fd18ee3c8c71080e11fe61dcc2c38e21055e0244283838b1dba) (ReplayFast.packedGroup 6 0x1f4152807d0546001c0088059047600fc00884a51d5e001c03e8245003a05547a98cb5005600bc14e8c69003232f43c486c1029a03b200cc07d048a0a740aa801d000e159c13b8cf117d2026c00c80aa81370a2c2078e0b013630645e7828d184d02ae4208bee8147261c245879a807f004411d800700b201f401f8d29048a02441228d1103522cfc2078e0b1865025e03e8d29048a09dc70282750352344459f840f134100fe03e8d29053a004411d800700b20074252808f012e267c657803f018a02aa01fc23b094a016464d8fc50e46035c2b3828b0ce6026c62b80a30556360c0d5820702d6072447f88fb01aa00fa055c15519722fc45a181cd0371025e00880070476016404b8c2a814706d445388bd1ada226204dc9f702fe27a405e8a12812f05541e9408f9156303a046c1130f69022e1578447029603bc078408798c2042a041c8a708721ed203fc655045614e203ec0111c41018e16f873c80ab1b0410883870e9d014e2ba85771125013e0708d5a809b0a747e6404ba00606ac04840499816074c5994047838216c459640438b0e39ea01fcea70ace18043428d7715f23ce41be40218f421e9c39e87a30d321bda00cc0a9011e00fa008c021003221b4010800700221d8400c838f00063c8c00380430f42011c3cd8083085e10f43be86a10752345408c4047834e102c50b8edd062e1574597859f07e5010e00380030f46161c2b381210f36268c0218ff31a861df421780c28087159c21d8128803300841c78021083e001c001801913461e6c3d180110ec200842b38f2301a2000c21d8052803300440108019083e001c00187a10b12069c3d187710ec2159c79185770a16011c3be804300920aac15a8d7d087a331c35040478aee011a024c007000601a43b88f230aee1e842c487610ace010c1558e2303de1bdc6be843d00910066001804b00320f74791404b8932069c1268c1c8033001c3b885770932069c00887610ace133c28380190efa011e225842f0fcd006624c81a7099e141c2c380191afa0aac021cf2500950066001843b087a3fcc3508341054e010a008c021071e0084008801905ca000c34f8f23080e001c3d180470f36268c24585750a1a13f43198c570c7e386c71f84bf08fa0aac2208f26808f026c008c021002209340238b65056e0a7c2d18277015202ac27c829a808f00841c780210022000c02380070ee2013c3d080970099013e00380030f461e6c79185770b0e0084043804f00c6112c3be4047849a069c3ec8553041e0ad40454011800e00840238011083e000c79187710f3615ec02a877d08960e3c031cf230ace1e8c28687e680ab000c034858d071e013e1d1879b0f46119c2424011808e001c00180690ee200840d3801107ba1e84246804f000e00841c280030efa0e7c3d080690ace3fcc02a8d410d4101563be833500d20a9c3e586f6809f0e8c32d845100fe10942838cff055603a4054833304f212ac11f8d930c9d0046023800700061dc401080110f420e3c026cf230aee159c3d1850b16ba1f9c1998441089633fc3be4011800e000c3b88f230aee069c02380690b1a00842b3849900221df432e844b073e399c30c87e70556141c13d80d309a9011e00380030042013c5b28161008e013402a8e39072a01f202ac10d00a90136001800700c61df421984310d423fcc206804c80c7000c1d1881500c63fca023cb650006011c1bf8ff2809f001c010804f0f3602341c78097800e000c3d08f2300420154003800313461e8c3cd80210746025c58e8ff2812f0e8c01080030ace049c0318685049e068c70d82ab04e902360038087071e1e8a043c003000e021c3be843308621a847f982f501f1021e0018f23074604bc7f98063049e068c691827505ca0aac71484fc80c710fc350840d08c6056a027c003000e013c02ac77d0862014e1c28ff2809f069c1d183cd00973c5413d80a90901011e0b08003087e1a84206810902b500460d38499041e15840088453079a245421240118932069c055827b196e0042010c0070042011c025804f02061e2402982b700aa1e8404183930a35015615b800700061d843cd848b053e39a437b87a3134601542c585510efa0a848028133038e3fca02ac7610916159c30084850252261c32a82e51fe605dc04686a300aa1df2029c00302061e6c02980031e46161c3b0848b00c60b9c0734063800603d414f86f702ee1c42029cf230b0e159c3d189a301b1013e2078e0b000e000c3b8876102060a840658133160e173a025c0070006018c3d080530096011c3b081030042020c1f58d01044a01f41c3804f1fe605740f540838f361e8c1c680010ded018e029804b000e000c0348047020600843c483590b1a1d843cd848b0ace1e8c4d184850252261c2c88ff30baa40143be80550d460ee40bb8fe700921bda02ac761073a122c05d871080a7001c00180690b1a011c08180210f36382c00380030ec21dc42bd848b0ace031c388404b800e000c034858d008e040c010879b0ace3c8c2ba804b0f42143c2f0404b800e0084023800300d2040c0298387000e000c010804702061d8403480530f36012c79185750b1a122c3c485671fe60b9c33980f502e60154031877d073a20ac2d586a280c717cc1a1822503d6013c466405580060472029c79b1e4615d42c685670f46)) (q (ReplayFast.packedGroup 6 0x3ae200fc007002201f412280050016003400c86f71dde34a4013801f005200c401c86df069e1e840ba80230ec100e6122829d1f8211347ac8f63009a316c01c401f801601f4002800d00320a7401381fb003d009e008807d000a002c00680191a52400c00382450dee3bbc14e801d09323d2401e883d0dbe00840ba876104ee0e1411c874f05ce012200cc2450349003603e82a500fa0a8c003800d000a004437b80190dbe1e840ba8761070a008a012c7610f420d3c011c8ad0e9d007e03e8d2900220a7400386f7003a00ec1ab80a11ed6267c11c8cb9195e1b7c58d81d9040d00660028011001a002c03e8245094a0a740fd801904ce3abc7a98eb706c100661228d29013a344459f400d80fa0a9403e82a3094a001c008807d048a00140058499183a06a40068563003a159c37b829d071e035c63487a300b208ec27f85030a0e132c14a80191d5e0ecc53881530c0219540a385348033007406b82450ac60e6469480b506ae20f4640803d0052403c274820702a6409c0b3400d8932158c48083a7018a18a41b0400b80fa0a94008807d000a003412284a50016007c151801913f604dc0108cad1be100862ae824501be3ccc28c4019894a001c008807d048a1c2414e86f71a5200ec4139003006200a409d834f003222d4446887f104217b200fc07d0546001c008807d000a00342038eeb1b52091400e829d04ce03346e182cd02d609d411c80eb0dbd002e03e800505460e3c0054019800e004437b817500fa091400e8d29200606ac00c8275004608e4023400b800e004403e84a5003a007c37b8059047605d4005808e803f004400386de801b01f41528011000e008403e82a30019006600380110dee05d403e801d0076028413d8cb7047232e4023400d800a0034008800700fa007414e8267071e1bdc25287a300b208ec0478175117a22cc02980db10ed0036002807d048a00740088007053a09a415181730dee008400680190f420edc31a8655071e1e8c02c893c803322f445988b510ee143c03d400d800e004403e824504d205cc14e8005003a003403e824504d2004425282a3003a0e3c005c23b0032002c0af80991ade14ac65c4019833200940d58d6e801b035c45e87b51166013c02188b9087e0e2c43f400580fa0a8c03e82a5000a007c0068173000e004437b807d003a159c010801905160a7403780d70b22179402f86de8033001c00c817300221bdc03e8245003a1294454901b053a3a9c2b380790ce6176c01381d500a9009e45e87b510ee22d43e1889e80431b7c26d879a803301f41528011000e01f400e829d0031003600380110dee007c002807d003a09142b3829d1a520a9406b8019004e31a4010806f001a0a2c2c885e5007e014402fc1d50e7a082c3d0405182aa06e443b88b503de2f7201fc1cf0dbd0086008807d003a001400f8007053a0a9400c80271a52008404a4027853a091413a8279133e08e428240218022007c003807d003a035c1228567017e0e840628dc3195236ac345848912620b9401f81cf01e9006606b8567004200640ea81cf0dee01bc12a806318c9007e03e82a5004e01f400e82450022001c2b3801f02e6014402f828b053a3bc406b8673130e02042ed855707521e9c360873d0ebe1df202fc173094a22a480d80791d9a1e82028c173000e01f400e805105160a7406b80a280a305cc003807d003a091400884a520360acc03c89870912370a021c9931165007e0038005004e01f400e82450022159c14e8d2901ae02d4021800d05161b7c37b8175130e3b342448f59003e017a021c07d1a52001c00e829d01ae0044021828b00a21bdc0ba80a280a30a2c06b8567114e22f43da888d116621dc01f808b0252227c807887e8087001c03e801d053a035c6948027048a00442b380bf074203146e1868b091200fc37b817504aa261a01fc8bd010622cc43b8f3b1169009e03e82a500fa0074008800700421bdc12a802702ea2e1434287a70f121dc46b6873c804f0a7403e40218372159c45388bd0106063c02188988033159c00c86f70f4e1e2412a86c10e7a05341578229205900660dc88a7117a020c029818f1132304443b400580fa0a9403e82a30022129400c88ab000a0c5c03e8007007e0084757802f196a1eca010c007002201f400e8005003200fc05a84a511560c5c1228567053a035c006828b02ce0144339864702e20324018802306620ff48138399004e008201fc4a511560234122801d0ace0a741348d2b027a035c14581670ce618743238021093228547ac833319f205ba00cc07d0546001403e801904ce001c008823b00b205545f8803f181d0146003856700fa007414e80d7051616442ff80110476091413c827502b20aac07581b911723804432400d817e003201fc1b902ea1bda00cc0110476001c02c815500fa091413481731a560a2c5c28bf103722b4c03f86f6800b01f4152807d0546004411d800700b2006404684a500fa09140aa803f01223b7c00884a5003222ac03e8245000e023402c823b02aa00fc04881a9016a007414e809701ae31a44cf82c11a2232bc0288b3f0516103c705816716822da46068b711a360b9c002403f894a091400e829d04d23abc7a98eb7196a00ac01f840f1c162e6c5f6811516e100fe252813d20360f3c043816f08da21040778bd08033) (ReplayFast.packedGroup 5 0x2c275800b001221b4005800900320b442ef8e1d0ec21e843cd8f23070a3fcc403843b008a1df2005c00b071e0022005c01908ea1c44004800b0ec21e6c37b87a31c3a00341c28ff3087600541c880ae801b00243b8879b0af61bdc3d1800b0ec2387479185870a1a0e147f9843b0b2235f42ea82af058a01a445b80b88017006416880099c4200347ea800900220b6c00540118012003401b800b003e009401085df0022041c2b28231187a1a0c30085090caa14ca012c00b0056007a005c00d003e0084006801f001610e421a822305f600b4258400b801a007c05b8037004e002c0328037081e2c5c03b400b816e0bec0a78cd3027201da004c00d006e007c01284eb00162d844d680090026037406782790556067c7918c3d0d0619a42878f9a804b3c8c00f8027005210e401284b1006a00b607986a08053161c006801f004e11d454f803700522a7c17d8d13029e31d407980ff0c5900ae00684351b42088a014c06500ed009e143800c804b0bdc17d877880433bdc7268607034e1244013800e803f00340028e2e801b1e24006801f05b6007c00c84eb001626b4004801301ba033c15580211b423872010cf230f361e840108d7e803f1c44006801f00322d841c989ad0706055a00fc00d003215ac3b88f230b0e15dc00f8db919a61e6c3d0850f04fe039a00fc7710ad60bec70587610206096a006c711003e15ac00c85df09d6003400887a30dee1e6c3d080690a12123c0f7890900433684081400d803e00642ef856b1e461e8c37b879b0f420034034824d018235fc155835c801b123c2ba850d0ad609047fc81ef1b36192c326890901d217a4344800d1eb6165a00fc7110032008c00f80190ad61e8c37b879b0042005421c843702061a845bf8ff280430584669849305ca0bfc17d8b6105b2382c3b0882b0ef900563d080150a12123c40f8068803f006401088c912d625bc4a4801f045a1a242d6802508ea258a013c02d04ea0c2c056826e804b143429b40218ad600643b887a31e4600843cd80238c0e069c2488c1c8043027c0388ff30872040c17b86a101e632c200fc60d1d6a141c6c48962801724fc249800b127e340c563810f1e990066002879280230adc0e1400d886e10b4744805d14662adc18080f3016a12dc4ae817304be27c2005c24d096212cc019830c800f227425b400580fa0a9403e82a3001a002c002807d048a004400384a500320a74777801f02e6008c010802b006600941d4844d1ec633c481f83fa804309140cd8041004209e2011c01100fa091400386f7003a0a7406b856709323d647a488190dbe00846f88c69172213fc3d1850709ca))) (q (q (ReplayFast.packedGroup 4 0xe3c1228269053a00741518003002602141c2858700c200340368165101d004e0b986f701ae01643d186df0ec215a41c2874f0026084403a400f8016000400283fd001d004e37b80d700b21e8c0a9874f0ec215a430082110caa1a1442f808910a5003e12282a3053a09a400e8003037e072c0098493014e12bc50780a9070a0684170834d071e08ec292800d00b204d43a78c2f185a0d4c5ba400d806e08d426c843f01f5002e0008005003a002c207824504d2065414e8003037e072c00984af0cfa32e40ee8100801709140358268800b0004001800500b61e4a000c0011c4100262ae8495128235c400b400180160004004400b80120034005818905a2407c7208f8f001e0b943b8876107360a9c7f9876108761e842c48e1d026636da008c3db0ac5003600482a7001200340058189001e39047c782e505f6202c3d08e0b0ec204cc428400d8012407c005c0050af10026004800d0bea002c00480051c5e388400a82d100460e1411180b71fe610ec14380b2801b00241c7800b1c420014717801909d630f40068f230b0e00dc2b28009046214340088ff305a2088c21d8eb8803300241c7800b1e4600dc00480051c5e00546df866318ae19ac2d68e210462008c0448c3c802b388416880e480230e14004400d850e1b8a005ce210032) (ReplayFast.packedGroup 3 0x1e003800509220004122800b167a36e4019818505b20a8c00e80031d3e2bec02b812d002202c4152829d196e32fc64d80672022121c70588b104e5002e000801d001a00040028007048a0244248824503521dbc16c8e9f014a225c096807300150036000801d000209140028269030a0a740038491001a36e448b8011197e326c437400d800209141348007000a124460e81dd0ac606540c28901054a0a8c12b840f1c1605547268db90342245c058801b1162024a005cddb19a63112003c001054a002c0008267001600040028007048a000c025400780060bec003400b80160004122800504d206540c2800f174a)) (q (ReplayFast.packedGroup 1 0x381c000c009000e0004002849112ae12ca004c001000a001c0018009003a367a004c00b000600bc0c2800912ad002e122800304d206140ca80090619) (ReplayFast.packedGroup 0 0xa000c0009034800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27037 : (runProg 6 (evenMask 217) (s27037,get4 s27037 0) p27037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h54 h64 h69 h76 h87 h94 h96 h100 h104 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s27037 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4975,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z5576,Z1076,Z1076⟩,⟨Z2245,Z7490,Z2245,Z2245⟩,Z3620⟩,⟨⟨(R u7 Z337 7),Z5148,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5784 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2480 u40 40) u64 64),Z3880⟩,⟨⟨Z644,Z5313,Z644,Z644⟩,⟨Z1755,Z6067,Z1755,Z1755⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z894,Z5430,Z894,Z894⟩,⟨(R u104 (R u100 Z2061 100) 104),Z7049,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u28 Z3081 28),(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5017,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5715 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2334,Z7682,Z2334,Z2334⟩,Z3738⟩,⟨⟨(R u65 Z415 65),Z5172,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5811,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2551 121),Z4638⟩,⟨⟨Z679,Z5363,Z679,Z679⟩,⟨(R u100 Z1848 100),Z6744,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2865,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨Z938,Z5474,Z938,Z938⟩,⟨(R u121 Z2112 121),Z7148,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z4899 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5040 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),Z5737,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R Z7792 u116 116),Z2401,Z2401⟩,Z3786⟩,⟨⟨Z484,Z5199,Z484,Z484⟩,⟨(R (R Z1603 u87 87) u96 96),Z5834,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,Z2635,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z748 71),Z5381,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,Z6835,Z1905,Z1905⟩,(R u57 Z2935 57),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5498,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2162,Z7296,Z2162,Z2162⟩,Z3413,Z4929⟩⟩,⟨⟨⟨Z268,Z5063,Z268,Z268⟩,⟨(R u94 Z1319 94),Z5763,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2439,Z3854⟩,⟨⟨(R Z540 u76 76),Z5272,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),Z5859,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2675,(R (R Z4767 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1963 104),Z6937,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2963 121),(R (R (R Z4866 u12 12) u76 76) u124 124)⟩,⟨⟨Z1008,(R Z5549 u124 124),Z1008,Z1008⟩,⟨Z2212,Z7412,Z2212,Z2212⟩,Z3527,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5580,Z1088,Z1088⟩,⟨(R u100 Z2270 100),(R Z7510 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3674⟩,⟨⟨(R u71 Z362 71),Z5153,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5788 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2507,Z3884⟩,⟨⟨(R Z650 u69 69),Z5320,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1765,Z6335,Z1765,Z1765⟩,Z2826,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z903,Z5459,Z903,Z903⟩,⟨(R u104 (R u100 Z2069 100) 104),Z7064,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4887 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5024,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1193 32),Z5725,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7702,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3758⟩,⟨⟨(R u65 Z424 65),Z5177,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5817,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R Z2582 u54 54),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5368,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6782,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R Z2875 u87 87),(R (R (R Z4811 u12 12) u76 76) u124 124)⟩,⟨⟨Z958,Z5483,Z958,Z958⟩,⟨(R u121 Z2121 121),(R Z7168 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319,Z4910⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5044,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u121 Z1270 121),Z5743,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2407,Z3803⟩,⟨⟨(R Z488 u76 76),(R Z5206 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5842,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2655,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5388 u124 124),Z758,Z758⟩,⟨(R Z1920 u69 69),(R Z6879 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2939 57),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z982,(R Z5508 u124 124),Z982,Z982⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7305 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3427,Z4936⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5078,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5768,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2444,Z3861⟩,⟨⟨Z599,Z5276,Z599,Z599⟩,⟨(R Z1734 u36 36),Z5863,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2684,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6955,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5557 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2222,Z7436,Z2222,Z2222⟩,Z3566,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5584 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2295,Z7535,Z2295,Z2295⟩,Z3708⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5158,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1470 u30 30),Z5797,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2535 121),(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z654,(R Z5325 u124 124),Z654,Z654⟩,⟨(R u100 Z1794 100),Z6517,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2852,(R (R (R Z4797 u12 12) u76 76) u124 124)⟩,⟨⟨Z908,Z5466,Z908,Z908⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7075,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z4891 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5032,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z5729,Z1205,Z1205⟩,⟨(R u62 Z2356 62),Z7727,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3763⟩,⟨⟨(R u65 Z431 65),Z5184,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1560 32),Z5822,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z5372,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6795,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2885,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨Z970,Z5489,Z970,Z970⟩,⟨(R u121 Z2128 121),Z7184,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351,Z4914⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5048,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5748 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2430,Z3823⟩,⟨⟨(R Z492 u76 76),Z5225,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5848 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2663 u116 116) u123 123),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z799,Z5394,Z799,Z799⟩,⟨Z1929,Z6897,Z1929,Z1929⟩,(R u57 Z2943 57),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨Z986,Z5537,Z986,Z986⟩,⟨(R (R Z2188 u110 110) u122 122),Z7350,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3452,Z4942⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5106,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,(R Z5772 u124 124),Z1381,Z1381⟩,Z2450,Z3868⟩,⟨⟨Z625,(R Z5301 u124 124),Z625,Z625⟩,⟨Z1743,Z5867,Z1743,Z1743⟩,(R Z2740 u54 54),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z859,Z5420,Z859,Z859⟩,⟨(R u71 Z2016 71),Z6988,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57),(R (R (R Z4874 u12 12) u76 76) u124 124)⟩,⟨⟨Z1044,(R Z5564 u124 124),Z1044,Z1044⟩,⟨Z2233,(R Z7442 u116 116),Z2233,Z2233⟩,Z3589,Z4963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5013,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5711,Z1114,Z1114⟩,⟨Z2316,Z7639,Z2316,Z2316⟩,Z3719⟩,⟨⟨Z387,(R Z5163 u124 124),Z387,Z387⟩,⟨Z1487,Z5804,Z1487,Z1487⟩,(R u121 Z2544 121),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R Z675 u30 30),Z5335,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1805,Z6705,Z1805,Z1805⟩,Z2857,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z913,Z5470,Z913,Z913⟩,⟨Z2083,Z7114,Z2083,Z2083⟩,(R Z3233 u64 64),(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5733,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u62 Z2364 62),Z7778,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3780⟩,⟨⟨Z459,(R Z5190 u124 124),Z459,Z459⟩,⟨Z1595,(R Z5830 u124 124),Z1595,Z1595⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z5377,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,Z6807,Z1899,Z1899⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z974,Z5494,Z974,Z974⟩,⟨Z2151,Z7287,Z2151,Z2151⟩,Z3357,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5052 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1290 28),Z5758,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2434,Z3829⟩,⟨⟨(R Z517 u12 12),Z5234,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2668,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5402,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1949 u54 54),Z6926,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z2947 57),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),Z5543,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2196,(R Z7393 u116 116),Z2196,Z2196⟩,Z3505,Z4947⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5138,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5780,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2461,Z3876⟩,⟨⟨Z635,Z5306,Z635,Z635⟩,⟨(R u100 Z1751 100),(R Z5871 u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2758,(R (R Z4783 u12 12) u76 76)⟩,⟨⟨Z883,Z5425,Z883,Z883⟩,⟨(R u71 Z2022 71),(R Z7007 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5572,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2240 u123 123),Z7460,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3596,Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4977 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z5577,Z1077,Z1077⟩,⟨Z2248,Z7497,Z2248,Z2248⟩,Z3635⟩,⟨⟨(R u7 Z339 7),Z5149,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5785,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u104 Z2485 104),Z3881⟩,⟨⟨(R Z646 u69 69),Z5316,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1756,Z6071,Z1756,Z1756⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z897,Z5454,Z897,Z897⟩,⟨(R u104 (R u100 Z2062 100) 104),Z7055,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u28 Z3091 28),(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5018,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z5716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7683 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3739⟩,⟨⟨(R u65 Z418 65),Z5173,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5812 u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2556,Z4698⟩,⟨⟨(R Z700 u110 110),Z5365,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6764,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z2868,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨Z945,Z5476,Z945,Z945⟩,⟨(R u121 Z2115 121),Z7154,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z4901 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5041,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z5738,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,Z7837,Z2402,Z2402⟩,Z3789⟩,⟨⟨Z485,Z5202,Z485,Z485⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5835 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2637,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z5383,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1911,(R Z6837 u116 116),Z1911,Z1911⟩,(R u57 Z2936 57),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u28 Z979 28),Z5500,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2164,Z7298,Z2164,Z2164⟩,Z3415,Z4931⟩⟩,⟨⟨⟨Z270,Z5064,Z270,Z270⟩,⟨(R u94 Z1320 94),Z5765,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2440,Z3858⟩,⟨⟨(R Z541 u76 76),Z5273,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1706,(R Z5860 u124 124),Z1706,Z1706⟩,Z2677,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5410 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6939,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R Z1017 u92 92),Z5550,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2215,(R Z7421 u116 116),Z2215,Z2215⟩,Z3531,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5005,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5581,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u100 Z2273 100),Z7514,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3675⟩,⟨⟨(R u71 Z363 71),Z5154,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,Z5791,Z1447,Z1447⟩,(R u57 Z2509 57),Z3885⟩,⟨⟨(R Z651 u69 69),Z5321,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1788 u36 36),(R Z6341 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2827,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z904,Z5460,Z904,Z904⟩,⟨(R u104 Z2070 104),Z7069,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4888 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5025,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,Z5726,Z1195,Z1195⟩,⟨(R Z2347 u125 125),(R Z7703 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3759⟩,⟨⟨(R u65 Z427 65),Z5178,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5818,Z1553,Z1553⟩,(R Z2585 u54 54),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z5369,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6791 u116 116),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R Z2876 u87 87),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R Z966 u87 87),Z5485,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2123 121),Z7169,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323,Z4911⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5045 u124 124),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u121 Z1271 121),Z5744,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2413,Z3805⟩,⟨⟨(R Z489 u76 76),Z5212,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5844,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2658,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R u32 Z772 32),Z5390,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1921 u69 69),Z6888,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2940 57),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z983,Z5532,Z983,Z983⟩,⟨(R (R Z2185 u110 110) u122 122),Z7332,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3428,Z4937⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5083,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1341,Z5769,Z1341,Z1341⟩,Z2446,Z3862⟩,⟨⟨Z602,(R Z5283 u124 124),Z602,Z602⟩,⟨(R u100 Z1739 100),(R Z5864 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2689 u36 36),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5415 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6957 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5559,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2224,Z7438,Z2224,Z2224⟩,Z3568,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5009,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5586 u124 124),Z1103,Z1103⟩,⟨Z2299,Z7584,Z2299,Z2299⟩,Z3710⟩,⟨⟨(R u71 Z368 71),Z5160,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1471 u30 30),Z5799,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2538 121),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z657,Z5326,Z657,Z657⟩,⟨(R u100 Z1796 100),(R Z6527 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2853,(R (R Z4798 u12 12) u76 76)⟩,⟨⟨Z909,Z5467,Z909,Z909⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7078,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3211,(R (R (R Z4892 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5033,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1220,(R Z5730 u124 124),Z1220,Z1220⟩,⟨(R u62 Z2358 62),(R Z7728 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3775⟩,⟨⟨Z436,(R Z5185 u124 124),Z436,Z436⟩,⟨Z1566,(R Z5826 u124 124),Z1566,Z1566⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z5373,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z6798,Z1871,Z1871⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z971,Z5490,Z971,Z971⟩,⟨Z2131,Z7193,Z2131,Z2131⟩,Z3352,Z4915⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5049 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5750 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2431,Z3826⟩,⟨⟨Z493,Z5229,Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z5850 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2664 u116 116) u123 123),(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5395 u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1931,Z6919,Z1931,Z1931⟩,(R u57 Z2944 57),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z5538,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2189,Z7366,Z2189,Z2189⟩,Z3456,Z4944⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5109,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z5773,Z1384,Z1384⟩,Z2451,Z3873⟩,⟨⟨Z626,Z5302,Z626,Z626⟩,⟨Z1746,(R Z5868 u124 124),Z1746,Z1746⟩,(R Z2741 u54 54),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z864,Z5421,Z864,Z864⟩,⟨(R u71 Z2018 71),(R Z6990 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57),(R (R Z4875 u12 12) u76 76)⟩,⟨⟨Z1046,Z5565,Z1046,Z1046⟩,⟨(R Z2236 u123 123),Z7457,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3591,(R Z4964 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1116 94),Z5712,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2318,(R Z7641 u116 116),Z2318,Z2318⟩,Z3722⟩,⟨⟨(R u1 Z389 1),Z5165,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u125 125),Z5808,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2547 121),(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z676 u30 30),Z5336,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1817,Z6717,Z1817,Z1817⟩,Z2859,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z914,(R Z5471 u124 124),Z914,Z914⟩,⟨(R u57 Z2086 57),Z7124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3234 u64 64),(R (R (R Z4896 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5734,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u62 Z2365 62),Z7779,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3782⟩,⟨⟨(R Z461 u12 12),Z5191,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1598,Z5831,Z1598,Z1598⟩,Z2613,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),Z5378,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,Z6814,Z1900,Z1900⟩,(R u104 Z2914 104),(R (R Z4823 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),Z5495,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2157,Z7289,Z2157,Z2157⟩,Z3375,Z4923⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨(R u28 Z1291 28),(R Z5759 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2435,Z3830⟩,⟨⟨Z531,Z5260,Z531,Z531⟩,⟨(R u65 Z1700 65),(R Z5855 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2670,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5404,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u40 40) u54 54),Z6928,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,(R u57 Z2948 57),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z997,Z5544,Z997,Z997⟩,⟨Z2198,Z7394,Z2198,Z2198⟩,Z3519,Z4948⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5139,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5781 u124 124),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R Z2475 u40 40) u64 64),Z3877⟩,⟨⟨Z637,(R Z5308 u124 124),Z637,Z637⟩,⟨(R u100 Z1752 100),(R Z5872 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2761,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z885,Z5426,Z885,Z885⟩,⟨(R u71 Z2023 71),Z7031,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5573,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2241 u123 123),Z7483,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3614,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4978,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5578,Z1079,Z1079⟩,⟨Z2254,(R Z7499 u116 116),Z2254,Z2254⟩,Z3642⟩,⟨⟨(R u7 Z342 7),Z5150,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5786 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u104 Z2489 104),Z3882⟩,⟨⟨(R Z647 u69 69),Z5317,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1758,(R Z6095 u116 116),Z1758,Z1758⟩,(R Z2771 u125 125),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z899,Z5457,Z899,Z899⟩,⟨(R u104 (R u100 Z2067 100) 104),Z7059,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R Z3092 u64 64),(R (R Z4885 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5019 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5720,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7684,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3741⟩,⟨⟨(R u65 Z421 65),Z5175,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5815,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2560,Z4710⟩,⟨⟨(R u7 Z707 7),Z5366,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6775,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R Z2873 u87 87),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z947,Z5478,Z947,Z947⟩,⟨(R u121 Z2117 121),Z7159,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4902 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5042,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1265 121),Z5740,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2403,Z7839,Z2403,Z2403⟩,Z3793⟩,⟨⟨Z486,Z5203,Z486,Z486⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5837 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2651,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z5385,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,Z6853,Z1914,Z1914⟩,(R u57 Z2937 57),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨Z980,(R Z5501 u124 124),Z980,Z980⟩,⟨Z2166,Z7300,Z2166,Z2166⟩,Z3422,Z4933⟩⟩,⟨⟨⟨Z290,(R Z5071 u124 124),Z290,Z290⟩,⟨Z1322,(R Z5766 u124 124),Z1322,Z1322⟩,Z2441,Z3859⟩,⟨⟨(R Z543 u76 76),Z5274,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1712,Z5861,Z1712,Z1712⟩,Z2679,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5411,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z6942,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5552,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2217,Z7425,Z2217,Z2217⟩,Z3534,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5006,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5582 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z2279 100),Z7518,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3677⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5155 u124 124),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1461,Z5793,Z1461,Z1461⟩,(R u57 Z2512 57),Z3886⟩,⟨⟨Z652,Z5322,Z652,Z652⟩,⟨(R Z1790 u36 36),(R Z6343 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2830,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z905,Z5464,Z905,Z905⟩,⟨(R u104 Z2071 104),Z7071,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1197 32),Z5727,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u62 Z2351 62),Z7711,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3760⟩,⟨⟨(R u65 Z428 65),Z5180,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1554 32),Z5819,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2586 u54 54),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z5370,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1859 100),Z6793,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2877 u87 87),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R Z968 u87 87),(R Z5486 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u121 Z2125 121),Z7173,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3335,Z4912⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5046,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u121 Z1274 121),(R Z5745 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2428,Z3806⟩,⟨⟨(R Z490 u76 76),Z5215,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5845 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2660 u116 116) u123 123),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R u32 Z774 32),Z5392,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1922 u69 69),Z6892,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z2941 57),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5534,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2186 u122 122),Z7342,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3443,Z4938⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5085,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1358,Z5770,Z1358,Z1358⟩,Z2448,Z3863⟩,⟨⟨Z605,(R Z5290 u124 124),Z605,Z605⟩,⟨(R u100 Z1740 100),Z5865,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2719,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5416,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6978,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z3019 57),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z1023,Z5560,Z1023,Z1023⟩,⟨Z2228,Z7440,Z2228,Z2228⟩,Z3569,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5010 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1107 94),Z5709,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2304,(R Z7586 u116 116),Z2304,Z2304⟩,Z3713⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5161,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1472 u30 30),(R Z5800 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2541 121),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z663,Z5330,Z663,Z663⟩,⟨(R u100 Z1797 100),Z6597,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2854,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z910,Z5468,Z910,Z910⟩,⟨(R u104 Z2076 104),Z7091,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3231,(R (R Z4893 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z5034 u124 124),Z87,Z87⟩,⟨Z1221,Z5731,Z1221,Z1221⟩,⟨(R u62 Z2360 62),(R Z7730 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3776⟩,⟨⟨Z440,(R Z5188 u124 124),Z440,Z440⟩,⟨Z1591,Z5827,Z1591,Z1591⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z5375,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,Z6802,Z1879,Z1879⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),(R Z5492 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2136,Z7261,Z2136,Z2136⟩,Z3353,(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5050,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5752 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2432,Z3827⟩,⟨⟨(R Z514 u12 12),Z5231,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5852 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2665 u123 123),(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5400,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z1945 u40 40) u54 54),Z6923,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R u57 Z2945 57),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u28 Z988 28),Z5541,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2190,Z7367,Z2190,Z2190⟩,Z3458,Z4945⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5111,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5777 u124 124),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2452,Z3874⟩,⟨⟨Z629,Z5304,Z629,Z629⟩,⟨(R u100 Z1749 100),(R Z5869 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2744 u54 54),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z877,Z5423,Z877,Z877⟩,⟨(R u71 Z2019 71),Z6991,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z1058,Z5566,Z1058,Z1058⟩,⟨(R Z2238 u123 123),Z7458,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3594,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5015,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1119 94),Z5713,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2320,Z7656,Z2320,Z2320⟩,Z3733⟩,⟨⟨(R u1 Z392 1),Z5169,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5809 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2548 121),Z4578⟩,⟨⟨(R Z677 u30 30),(R Z5338 u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6719,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2862,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z915,Z5472,Z915,Z915⟩,⟨(R u57 Z2089 57),Z7141,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3235 u64 64),(R (R Z4897 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5038,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5735,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u62 Z2367 62),Z7783,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3783⟩,⟨⟨Z473,(R Z5192 u124 124),Z473,Z473⟩,⟨(R (R Z1600 u87 87) u96 96),Z5832,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2623,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z5379,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R Z6816 u116 116),Z1902,Z1902⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩,⟨⟨Z976,Z5496,Z976,Z976⟩,⟨Z2159,Z7294,Z2159,Z2159⟩,Z3384,Z4926⟩⟩,⟨⟨⟨Z265,(R Z5054 u124 124),Z265,Z265⟩,⟨(R u28 Z1302 28),Z5761,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2437,Z3833⟩,⟨⟨Z535,(R Z5266 u124 124),Z535,Z535⟩,⟨(R u65 Z1701 65),Z5856,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2671,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5406 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1951 104),Z6933,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2961 121),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z999,Z5546,Z999,Z999⟩,⟨Z2207,Z7399,Z2207,Z2207⟩,Z3521,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5141,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R Z1393 u123 123),Z5782,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R Z2477 u64 64),Z3878⟩,⟨⟨Z638,(R Z5310 u124 124),Z638,Z638⟩,⟨(R u100 Z1753 100),Z6041,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z891,Z5428,Z891,Z891⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z7032 u116 116),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u57 Z3033 57),(R (R (R Z4881 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z1074 u69 69),Z5574,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2242,(R Z7484 u116 116),Z2242,Z2242⟩,Z3615,Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5002,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5579 u124 124),Z1082,Z1082⟩,⟨Z2269,Z7508,Z2269,Z2269⟩,Z3665⟩,⟨⟨(R u71 Z361 71),Z5152,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5787,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R (R Z2503 u110 110) u128 128),Z3883⟩,⟨⟨(R Z649 u69 69),Z5319,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1763,Z6155,Z1763,Z1763⟩,Z2825,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z902,Z5458,Z902,Z902⟩,⟨(R u104 (R u100 Z2068 100) 104),Z7061,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z5722,Z1182,Z1182⟩,⟨(R (R Z2345 u110 110) u125 125),Z7701,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3756⟩,⟨⟨(R u65 Z422 65),(R Z5176 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5816 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R Z2581 u54 54),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5367,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1853 100),Z6780,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2874 u87 87),(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z952,(R Z5479 u124 124),Z952,Z952⟩,⟨(R u121 Z2119 121),Z7167,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3263 u123 123) u125 125),(R (R (R Z4903 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5043,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u121 Z1268 121),(R Z5741 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2404,Z7850,Z2404,Z2404⟩,Z3801⟩,⟨⟨(R Z487 u76 76),Z5204,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u32 Z1614 32),Z5838,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2652,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z754,Z5387,Z754,Z754⟩,⟨(R Z1919 u69 69),Z6878,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2938 57),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z5502,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2171,Z7303,Z2171,Z2171⟩,Z3424,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5073,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u94 Z1331 94),Z5767,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2443,Z3860⟩,⟨⟨(R Z544 u76 76),(R Z5275 u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1729,(R Z5862 u124 124),Z1729,Z1729⟩,Z2681,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5413 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),(R Z6944 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5556,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2219,Z7430,Z2219,Z2219⟩,Z3546,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5007,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5583,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7520 u116 116),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3707⟩,⟨⟨(R u71 Z366 71),Z5157,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),(R Z5794 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2518 57),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z653,Z5323,Z653,Z653⟩,⟨(R u100 Z1793 100),Z6477,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2836,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z906,Z5465,Z906,Z906⟩,⟨(R u104 (R u100 Z2073 100) 104),Z7073,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u62 Z3182 62),(R (R Z4890 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5030,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1200 32),Z5728,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u62 Z2354 62),Z7722,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3762⟩,⟨⟨(R u65 Z430 65),(R Z5181 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1557 32),(R Z5821 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2596,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5371 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6794,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2878,(R (R Z4817 u12 12) u76 76)⟩,⟨⟨(R Z969 u87 87),Z5488,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2126 121),Z7179,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337,Z4913⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5047,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u121 Z1276 121),Z5746,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2429,Z3809⟩,⟨⟨Z491,Z5218,Z491,Z491⟩,⟨(R u1 Z1672 1),Z5846,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2661 u116 116) u123 123),(R (R Z4758 u12 12) u76 76)⟩,⟨⟨Z788,Z5393,Z788,Z788⟩,⟨(R Z1923 u69 69),Z6894,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2942 57),(R (R (R Z4857 u12 12) u76 76) u124 124)⟩,⟨⟨(R u28 Z985 28),Z5536,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7349,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3451,Z4941⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5105,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1379,Z5771,Z1379,Z1379⟩,Z2449,Z3866⟩,⟨⟨Z609,Z5298,Z609,Z609⟩,⟨(R u100 Z1741 100),(R Z5866 u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2735,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5417 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6980 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3020 57),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z1032,Z5562,Z1032,Z1032⟩,⟨Z2230,Z7441,Z2230,Z2230⟩,Z3570,Z4962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u94 Z1110 94),Z5710,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2310,(R Z7628 u116 116),Z2310,Z2310⟩,Z3716⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5162,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1485,Z5802,Z1485,Z1485⟩,(R u121 Z2542 121),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z667,Z5333,Z667,Z667⟩,⟨(R u100 Z1799 100),(R Z6695 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2856,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z911,Z5469,Z911,Z911⟩,⟨(R u104 Z2080 104),Z7103,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R Z3232 u64 64),(R (R Z4894 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1227,Z5732,Z1227,Z1227⟩,⟨(R u62 Z2362 62),Z7772,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3778⟩,⟨⟨Z458,Z5189,Z458,Z458⟩,⟨Z1592,Z5829,Z1592,Z1592⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z5376,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z6804 u116 116),Z1893,Z1893⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨Z973,Z5493,Z973,Z973⟩,⟨Z2147,Z7262,Z2147,Z2147⟩,Z3355,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5051,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1288,Z5756,Z1288,Z1288⟩,Z2433,Z3828⟩,⟨⟨(R Z515 u12 12),(R Z5233 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1695 65),Z5853,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2667,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5401 u124 124),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1948 u40 40) u54 54),Z6925,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,(R u57 Z2946 57),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z989,Z5542,Z989,Z989⟩,⟨Z2194,Z7392,Z2194,Z2194⟩,Z3491,Z4946⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5113 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5779,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2454,Z3875⟩,⟨⟨Z632,(R Z5305 u124 124),Z632,Z632⟩,⟨(R u100 Z1750 100),Z5870,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2757,(R (R (R Z4782 u12 12) u76 76) u124 124)⟩,⟨⟨Z882,Z5424,Z882,Z882⟩,⟨(R u71 Z2021 71),Z7005,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5570 u124 124),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2239 u123 123),(R Z7459 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3595,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1125 u118 118),Z5714,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2332,Z7659,Z2332,Z2332⟩,Z3735⟩,⟨⟨(R u1 Z398 1),(R Z5170 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5810,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2550 121),Z4610⟩,⟨⟨(R Z678 u30 30),Z5339,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u100 Z1846 100),Z6720,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2863,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z917,Z5473,Z917,Z917⟩,⟨(R u57 Z2095 57),(R Z7143 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3257,(R (R Z4898 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5039,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R Z5736 u124 124),Z1235,Z1235⟩,⟨(R u62 Z2368 62),Z7791,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3784⟩,⟨⟨Z476,Z5198,Z476,Z476⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5833 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2634,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5380 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,Z6818,Z1903,Z1903⟩,(R u57 Z2933 57),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨Z977,(R Z5497 u124 124),Z977,Z977⟩,⟨Z2161,Z7295,Z2161,Z2161⟩,Z3388,Z4927⟩⟩,⟨⟨⟨Z267,(R Z5056 u124 124),Z267,Z267⟩,⟨(R Z1313 u30 30),Z5762,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2438,Z3840⟩,⟨⟨Z538,Z5269,Z538,Z538⟩,⟨(R u65 Z1703 65),(R Z5858 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2673,(R (R (R Z4766 u12 12) u76 76) u124 124)⟩,⟨⟨(R u65 Z840 65),Z5408,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1954 104),Z6935,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2962 121),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z1002,Z5547,Z1002,Z1002⟩,⟨Z2210,Z7407,Z2210,Z2210⟩,Z3524,Z4951⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5146 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5783,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2478 u40 40) u64 64),Z3879⟩,⟨⟨Z641,(R Z5312 u124 124),Z641,Z641⟩,⟨(R u100 Z1754 100),Z6043,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z892,(R Z5429 u124 124),Z892,Z892⟩,⟨(R u104 Z2058 104),Z7033,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u28 Z3080 28),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5575 u124 124),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2243,(R Z7486 u116 116),Z2243,Z2243⟩,Z3619,Z4974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27037 ok27037)
