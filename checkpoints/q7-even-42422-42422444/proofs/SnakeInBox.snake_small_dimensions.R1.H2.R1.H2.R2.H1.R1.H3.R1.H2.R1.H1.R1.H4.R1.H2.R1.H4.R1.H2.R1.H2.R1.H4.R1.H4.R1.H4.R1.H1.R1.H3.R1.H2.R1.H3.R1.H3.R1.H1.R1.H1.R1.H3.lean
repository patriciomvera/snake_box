import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4832264203) (lf 57349) (lf 57349)) (node (lf 129205167038635) (lf 13690830920) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7969714100451206758426) (lf 2023603) (lf 2023603))) (node (node (lf 11611119757) (lf 12214255640) (lf 11611119757) (lf 11611119757)) (node (lf 34638307680295) (lf 8486367059599694495788) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 5682263782215928414216) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 7969822193439333613606) (lf 3260685) (lf 3260685))) (node (node (lf 117659959222418) (lf 94568469331996) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732417495893667069982) (lf 837769592691966006) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 995415378645057692) (lf 8781541966586139164680) (lf 995415378645057692) (lf 995415378645057692)) (lf 3440955)) (node (node (lf 4228112407) (lf 1116978477548699676) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 8412670166292385923136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 7969687075554907602964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 1335443) (lf 1035930175722176523) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 117661971955796) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 981902372954128470) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 7231916398394055458848) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712265) (lf 954857684640038936) (lf 1712265) (lf 1712265)) (node (lf 105015642742935) (lf 981879283209945132) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 5903651732698609958920) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490073) (lf 7231952435987167510576) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 774704902646890524) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624272048) (lf 918834385984782390) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332287299617) (lf 7674512144379207122956) (lf 53332287299617) (lf 53332287299617)) (lf 3260743)) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1116998268757999680) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7231952420594004721684) (lf 131407411765419) (lf 131407411765419)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 1053954470104891403) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 1053968763756265568) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941725) (lf 6789149506826970382372) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 1116994970222805016) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 954868679756480564) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221012) (lf 7305649318299359805448) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326241) (lf 7674737348549831868472) (lf 3326241) (lf 3326241))) (node (node (lf 120409073868947) (lf 819740900531290140) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 9150639002936354357302) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7969687071156861091852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211601)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173263995074) (lf 116554675683400) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906480301) (lf 7969714098252183502870) (lf 15906480301) (lf 15906480301)) (lf 85763786211339))) (node (node (node (lf 1188989885655097350) (lf 1053967664244621323) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12550856883) (lf 1116987273641361452) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1103500667773452336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 8781478931584518651940) (lf 3252619) (lf 3252619))) (node (node (lf 116558232961156) (lf 963886874261880856) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814563866) (lf 1117004865827602484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350171) (lf 7231952413996934955016) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178801) (lf 8781623065464292442182) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682651) (lf 85768350007324) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311491) (lf 981890277923422272) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 7969786150348663422988) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539287)) (node (node (lf 88859811120685952352403462) (lf 117660227125306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 1035953265466703944) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941681) (lf 7969822184643240591382) (lf 1941681) (lf 1941681)) (lf 963856087935844363)))) (node (node (node (node (lf 548869) (lf 119852807651339) (lf 548869) (lf 548869)) (node (lf 128655344107691) (lf 786504) (lf 128655344107691) (lf 128655344107691)) (node (lf 53331750395977) (lf 8412679184486756958292) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019663920054450) (lf 7231952423892539605018) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 918828892453707908) (lf 13690830872) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104703966975552176150) (lf 954857684640268332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 7231790284410349322248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 7969849215037097885734) (lf 3211535) (lf 3211535))) (node (node (lf 31337759301653) (lf 105563585773596) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575607) (lf 7896071254737473241142) (lf 12953575607) (lf 12953575607)) (node (lf 105784551419033653416149022) (lf 5534689831825006821388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162431)) (node (node (lf 35736342749213) (lf 8634112140179386712092) (lf 35736342749213) (lf 35736342749213)) (node (lf 14362927298) (lf 963875879816708160) (lf 14362927298) (lf 14362927298)) (node (lf 2040037) (lf 7674566191972782178324) (lf 2040037) (lf 2040037)) (lf 3359079))) (node (node (node (lf 1089541) (lf 112155286896647) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 126458065109076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 1053959967663194198) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 7231952427191074488352) (lf 2023639) (lf 2023639))) (node (node (lf 936845490254872712) (lf 105557411659800) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 6789122469836043321352) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 7674728336952530599984) (lf 3244315) (lf 3244315))) (node (node (lf 48932092911641) (lf 8633850931400998748188) (lf 48932092911641) (lf 48932092911641)) (node (lf 106115221553312) (lf 8634031089679745056822) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 6051207673089068548108) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 6644097059) (lf 12214255668) (lf 6644097059) (lf 6644097059)) (node (lf 12101460473106039078920) (lf 8634112159970596012096) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071986469458493610) (lf 7969849205141493235732) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539315))) (node (node (node (lf 13221666949) (lf 1035944469373550603) (lf 13221666949) (lf 13221666949)) (node (lf 167129056133164) (lf 16643981408) (lf 167129056133164) (lf 167129056133164)) (node (lf 117112149942421) (lf 9150639028225121796196) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577716415) (lf 7674611236765148987428) (lf 16577716415) (lf 16577716415))) (node (node (lf 29138736029715) (lf 105559559241752) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524816023577) (lf 1026926274868150324) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644776150) (lf 7231871349203642138632) (lf 16644776150) (lf 16644776150)) (node (lf 3260711) (lf 7969930289725995352120) (lf 3260711) (lf 3260711))) (node (node (lf 981886983818403986) (lf 837755299040804892) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 9150449853951027707962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 7231844329804901122060) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)) (node (node (lf 94569074278532) (lf 116560447045686) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 1117009263874179144) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493627121710) (lf 7231862349700968775702) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 112155286503435))) (node (node (node (lf 352267) (lf 1117021358502264843) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 819749696624312364) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 1103500669249847366) (lf 122610110882003) (lf 122610110882003)) (node (lf 3514795) (lf 7969876235535350530084) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 1117009263874179096) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8781478916191355863048) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 720662262378037388) (lf 7896161312436369653788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311429) (lf 1053947873035092032) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 7969822179145682452492) (lf 16577847527) (lf 16577847527)) (lf 3473755)) (node (node (lf 126456052375714) (lf 128655343566906) (lf 126456052375714) (lf 126456052375714)) (node (lf 8117504253868195217548) (lf 1117021358502264904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931)) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 954863182198259723) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 16643981384) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256791076936) (lf 1026937269984690260) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023543) (lf 7010501426313609642016) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 786456) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 1116987273641525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 5903633718300100444168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 6789194546121779052586) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 119857237147676) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356228145) (lf 8486367065097252634678) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913148743045081579550) (lf 6124985642184786214924) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 53330676293661) (lf 102266124582956) (lf 53330676293661) (lf 53330676293661)) (node (lf 126458200121538) (lf 981890278326222912) (lf 126458200121538) (lf 126458200121538)) (node (lf 1630363545429098570) (lf 7231862348601457147924) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539))) (node (node (node (lf 4630585349) (lf 126450682888203) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 14362083414) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1026940568519573594) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7969822190140798730272) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 125351036878872) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1026920777309929524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 7453205256490795139080) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 7305766438277950718008) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 85768349843484) (lf 1269787) (lf 1269787)) (node (lf 5570601027) (lf 9150548930943806783542) (lf 5570601027) (lf 5570601027)) (node (lf 15772459235) (lf 7453160222693544607756) (lf 15772459235) (lf 15772459235)) (lf 3293515)) (node (node (lf 15235063971) (lf 14227767348) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 963882476215304264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 7969876226739257507860) (lf 15906726117) (lf 15906726117)) (lf 3424633))) (node (node (node (lf 188423) (lf 117654187327499) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 136355146301546) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1103472078591655956) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510599358) (lf 7674638258362913259556) (lf 16510599358) (lf 16510599358))) (node (node (lf 46732801155093) (lf 112155286896664) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261814) (lf 112155286896692) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 7231889363602151653384) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7674728344649111994430) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 7527136358968959959068) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 1026922976333332538) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (lf 3473749)) (node (node (lf 1026915284114751620) (lf 125356540198966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12248998395249496195084) (lf 1117010363385823304) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958123) (lf 6494019608349008805910) (lf 1958123) (lf 1958123)) (lf 6442647563))) (node (node (node (lf 42334217805837) (lf 864776894657298456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869908) (lf 9150422824656682041388) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881943) (lf 5903588682303826657288) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 7969930278730879074340) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 119853210615832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155389082) (lf 1117012562409111604) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 7969849198544423469064) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473717)) (node (node (lf 990879889489035404) (lf 8486457122796149047324) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026932878448541828) (lf 8043699256020504772672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 6789077440436839301140) (lf 15503777959) (lf 15503777959)) (lf 3244383)) (node (node (lf 58827831877675) (lf 116561118134336) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 963882476886474828) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7674755344256643710998) (lf 679987) (lf 679987)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992771199516683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 13690994764) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 8634103163766457532500) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7969732118148251156512) (lf 7986798679) (lf 7986798679))) (node (node (lf 1450125) (lf 16643981336) (lf 1450125) (lf 1450125)) (node (lf 135802102669463) (lf 8634031084182186917932) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 7231799291609604079624) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 7969822195638356869162) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 128653330300956) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953509409) (lf 954863182198407222) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (lf 3342661)) (node (node (lf 10625756967207516225564) (lf 116559775957036) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852103) (lf 9150566950839874437184) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 7969741118750436147220) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 954875276826345483) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 9150639022727563657306) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 7969876233336327274528) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161191059) (lf 100060390408216) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 102261024309300) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769369) (lf 6272631650169745866760) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 7674728341350577111096) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 1116978477548339228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1035927976699232310) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7231817308207136849932) (lf 15504007363) (lf 15504007363)) (lf 3457357)) (node (node (lf 12013887651) (lf 15301640244) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 1035940071326974024) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941709) (lf 7969930269934786052116) (lf 1941709) (lf 1941709)) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 1117012562409111563) (lf 40133852209157) (lf 40133852209157)) (node (lf 3691421747) (lf 954857684640104492) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1103483074781839396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991297) (lf 7453313358275015016484) (lf 991297) (lf 991297))) (node (node (lf 117108525670533) (lf 125351037042712) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 125351037042740) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 7231916385199915925512) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375405) (lf 8781541999571487998020) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305635340) (lf 8486367050803601473564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042021381) (lf 8634103149472806371386) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 6789167508031340363788) (lf 56631493189671) (lf 56631493189671)) (lf 3408215)) (node (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082885) (lf 125351037239368) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958097) (lf 7969786155846221561878) (lf 1958097) (lf 1958097)) (lf 85765396856843))) (node (node (node (lf 9887797121271134789642) (lf 1035913683047514136) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 7231754255613330292744) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 7231952430489609371686) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 136347495694360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 1053967664244621364) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 7969876220142187741192) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 6375612447) (lf 9150566931048665137180) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 9150503900445091135552) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 6789095454835348815892) (lf 135805726941383) (lf 135805726941383)) (lf 3440993)) (node (node (lf 90068884478223274941366282) (lf 125357211287616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1035940071327137868) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 6789122479731647971354) (lf 2007251) (lf 2007251)) (lf 786443))))) (node (node (node (node (node (lf 90117) (lf 112155286732811) (lf 90117) (lf 90117)) (node (lf 129205167022243) (lf 14227767368) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6789140494130157486106) (lf 1859795) (lf 1859795))) (node (node (lf 13758603405) (lf 12482723864) (lf 13758603405) (lf 13758603405)) (node (lf 34638307581975) (lf 8633941012189639344172) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 5903624711100845686792) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293453) (lf 8191183122324250886182) (lf 3293453) (lf 3293453))) (node (node (lf 14362787991) (lf 10469408796) (lf 14362787991) (lf 14362787991)) (node (lf 11732412989545260630046) (lf 9150422830154240180278) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 6375596055) (lf 8486529180390187106332) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 8486457142587358347328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892581) (lf 6789122476433113088020) (lf 1892581) (lf 1892581)) (lf 3457381))) (node (node (node (lf 1597587) (lf 1116994970222805003) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 119860995244116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 9150566962934502342742) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 7305703374689027883040) (lf 16712130775) (lf 16712130775))) (node (node (lf 1450145) (lf 94564442800152) (lf 1450145) (lf 1450145)) (node (lf 135802505322663) (lf 9150566939844758159404) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 6789095448238279049224) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522841) (lf 7305739412282139934768) (lf 3522841) (lf 3522841))) (node (node (lf 48932092846101) (lf 7527046286976412385308) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115624272032) (lf 8412634131997808754742) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510223393) (lf 7969660049559096819724) (lf 6510223393) (lf 6510223393)) (lf 3293511)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 8486529200181396406336) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 7305739396888977145876) (lf 129207851638955) (lf 129207851638955)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 963886874261880843) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 15301640288) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237843) (lf 1117019159478976608) (lf 121510599237843) (lf 121510599237843)) (node (lf 16376496348) (lf 7231871364596804927524) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161240211) (lf 105557948629016) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 963875879145439284) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564376788) (lf 7674584199774221926408) (lf 14564376788) (lf 14564376788)) (node (lf 3227941) (lf 7969885253729721565240) (lf 3227941) (lf 3227941))) (node (node (lf 102265051635858) (lf 8633895967397272535068) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235342531) (lf 864793387868880954) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 6051252709085342334988) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 88255274414894044026257412) (lf 105565330604086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128657491845314) (lf 1026937269984591944) (lf 128657491845314) (lf 128657491845314)) (node (lf 1957999) (lf 6272631657866327261206) (lf 1957999) (lf 1957999)) (lf 196619))) (node (node (node (lf 1122436) (lf 1117018059967332363) (lf 1122436) (lf 1122436)) (node (lf 12282388643) (lf 7084369473998944649260) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1103500668310323256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 7305793448880598712356) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 116554675683352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 116554675683380) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733439179) (lf 7305739390291907379208) (lf 121510733439179) (lf 121510733439179)) (lf 3211569)) (node (node (lf 86322065875085) (lf 1116978477548503068) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 105559559307328) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 7231952416195958210572) (lf 16040911075) (lf 16040911075)) (lf 3227993)) (node (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 1053967664244621384) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906513073) (lf 7969849206241004863510) (lf 15906513073) (lf 15906513073)) (lf 981870486713761803)))) (node (node (node (node (lf 548871) (lf 136347495333895) (lf 548871) (lf 548871)) (node (lf 1053944578930204834) (lf 15301640264) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396644407632502292552) (lf 9150548947436481200212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2040053) (lf 7305739400187512029210) (lf 2040053) (lf 2040053))) (node (node (lf 253963) (lf 14227767320) (lf 253963) (lf 253963)) (node (lf 105015777091763) (lf 963864884029227052) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 7305577260705321746440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 7305793449980110340134) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 10469572636) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325111) (lf 8043645207327418089526) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520478) (lf 5682263784414951669772) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3244351)) (node (node (lf 53330676293663) (lf 9150638988642703196188) (lf 53330676293663) (lf 53330676293663)) (node (lf 15436669122) (lf 8412679173491640680512) (lf 15436669122) (lf 15436669122)) (node (lf 16644882660) (lf 7969714097152671875092) (lf 16644882660) (lf 16644882660)) (lf 3359083))) (node (node (node (lf 872488965) (lf 116553870278667) (lf 872488965) (lf 872488965)) (node (lf 1062946280693858444) (lf 128657088397396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 1117010363385905238) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 7305739403486046912544) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 4832264216) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9150638997438796218412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 7010483398720960593928) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7969876242132420296752) (lf 3277083) (lf 3277083))) (node (node (lf 48932092846089) (lf 9150359765465805717532) (lf 48932092846089) (lf 48932092846089)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 6272568601973985820684) (lf 7181475939) (lf 7181475939)) (lf 3490121)) (node (node (lf 11208532131) (lf 12885426228) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9150620994035402981440) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 7305793440084505690132) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1053958868151468043) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381430828) (lf 126459138850916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510599237829) (lf 1103500665089097736) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040845503) (lf 7969759141945038684196) (lf 16040845503) (lf 16040845503))) (node (node (lf 29139004497941) (lf 1026926274868150296) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 1035933474257109044) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644776148) (lf 7305658325498614562824) (lf 16644776148) (lf 16644776148)) (node (lf 3309863) (lf 8191327247407931654200) (lf 3309863) (lf 3309863))) (node (node (lf 119859250946194) (lf 8486340029205837201436) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 918836583665827898) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 7305631306099873546252) (lf 195719848296484) (lf 195719848296484)) (lf 3375445)) (node (node (lf 125355869642914) (lf 117659958689846) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 117654187327560) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 7969732112650693017622) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 116553869885451))) (node (node (node (lf 614411) (lf 10469212184) (lf 614411) (lf 614411)) (node (lf 837769598262853778) (lf 8412535047308448284716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 1103500669920936016) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 117654187327512) (lf 47830836387863) (lf 47830836387863)) (node (lf 102816351084699) (lf 117654187327540) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 7231979435594699227144) (lf 122610245001371) (lf 122610245001371)) (lf 3375413)) (node (node (lf 990879889489084564) (lf 8043735265026314502172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182341) (lf 1116998268757803072) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 7969876222341210996748) (lf 16040911047) (lf 16040911047)) (lf 3490139)) (node (node (lf 15436529831) (lf 136351925076026) (lf 15436529831) (lf 15436529831)) (node (lf 8707800064226900869260) (lf 954875277631717452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 7969876227838769135638) (lf 974899) (lf 974899)) (lf 11543085067)))) (node (node (node (node (lf 286739) (lf 963870381587218443) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 116561923440716) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712333) (lf 1035944469373648980) (lf 1712333) (lf 1712333)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593105864873558022) (lf 15301640216) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 105015777091735) (lf 918828888426643500) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 6051207670890045292552) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 7231916403891613597738) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301641) (lf 10469769244) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356228129) (lf 8633941017687197483062) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967070935) (lf 6272559594774731063308) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 53330676293657) (lf 105564659515436) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 8412697187890150195264) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 7674584206371291693076) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539307))) (node (node (node (lf 1409392645) (lf 128649974579211) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1035947767908532314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 8191183119025716002848) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 126450682724376) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1116992771199516724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 7674566185375712411656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490077) (lf 7969849224932702535736) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 1026906483658752028) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 981884780768084022) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 7674521151578461880332) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 11476983971) (lf 14362001460) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 981896874993221704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 7674737328758622568468) (lf 15906726093) (lf 15906726093)) (lf 3449251))) (node (node (node (lf 319495) (lf 1117010363385823243) (lf 319495) (lf 319495)) (node (lf 1450157) (lf 864785690750517292) (lf 1450157) (lf 1450157)) (node (lf 9003002018649834406084) (lf 1103500665894404116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15973728446) (lf 7969786163542802956324) (lf 15973728446) (lf 15973728446))) (node (node (lf 46732801187861) (lf 116553870278680) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513974) (lf 116553870278708) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 7305676339897124077576) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 7674737351848366751806) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 7896071240443822080028) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 1035930175722291258) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)) (lf 3490133)) (node (node (lf 125355869642884) (lf 126456051843126) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104460) (lf 119853210615880) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1958119) (lf 7231916392896497319958) (lf 1958119) (lf 1958119)) (lf 136347495104523))) (node (node (node (lf 9887652997285959254020) (lf 85766739034136) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363446580124630417428) (lf 864785691287486508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804250415303) (lf 6051162634893771505672) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 6789167522324991524902) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 1117012562409111576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816283967642) (lf 125351037239348) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 7305793433487435923464) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506485)) (node (node (lf 2214846491) (lf 9150539909450900865052) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 918839883542921280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 7010438369321756573716) (lf 131407143526599) (lf 131407143526599)) (lf 3277151)) (node (node (lf 58827831894059) (lf 117660629778496) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 9150548943038434689100) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7969903249436533407766) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 589835)))) (node (node (node (node (lf 1204357) (lf 102259413696523) (lf 1204357) (lf 1204357)) (node (lf 1351104630041640972) (lf 125358016593996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107619411) (lf 9150611997831264501844) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 8191093047033168429088) (lf 7986798647) (lf 7986798647))) (node (node (lf 1712269) (lf 94561490010136) (lf 1712269) (lf 1712269)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 7305586267904576503816) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 7305793452179133595690) (lf 3293463) (lf 3293463))) (node (node (lf 31338296188949) (lf 136349911810076) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115691389105) (lf 100062001168438) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 7231790286609372577804) (lf 6510338129) (lf 6510338129)) (lf 3162439)) (node (node (lf 10625756967207516225560) (lf 117659287601196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120453641) (lf 1026926274868412480) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245323) (lf 6494019607249497178132) (lf 131407546245323) (lf 131407546245323)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 981896874993221643) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 14630518874) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1035953265466703968) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 7674737335355692335136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 100062001020952) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 1116994970222805044) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426767385) (lf 6493992579054663139336) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 7969876246530466807864) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 7084369465202851627036) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 1053942375477149750) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 15235113123) (lf 15435874356) (lf 15235113123) (lf 15235113123)) (node (lf 119860459299010) (lf 1053954470104891464) (lf 119860459299010) (lf 119860459299010)) (node (lf 1941677) (lf 6051252714582900473878) (lf 1941677) (lf 1941677)) (lf 3219847))) (node (node (node (lf 1188963496369373188) (lf 126450683084811) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3959857203) (lf 94564442865708) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 1103500666968145956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 794689) (lf 7674674287159932289060) (lf 794689) (lf 794689))) (node (node (lf 85771907383428) (lf 136347495497752) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 136347495497780) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 7305703361494888349704) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 7969930296323065118788) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 8633941003393546321948) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 918839882200711232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 7453250294686092181516) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 10846928735012479320070) (lf 12482838586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510062301387) (lf 126450683084872) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958065) (lf 7231952421693516349462) (lf 1958065) (lf 1958065)) (lf 819740897712504843))) (node (node (node (lf 10537246853) (lf 1116978477548142616) (lf 10537246853) (lf 10537246853)) (node (lf 34638441930791) (lf 8043645201829859950636) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178765) (lf 7305739406784581795878) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 1053967664244621336) (lf 118209782145171) (lf 118209782145171)) (node (lf 96111964126363120197550110) (lf 1117018059967332404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 8781532959386884407304) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 2080595991) (lf 1026906483659112476) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 7896161332227578953792) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 7231817312605183361044) (lf 135805726941351) (lf 135805726941351)) (lf 3514795)) (node (node (lf 90068884532267569981440010) (lf 126456722931776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1053954470105055308) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7231844337501482516506) (lf 2007219) (lf 2007219)) (lf 15301640203))))) (node (node (node (node (node (lf 155653) (lf 116553870114827) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 14362001480) (lf 102266125508770) (lf 102266125508770)) (node (lf 1712209) (lf 9150639015030982262860) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6789149501329412243482) (lf 1859763) (lf 1859763))) (node (node (lf 13758734477) (lf 12885426200) (lf 13758734477) (lf 13758734477)) (node (lf 65425170161703) (lf 9150449846254446313516) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 6789068426640514777096) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326221) (lf 8781478932684030279718) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 100066027552796) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 7527136373262611120182) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034775) (lf 7969930263337716285448) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 6375858207) (lf 8634103132980131954716) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 8634031095177303195712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 7231844334202947633172) (lf 16711999717) (lf 16711999717)) (lf 3506533))) (node (node (node (lf 1597603) (lf 105557948629003) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 14227865684) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 1026938369496318038) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7674638256163890004000) (lf 16712130743) (lf 16712130743))) (node (node (lf 1712289) (lf 1116987273641295896) (lf 1712289) (lf 1712289)) (node (lf 135802505322647) (lf 1053936877919010860) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 6051252706886319079432) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 7969822198936891752496) (lf 3162395) (lf 3162395))) (node (node (lf 31338296188937) (lf 7822194192156302082076) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115624206496) (lf 9150503894947532996662) (lf 106115624206496) (lf 106115624206496)) (node (lf 12986944728738332016672) (lf 8191020978444014092300) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342663)) (node (node (lf 2885984291) (lf 128654404042796) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 8634103152771341254720) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458690250) (lf 7674674278363839266836) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473779))) (node (node (node (lf 13221601413) (lf 981901273039798283) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430828) (lf 15435874400) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311307530437) (lf 1117021358502264928) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577847519) (lf 6789167521225479897124) (lf 16577847519) (lf 16577847519))) (node (node (lf 7748434236364146507923) (lf 918839882200645656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 981890277923356724) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221012) (lf 7969732104954111623176) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162407) (lf 8781541992974418231352) (lf 3162407) (lf 3162407))) (node (node (lf 119857237680274) (lf 9150404801462079504412) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161633475) (lf 7896071256936496496698) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 6493974566855176880140) (lf 195719848542276) (lf 195719848542276)) (lf 3260753)) (node (node (lf 125905692565667) (lf 12214403126) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1035944469373550664) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 6493992586751244533782) (lf 61030076833871) (lf 61030076833871)) (lf 102258473893899))) (node (node (node (lf 106507) (lf 1053968763756265483) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 819749695013699628) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1103490773510832196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 7453367401470543560740) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747780) (lf 1026937269984591896) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015911276715) (lf 1026937269984591924) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 7674674271766769500168) (lf 121510733373595) (lf 121510733373595)) (lf 3244337)) (node (node (lf 121506572230797) (lf 8633995046589074866204) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377247941) (lf 1026926274868215872) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 7453313345080875483148) (lf 15504007367) (lf 15504007367)) (lf 3359067)) (node (node (lf 12215181474) (lf 12483035194) (lf 12215181474) (lf 12215181474)) (node (lf 130305886822541) (lf 1117018059967332424) (lf 130305886822541) (lf 130305886822541)) (node (lf 1712305) (lf 7305793441184017317910) (lf 1712305) (lf 1712305)) (lf 85768349646859)))) (node (node (node (node (lf 155659) (lf 136347495333899) (lf 155659) (lf 155659)) (node (lf 128655344099490) (lf 15435874376) (lf 128655344099490) (lf 128655344099490)) (node (lf 1513254010252525640) (lf 981901273442500692) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007269) (lf 6125057710773940551712) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 14362001432) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 94564443029548) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 7674512142180183867400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 7969876236634862157862) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935583414) (lf 864791190456238134) (lf 105565935583414) (lf 105565935583414)) (node (lf 12913153249393756454942) (lf 5903624713299868942348) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 35736342732825) (lf 11543150636) (lf 35736342732825) (lf 35736342732825)) (node (lf 126458200121538) (lf 8634040102376557953088) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925227) (lf 6272631656766815633428) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 119852807815179) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 9150611998930776129622) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7453313356075991760928) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 116553870114840) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 864791188308672564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 7231844327605877866504) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 7674737344151785357360) (lf 3326235) (lf 3326235))) (node (node (lf 84628054252200188107210772) (lf 864776894657495068) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4765294659) (lf 963870382258569270) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 6493929530858903093260) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 11476967587) (lf 589876) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 9150639008433912496192) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071985919098699946) (lf 7453367392674450538516) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 1117009263874179083) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 167130062790702) (lf 136354743648356) (lf 167130062790702) (lf 167130062790702)) (node (lf 121510599237781) (lf 1103463281961631756) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510730462) (lf 6789194542823244169252) (lf 16510730462) (lf 16510730462))) (node (node (lf 46731190542357) (lf 1053947873035026456) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886417590) (lf 1053947873035026484) (lf 12886417590) (lf 12886417590)) (node (lf 1794139) (lf 7969741112153366380552) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 8781623057767711047736) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 981886979388538938) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789637) (lf 7674566187574735667212) (lf 15369789637) (lf 15369789637)) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 119858981978166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1026938369496236104) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 6789149499130388987926) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 119852807421963))) (node (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 5460866824533992112136) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 7969885242734605287460) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 1026938369496236056) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155454634) (lf 1117010363385823284) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253867210) (lf 7305766411889671651336) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 990879889489084556) (lf 954848889352650780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026937276964839618) (lf 7822338327135587500096) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 7969885229540465754124) (lf 16040911015) (lf 16040911015)) (lf 3539291)) (node (node (lf 126456052375714) (lf 12885491776) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132620) (lf 8486457149184428113996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 7674737329858134196246) (lf 811091) (lf 811091)) (lf 425995)))) (node (node (node (node (lf 548883) (lf 981884780365135883) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1053958868151566420) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7305649331493499338784) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155209) (lf 15435874328) (lf 1155209) (lf 1155209)) (node (lf 101717107859607) (lf 9150503889449974857772) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 6789077433839769534472) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162391) (lf 7674638261661448142890) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 125354795368476) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967062742) (lf 6493920523659648335884) (lf 14967062742) (lf 14967062742)) (lf 3195205)) (node (node (lf 10625612834976808796184) (lf 11543314476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 48933166964805) (lf 8486484164185122619456) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 7969732111551181389844) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 136347495497735) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1117012562409160794) (lf 1744981) (lf 1744981)) (node (lf 1693419988264353848) (lf 7305793446681575456800) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10403094675) (lf 136347495333912) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 864793387331960884) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 7969714090555602108424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 7305793459875714990136) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 1035913683047710748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 9150566945342316298294) (lf 6644392003) (lf 6644392003)) (node (lf 15369789603) (lf 7969669056758351577100) (lf 15369789603) (lf 15369789603)) (lf 3375437)) (node (node (lf 12013854883) (lf 14630469684) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 112156629106760) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 7969885233938512265236) (lf 15906726061) (lf 15906726061)) (lf 3506553))) (node (node (node (lf 581639) (lf 119853210615819) (lf 581639) (lf 581639)) (node (lf 1581233) (lf 94562832252972) (lf 1581233) (lf 1581233)) (node (lf 9003002018649834406036) (lf 1103500666028621846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135255903944894) (lf 7231952429390097743908) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 83417800140907063963435012) (lf 117653516124184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 119852807815220) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224275530) (lf 7969759126551875895304) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 7674737355146901635140) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 864776896805077020) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530236715013) (lf 1116994970222919738) (lf 55530236715013) (lf 55530236715013)) (node (lf 9003074083391570215076) (lf 7969732107153134878732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539285)) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 1026940568519524424) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943847) (lf 7305703369191469744150) (lf 16040943847) (lf 16040943847)) (lf 10469212167))) (node (node (node (lf 9887797112474035109892) (lf 85768349646872) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1387137825643986964) (lf 7527136367765052981292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441649815) (lf 6272523563778688778248) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 6789194543922755797030) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546404981246148614) (lf 125351037239320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 128649974775860) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 7453367386077380771848) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 2214846487) (lf 8043744272225569259548) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 8412634137495366893632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 7674521155976508391444) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 58827831861283) (lf 119859653066816) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 981896875395989580) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7969930271034297679894) (lf 2023669) (lf 2023669)) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 954865381221548043) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 126457528238156) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 8634112170965712289876) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 8781388857392947822624) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319049) (lf 864785690750451736) (lf 1319049) (lf 1319049)) (node (lf 105015642841239) (lf 963864884700430380) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 7674521149379438624776) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 7969876238833885413418) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233365) (lf 774704901304713244) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389089) (lf 1026920777310076982) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 12953329821) (lf 119858310889516) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 1035933474257371200) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 7969759133148945661972) (lf 131407411962059) (lf 131407411962059)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1026932871938015243) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 1053967664244621408) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 7969885240535582031904) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 1116992771199516696) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 105557948629044) (lf 35737953558553) (lf 35737953558553)) (node (lf 103971162662587912732344344) (lf 6789140484234552836104) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277089) (lf 8781532985775163473976) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 819740898920677404) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 1116992771199860790) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7453178237092054122508) (lf 15772442819) (lf 15772442819)) (lf 3539277)) (node (node (lf 8338730055520019054755) (lf 15704342580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128656552321218) (lf 1117004865827602504) (lf 128656552321218) (lf 128656552321218)) (node (lf 15906676941) (lf 6789122477532624715798) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 136347495694347) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959873587) (lf 1026915279751774252) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1103483074916057126) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 7969822192339821985828) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 954875276826345496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 112156629106740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350227) (lf 7674638242969750470664) (lf 122610379350227) (lf 122610379350227)) (node (lf 3506477) (lf 8781623064364780814404) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305586188) (lf 9150449837458353291292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926681079912863791333380) (lf 954868679756546112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 7969759128750899150860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473751)) (node (node (lf 10847144907794593103878) (lf 112162668904506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 128649974775880) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040730801) (lf 7305739397988488773654) (lf 16040730801) (lf 16040730801)) (lf 837755296490422283))) (node (node (node (lf 11610988677) (lf 11543085080) (lf 11610988677) (lf 11610988677)) (node (lf 34638441930775) (lf 864785692898099244) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 7674476113383164837896) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 7453313359374526644262) (lf 3195149) (lf 3195149))) (node (node (lf 12215050386) (lf 1117018059967332376) (lf 12215050386) (lf 12215050386)) (node (lf 11732417495893935570974) (lf 1053968763756265524) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832803997) (lf 7674737322161552801800) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 4228112411) (lf 1035913683048071196) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 8043735284817523802176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 7305604288900155785236) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1117004865827766348) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7305631313796454940698) (lf 2023651) (lf 2023651)) (lf 918828887084204043))))) (node (node (node (node (node (lf 286725) (lf 117653515960331) (lf 286725) (lf 286725)) (node (lf 128654404575394) (lf 14630469704) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750412365) (lf 963886874932985940) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 7453277323980437848090) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 589848) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 918828887084433452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 7010429355525432049672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 7305766428382346068006) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 102265050841116) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575611) (lf 7822284278442500816950) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034719) (lf 8781623031379431981064) (lf 53332690034719) (lf 53332690034719)) (lf 3522875)) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 9150539929242110165056) (lf 127008023044291) (lf 127008023044291)) (node (lf 2040039) (lf 7305631310497920057364) (lf 2040039) (lf 2040039)) (lf 3539301))) (node (node (node (lf 106663500726404) (lf 1035933474257109003) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062946280693907596) (lf 125358553464916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 1035945568885276758) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7969786161343779700768) (lf 2023655) (lf 2023655))) (node (node (lf 1712305) (lf 100059182432280) (lf 1712305) (lf 1712305)) (node (lf 135801968320663) (lf 1116987273641721900) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882073) (lf 6125039683181291503624) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 7305793455477668479024) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 774704904257503260) (lf 48930482233353) (lf 48930482233353)) (node (lf 869299194036617376) (lf 954863183003811894) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (lf 3408201)) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 9150611986836148224064) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690218) (lf 7969822183543728963604) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506547))) (node (node (node (lf 11074183301) (lf 1026937269984591883) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430828) (lf 15704342624) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311307530389) (lf 9150621013826612281444) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577847487) (lf 7231889378995314442276) (lf 16577847487) (lf 16577847487))) (node (node (lf 1220629) (lf 981890277923356696) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 105559559241780) (lf 66524279119897) (lf 66524279119897)) (node (lf 136354006221012) (lf 6789149491433807593480) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227943) (lf 7674755362948341383224) (lf 3227943) (lf 3227943))) (node (node (lf 119859250954395) (lf 837755297430192156) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235375299) (lf 8412580091001303466042) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 6789122472035066576908) (lf 195719848542244) (lf 195719848542244)) (lf 3293521)) (node (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1053958868151468104) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 6789140491931134230550) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 4832034827))) (node (node (node (lf 221195) (lf 1117019159478976523) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 7896026213243641315372) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 1103500669115629636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1035944469373550616) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 1035944469373550644) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7969822176946659196936) (lf 122610245066955) (lf 122610245066955)) (lf 3260721)) (node (node (lf 121506840682637) (lf 9150503880653881835548) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 1035933474257174592) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 7674674273965792755724) (lf 15504007335) (lf 15504007335)) (lf 3440987)) (node (node (lf 15436406946) (lf 126456320278586) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 1117019159478976584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723101360) (lf 7453367393773962166294) (lf 130857723101360) (lf 130857723101360)) (lf 1035913683047514123)))) (node (node (node (node (lf 286731) (lf 100060390408203) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 15704342600) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076940) (lf 9150566961834990714964) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007253) (lf 6789140497428692369440) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 14630469656) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 1053936877918814252) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7969660047360073564168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 7969885243834116915238) (lf 3293455) (lf 3293455))) (node (node (lf 31338296188951) (lf 117658213859356) (lf 31338296188951) (lf 31338296188951)) (node (lf 1581121) (lf 8412580088802280210486) (lf 1581121) (lf 1581121)) (node (lf 12913153249393488019486) (lf 6051198665889813790732) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309887)) (node (node (lf 53328528777241) (lf 100067101294636) (lf 53328528777241) (lf 53328528777241)) (node (lf 15436792007) (lf 9150548936441364922432) (lf 15436792007) (lf 15436792007)) (node (lf 61030076604459) (lf 6493992585651732906004) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 6443040775) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 9150639020528540401750) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7674674284960909033504) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 6442876952) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 100062001020980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 7305631303900850290696) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7969885249331675054128) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252200188107194376) (lf 85766739230748) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5033730115) (lf 8412679167994082541622) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 12013838499) (lf 13690830900) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 954875276826345544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941739) (lf 7674728321559367811092) (lf 1941739) (lf 1941739)) (lf 3408249))) (node (node (node (lf 73735) (lf 981902372551442443) (lf 73735) (lf 73735)) (node (lf 12953460909) (lf 136354877866086) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 1103500665357533196) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510730430) (lf 7231916400593078714404) (lf 16510730430) (lf 16510730430))) (node (node (lf 29138736029701) (lf 1116998268757737496) (lf 29138736029701) (lf 29138736029701)) (node (lf 136352328261814) (lf 1116998268757737524) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905947) (lf 6494019600652427411464) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162411) (lf 7305793463174249873470) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 864776895194464284) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 102261024423994) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789605) (lf 7969714092754625363980) (lf 15369789605) (lf 15369789605)) (lf 3424597)) (node (node (lf 125355399856260) (lf 12214599734) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104516) (lf 1053959967663112264) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 7969741119849947774998) (lf 16040943847) (lf 16040943847)) (lf 6442647559))) (node (node (node (lf 42333143932933) (lf 819740897712504856) (lf 42333143932933) (lf 42333143932933)) (node (lf 1387139475112869924) (lf 7084387488397454164012) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881991) (lf 5682227753418909384712) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 7969903257133114802212) (lf 3178761) (lf 3178761))) (node (node (lf 47832446984211) (lf 1117010363385823256) (lf 47832446984211) (lf 47832446984211)) (node (lf 104466155454618) (lf 119853210615860) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253867162) (lf 7674701293364533772296) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424565)) (node (node (lf 990878240020267148) (lf 8412670146501176623132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 7896125303430559924288) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 5903633724897170210836) (lf 16577781959) (lf 16577781959)) (lf 3162463)) (node (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 9150539935839179931724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059)) (lf 12214255627)))) (node (node (node (node (lf 548899) (lf 100062001020939) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 119860458373196) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1117009263874277460) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453223284083444187168) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319053) (lf 15704342552) (lf 1319053) (lf 1319053)) (node (lf 135802102669479) (lf 954857685445673004) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 7010438362724686807048) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 7969786166841337839658) (lf 3227927) (lf 3227927))) (node (node (lf 48932092846103) (lf 126454307012636) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592289) (lf 918834384642572342) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 6789068428839538032652) (lf 53332690018385) (lf 53332690018385)) (lf 3227973)) (node (node (lf 10625756950164884652056) (lf 112161729380396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 40136939708425) (lf 8634058116775067467840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 6789149498030877360148) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 136347495497739) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 9150612001129799385178) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130745) (lf 7674728328156437577760) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 102259413696564) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 8781370829800298774536) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178785) (lf 7453367412465659838520) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 1053928081825628188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1026920777310273590) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 6789095450437302304780) (lf 15772475619) (lf 15772475619)) (lf 3440973)) (node (node (lf 15235080355) (lf 786484) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 1026932871938015304) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941733) (lf 7674755343157132083220) (lf 1941733) (lf 1941733)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 918828887084269612) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1103483074513403936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991329) (lf 7305739405685070168100) (lf 991329) (lf 991329))) (node (node (lf 117108525670547) (lf 6443040792) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 6443040820) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275482) (lf 6789194527430081380360) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 7969885260326791331908) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 8412580074508629049372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 9150503897146556252218) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 6789149493632830849036) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 56628540137507) (lf 136351656640566) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920055308) (lf 1117012562409111624) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1958125) (lf 7674638250666331865110) (lf 1958125) (lf 1958125)) (lf 10469212171))) (node (node (node (lf 9887797121270128132100) (lf 1026906483658555416) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1387139475112755220) (lf 7822284272944942678060) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804250415255) (lf 6493884492663606050824) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 7010591501604692099110) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 126450683084824) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 136347495694388) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 7674728314962298044424) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 4228128799) (lf 9150548916650155622428) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839556) (lf 8633995066380284166208) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127008828350631) (lf 7969669061156398088212) (lf 127008828350631) (lf 127008828350631)) (lf 3342687)) (node (node (lf 90067113590792198824411146) (lf 12885688384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 6051252716781923729434) (lf 2007267) (lf 2007267)) (lf 14227767307)))) (node (node (node (node (lf 1597573) (lf 981886979388424203) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 9150621005030519259220) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 6789149504627947126816) (lf 2040055) (lf 2040055))) (node (node (lf 1450121) (lf 94562832187416) (lf 1450121) (lf 1450121)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 7969669054559328321544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408153) (lf 7969885246033140170794) (lf 3408153) (lf 3408153))) (node (node (lf 31337759285257) (lf 7084324429206577840156) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288670369) (lf 1116992771199664182) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510288977) (lf 7453151215494289850380) (lf 6510288977) (lf 6510288977)) (lf 3227975)) (node (node (lf 12886220956) (lf 11543511084) (lf 12886220956) (lf 12886220956)) (node (lf 48933703852101) (lf 1053947873035288640) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 7969786154746709934100) (lf 131407411962027) (lf 131407411962027)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1035940071326973963) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 1117018059967332448) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 7969930276531855818784) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 102259413696536) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 918839882200645684) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043093) (lf 7231862342004387381256) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293473) (lf 7453376419664914595896) (lf 3293473) (lf 3293473))) (node (node (lf 120409073885339) (lf 7527091322972686172188) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 9150611981338590085174) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7674539165976971395084) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 1351717) (lf 16643981364) (lf 1351717) (lf 1351717)) (node (lf 128657491853515) (lf 963886874261880904) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906676909) (lf 7231844335302459260950) (lf 15906676909) (lf 15906676909)) (lf 3383707))) (node (node (node (lf 1188989884648439812) (lf 1035953265466703883) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3691405347) (lf 1053936877918650412) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 1103500667370799146) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 8191183121224739258404) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747794) (lf 1117004865827602456) (lf 116558702747794) (lf 116558702747794)) (node (lf 1414164371814629402) (lf 1053954470104891444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350219) (lf 7969786148149640167432) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522861) (lf 7969930297422576746566) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 918820090991411228) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 963875879145504832) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 6789194529629104635916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490135)) (node (node (lf 10847144912193109417990) (lf 116560715481146) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 136347495694408) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941713) (lf 7674674279463350894614) (lf 1941713) (lf 1941713)) (lf 954848888546885643))) (node (node (node (lf 13758472325) (lf 426008) (lf 13758472325) (lf 13758472325)) (node (lf 31339772698647) (lf 8412580083304722071596) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 5534689829625983565832) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 7674674288259443916838) (lf 3244301) (lf 3244301))) (node (node (lf 14362534034) (lf 1117021358502264856) (lf 14362534034) (lf 14362534034)) (node (lf 11732417495893935505438) (lf 1117021358502264884) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 7969885227341442498568) (lf 14832738461) (lf 14832738461)) (lf 3391803)) (node (node (lf 6375596059) (lf 1053928081825988636) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 954868680561950784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 7674539170375017906196) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 129204227498147) (lf 136352327729216) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 8486529206778466173004) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7674566195271317061658) (lf 2023635) (lf 2023635)) (lf 1053936877918584843))))))
set_option maxRecDepth 524288 in
private def p32486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a37ac7130de91b7e38986de8d6b1c4c35a46a38e261a8a3b5c77b0ed51d7e3bd875e8ea71dec3a9473b8ef61cea395c77b0e551ace3bd86b28f1f1e743c747398f3a1ce2394c79d0e511e0e3ce87828ccb1efc332478b8f7e1e2a3c4c7bf0f111c46388879a8eef1c443bb47498e221d2238cc7110e311dd63ba87988ee71e5c3b946bd8f2e1af238ac7bb0e2917ce3d485f28f4b1e9c2f9479f8f4a17ca332c79f0be5006633280188cc7198c00c4fd3809e3f4a814c2db02fa08dc17d50278ba20c1c1064f7980a63de27cdc0b100a23e6a7b5c6231ed53c6e0238f1a88ab183c22a45558c1a155222dc60f08b5115e307845688a7183c22944598c1e116231dc60b0c75409619f8388a047049c0cb4fd39fa6016a801c521074a400a810c53d004d19ce33987ab0dca093280fc6f10db71e7436d501d8b7a190a80dc231062a091280cc55306e1405e39f840ea02b1744329470f8eea1c3a808c27f0d951cce38887328d4b1ee43524f8f80ca085c01a80728d0f01ac80885211f1e1a1a1bac02306e9404e05a80268da306ac805468d8da207ea049c68d012540461f88092a01f199c03b46938f2e1a4a806c39b0819402e2b681e6a0131c6c3374f9581263e5434346c58d8a024a7bcc2351ef11cbe3dd872ea00f013c04986870f7219bc02f800703a53e9e0498fa701e540161d0840aa0070184800cfb503353fee0be80671ff53ffe18a894e9ffb0a0c3654ffb81620a0c7d64ff98ab61a3a7fbc02b00ed1a3e049868f1feb1dd43cc85ca9fe7013c1cd837e8d171a2c0494f7f9efe024a7f8c09b04551a2e3458fb300bd3fbe2b8838e8d231a440494fed809e0434079448f8a3a123a7e3c10d1f8d1ef6343809283a7074c0ee47a18f7a1e842f94feb835a08aa7f4c04f005e016a7f3c25106493f967d986e49fc7043411786ca9fc30c541264f878a3a1042365c04f1f561dd436581db0026001c7c34fab809e19dc34d8faa8d8b1b140ef470d8f2e1c327c4c0931f12066a7c8cfa90d51197e00c80931f22197a36bc7750dad3f5628e8fd49fbf11c407f47178f561c5a7eec1ad044d3f6e0598f7a8e4b1c443924f659eca3ee2333c66701253f66021821f1faf06b40e446898d12024a7c9c2db01263e4c09a4fd587ea123e0498411091e1a1a7e9cfb503293e760d58f9c9fa318cc1694fcf816603f27e6c04f00e601747e5cfb30cfd3f2620d850509ad07de03481f68dff1ef437f4fc7809e05d40ca80f11f521aea7e2c63905ad3f0e3a487110d093f064ad865913151ec63d987b09f7f1a3c049474d8f7a1d327dec25b04e13eee12d82de9f73096c1374fa58266096c7d246d181263e4436846cf8f721b3a7dbc03d00c51b1e3d586c69f6b1aec7d9c7ab0ce53ec601d80629f5f04340ca4fad80a2024c7d380f89f4b09bc7ad82de8dfb1efc37e467d8f7619f27b9cf7304913e062f98f810ef91c7e3dd86d08d8b3e9436346678d0e1ee433d465d8d8a1b2c32e86670cde1c8c38f4fa18d16024a38fcfa100bd1a5e3d5871e8cc3014408980930d0e1a2c32e86610cde1a5c7d5c05b000a03c27d1cfa301253ea63d586969f4f1a5c7d2c7ab0d153e8e3468f0d01e11ba633386e89f4300241bf46958f721a527cfc051005e04347b8c05b01263dc43374f9d85220792355c7970d553e0e7c186c49f3705ec0784f998f721b12353c7bb0d4d3e5e0d6820c9f2b197439f840c8e371ee438d4f938d4e3e463dd86889f1f19747c6c6b7032d3dfe7bf868e9f1706540498f899ee21ada34cc6990f2e1b227c3c0f100b63e1634a8f838f7219ba7c0c7bf0f3d3dfe0ed8f7d8cce1b2a7bdc29301f9074e36580930cce1a3a0e5c1cb003a074a7bcc1a703b53dde05d814a9eeb09147b9c0930dc23dc63dc86869edf06ac0f24f6d803e00940e446fb8ba6193a335c66b0df53d6e7ad86fc9ed7183c25f863a836f06d40db86089ed3020c1f74f678266055a7b2c7af0ddb1ef43764f638c320dec2314f618c4a182c165863a9ebf3c140134f5d8086073237bc7bf0ded3d6e3df86ea9eb3106421e4f5789ee190a7aac0ed050d1e8e3d185f29ea7104c2f34f518d621d3e3d9874e8ecb1d943df86ae9e9f187c32746a181821822334c6690d4119b6336876509a93d3626b82df0ed61dec3824f4b8e963d263df87649e8f17d43214f4589ae3d0e2f987670f661e8a7a0c74b0eaf1efc3ab4f3f85de0bc479ec267040d3cee79786089e7309c479bc6b10ddf1ecc3774f3584aa0c92799c41b09ad3cc62eb86429e5f008401185409e5b06ec1034f2b8c3a128407684649e5317dc77a4f2789f616f41b283e69e4b125c791c41708753c860d682069e3f0c1c1774f1d890211e40624f1b816e036a78cc33f07753c5e19f83c29e2b02cc06d4f1381b600840e74f118462092c17f86e10e131ee43844f078a2a3c1c2464f0f871618b41c44f0d8f2e1a62785c38b1e1315942b786089e0f18a428a4f05835e06c43044f038c5230aa3b7c7b90edd3c0605980dc9dff17043214efd8c16187c31d448f8f721cfa244c48f0bfe122277cc3391df13bee19b838a9df30f641dd4ef78b8217e477ac4ff0c853bce0d982048eff1ef43bf4ef1875a136a777c57d1dd13bb606181449dd7109421380269dd306cc0f64ee78a0a106c26a4ee5893a1024771c37b074d) (ReplayFast.packedGroup 6 0x45461748142a29f08748a6c1ad0409452e214885ea29314ac2a4514787920f1c68d51458e9e1e328a1c2cd0c753abe757837ca283348c08a8d088b5b16b42d983baa27f029404b8d20a27b11bc1a1864d0ae60e2a818c31d206144ee1cd8382a27313441d75137808e038289ac57d03d944ce06082e70a26052a898c0ad0162342a7d3c0511f4d44be0258026a25b14e43178608a257093c894c5c1224f021411341f9845a069410881f8a24b11d4891c0bb02014486237838ea23f0ba4186511d85d2081288dc30504c20bb288cc4ff010e05c288bce8104fa373a88ac5290a8d444e20b8495087944463c4877ca21f10a427740e5816a050a06fc0e50036037a886c42308a5442e25f9100a2130cfc1c551078a8a44163c0878c8e6b16d432143778e6a0f521b6c36d003e0dda881c6f504dd440627a842308a943fe2f785448eff1d343bf85450bda10ea87ec42308b143ee09f816ea1f318c424850f78c620ab287ac42108ad43ce2108454a1e31e2c36c50ef86ca1552875cf5b1f79439e10082f2a1cb14c42d2486789ee0edc276486589f2217a39ac78b0e69217e09f84ee90b7019c03590df08321d9c3a7843c90af1c543a048498a6a14cc013483f884613b2170c2e110b520c6069815a904f08042d3482184020bb22cac2510bcd0b8641890eb00ce01ac03280690cb6209c2ca88650ba21934327850305ea0c1c41082e10e061c14873876b09b2215c27084df04aa34f43f3c09b0bcd165632b88670c1620c42ca86428f27096c171459590be1e443b5806700d6165442490df10ae13e427b87e70f2620fa42fc65710ce43b42c4885e8b2b196c41390eb00ce01ac03484f509f613f442b883f0fce1e4c2ca85970c9a193c2f685ef0a060bd41838f4d10411e4e033806b00ca1e4c3c886b50e76056429183d2906301ac03290e50b721e4441f873b07a6102441850ed80d601a487150eb8c3e195c43350e98c920bba873d0e70c16219c32b885a8b2b01ac03485c30ba21652873c78f0c86439603580690b6e16bc42f886521c714ac2cb50e18b76190a2cac59510c9437e20c84daa1bb014c39186971efa3e8400781dca1b701ac1fe877aa1b313dc27850d7866e0e2286ac2db0605434e02381cea1a319f438e500986fe402402f50cf88f213a428a50cd82aa01ca865c231062a0bea864c5370b49431e11883151f7e1c3c17d50c580620e5c1bf8eafa0120172755ceab1d5e0e8c7534eab872e0e7475550c3817603f2860c42909d942fe05d8142a17b13a477650bb8c52193a839c07320e6065a85cc0b502be050a85bc337216b12041c450b3806e0f3403b4f7f80ce014c11d817d1efd408629f9020a16315cc2bc8608a15f150430450ad89f642ae3078642a15313f432150a78166120407f4299851e0a64852c34306821822851c72506f93e4e03482371f251a36034823705b61a32850c42108a5427e3ca876709a942760d18fe91f073e0c0ed501fa03e086284dc3f50ef5426627f85b90c8618340e550978056016a84ac02101b5424e01583a1079a424602e8fcb00e9423e1d2805d0cf21d24208508d8b120b5a845c3cd081942262d78642a0d716bc8354f8d8d2a3e32843c5af0ba216a22f1c5e30c8542162668138a1070b6c0be8134a10316e477a507f8a42102a83ec32d06f941ee2dc8642a0f302cc08050778aae0e2a83ac0ff00460e22839c67d0d7141c619d8372a0df0a9414e8608a0db12041c7506b8a6216aa834c33708de0e22833c25b05b941961e68074a0c7006c031506189f6115282fc417206541762908196a0b73c140e750598bbe190a82bc1db0c7209e41675055804a0dc2829c77b0d2219bc3929052898f18e4263505380be4146004837ca09f182c321504d88c203e2825c77b1f193e460798f91026d41263ba85c8a08f117428a469388e2040a331c6930cc5411619b8390a08705340cf50418042006c0e4503f8c720b4281ec2d9026940ee27d8642a0733c140e850379f66017a81ac3a51f3d40ce33286eaa06309e416650178ef6405a817c32d06fd40b618e82cca05718a4326500f8e7e102a7cdc27f1ef21a647cd475f8ebe1e92801c45d07113fee05881730cfe19ec3408fa90d4a1af40788135032a09e47fbc2d9061e0c327f9c33706e53fb62da82269e273c4c33b433b867a0cec3044fe382fe1dea7e6c05b1f0a3e6a1f2c3e50c853e7e1fb840c9f0f1bdc3754f138dd20922158c10d1f350aa6154860105611efe02790028f7b019480741d380a6074a362c0530d89197602a865c8f7705d47cf47b987ea3e1a3d9c2311fc11eae11d8ffa8f5301947e647a7808e3c4a3d1c1751fd91e760ba8fe28f370fcc7f9479980ca3fda3cbc0470391017e027805e80b7013c02d405d809e0172030c04f00c104d6033813483b7014c0ed407780ca01da0fcc06903f104de03381368273019c09c438180aa0e021bfc05506fd01ce0328072876301ac1d8437d80aa0df21c2c05507090e0e02a838283c3014c0f041dd80a607720efc05303bd03e602880f881e7014407940f580a203d207bc05101ed03c602880f0875f01ac1d7407580ca01d203cc06500f107ee03481fa876701ac1d947958f661e8a3adc7b30eb51e063d987808ec71eac3b146c38f561b0a3bdc7b90f791cb63dc87948e271ee439647078e26)) (q (ReplayFast.packedGroup 6 0x1ff42dc883c8ffb16e42dd806500d21ff42d781c1108243c610d90f121d94b6e13082aaa31f03448c752d98f02151a96bc5c325ab0c248fa52d38042006c0e752d1851a07a2967c77b00220df22d6c5ad0b4d4026108901a8cbb402432e52cd8c5210a42898486a597144c8874e01808e038a6a7c357229135066a08d4f1c01048e0918c7ea5930d5c1a98a00a3e3030c8f852c7874a148420852c5834608ec0ed4f0180763c02961c21d2583154c95fc1ad03994af621184eea57714ec01352b9865e0f1c1d752b78ad60e2a95ac5a122ad4ace0d98206a56302ec7bd52af920224540e08902a55b02cc14780fca5574aac5bf849917414aae24a849f170d4aa61008224a54f17f42fb8603254b06dc0f34857991e044c6bb4715873e0f3401b83f3065a215c904871d0d2e1c543a1835b095a102a42bc39f079a00dc24d84a106b6215c20552a3893612842538c16a5430cb41f983cd006e42cc3de867f01d61a5c1be529f80c6007c1c4529d89fe05c293ec15524f94a6e30792998c16132a94bc4fb08b14a5620c843aa527068c9085291899a1452947c4eb02894a360ba8fa6a51707242aa515f83ee1b5c8af528984f2447a6a0c155029e3502943c5ff0c0e0aca942c3dd0c854a0e0c1846101e54a062c484c0a4ff154c0e7527d842e01ca93dc189048949e627b83eca4ef055403a527581f21a6c3878300a4e7180c22c4cad995a32cc1c98caea4e30e4c64e526f85061e72936c21700ed0f961f183e4a4d71d5437a8276a4d332146d1839b1b493ad69348ce307463ad2934c39d072a3382933c22f0ef63e9c337800500b549961cd8db8a4c70e6c7645261874a3b0292fc1a703a549760e0827724b746642a55259872a336a681c6c703b931f668183cb18f9495e717839b1c5538d671a839b1c6d495630685bd1de9494e31a86650f59494639086971e1a3e8400680f2a49f180c2fe848ca49b08ec7fe524b8dda09da924c4fb21e537f61ed90589bb7376c0868e289a970e5c75c4d3b9a7637f40a98d4a9a7705540a78d3a8bd717c42f58462a48f1a5407852458c1a467a921c3b70b49456619983ae990305ec8ac4c7189ea190a637cc6f190631b40a88c8098df31bc6388153194131be0aa814f18dd49060e0854aa47f16e42d783bca47b36ac6715009802e001c804523b806201741ae87150ce148e62948544a46f09441944dab87360e8475a4c8b87360e846d54c8999160e4c64452358cde1c6c1be52338b7e190a918c0d1088148be7f4866f03b21dea862c32d218948b6819826ea457440c88a52299b9633140868e18a44f324408b8ca8a44b043c63f5223820a3252910d221024a043408c8d70a44348846c181131add4886083811f1b791a660f0869901f1487e1838324a43b13e4321521b81a23ef43798753231d48668c18fbc8ebb1ca43ae52178c321d7c7b152158b12073a7a0c417242a3d04795521581a2444a909c6750e420e6c1be800900b9432e0bb90caa42308bc0e950118226404232ec65d03b9483e301860703794836106826105dd482e23a80fea4130cb41ca837ca40f068c11e81dca40b038406d920389fa114a900c40b206f40dc3a151ff807e018a8fec01f004a47ee7758456a3f315c48ae51f786720eea7c5c17706263e2a8fac62b0c9d47ce1198fa0a3e313a40a551ef836e07928f6c4d1027147ae02881831f7d47a621591e7868e18228f2c4eb1e31478e0c080f89f2305ec058814f020a3e428f0c2c3137d477e1b580470aa9477630491db8b3a0d1c1de4f458f1e1642572c78f0ed125be3c586ea926703fc15947b78dea1edc31a48e59266239443b80d112dd239606580d311c924ce4588933019a2b923b2c25d02663d120acc4d70eca05628ecc5d71e9d475e2e991d58c4e19328e9c42123a318c4304427386a611043a887550f061bd42a485ef04e5473e1a991cd8a5615128e5c5e90bd6461a8e4c62b061219428e3c42909da442424851c586a215128e1c5290a8a0f3c8e0c73b0f0946fe3188486a37b1bbc3c090ff04e1441e29591070b2146ee29591b98efa1e2c2c851b78b82021c113437580360dd28dac04501113b1675e8ce9072e3b128d9ccc71cf20e5c73d51b1837e151a8d7c52b235b151c881d1030f0d46ae27d860f20f51bee31386fa9c870bd43274dc99caa372413f8e429a6713e40b64d2fa35634cc1e38d2ea3570f241e58de8a3530d5c8d3c7a5234b1d4c21d51a381c205ba8d0c7530f49467e2db8642a33b13fc1f64d799b0635e40a88d16a337151c8ccc7830de1465e12c80cb04e1465612c82708f6b1d4c3da8634a32714ac0f88592a32312b47ac518189ea46026ccd191022a0a0c6cc5191990e04546d44f558c3a3d528c7c417093610f28c6c52b03e2462e1d68596a313106425680d1230f10f48c2c27123071bd43aa5181884613c28bfc64102d945f628186508ac7158c304517b8b76089a8bcc78f0e0545de3c18544a2eb14ac2a351738852144c2795171805601748b7cfcb0f313e1e7c382869a7f05540a78d3ea2db17442f34d4f82a6353a8b5c1b303cd45a67c280f0a2cf289c50983511405459637e82dca2c706e40dd8608a2c318240dd82f2a2bf01a41168fbea2bb06ac0f3515b8ab60e0a8acc0b11f4d455e1de83c309ee443a8aac06b07f61dea8a9c11501ed) (ReplayFast.packedGroup 6 0x4b9456f936923ae4e145d38ba30c3e14b432685c30b221e343c886ef0e7629aa9c2c65b14852c8e9c886f094d7034c5918a6b00e20f541a78b65262a2c72535ca6b262a29fa591cb23262a2dd29b4d1d726f52bf68cc91cc95f32c1453a93130382466a579c0d3161e29fc5ba8ba304b2185c98980710a5a1bac37986650d664e1256fd2e523ae0eac5798a5f95be297c57c8afd06ae01c4294936895e70eac579939306ae4e540389388a72b294c32d8a5aa7272afc32d8adc95e72b2432d8af2a7231e3c9c7c64d0b8616429c6c659157e2b24529938b80e20d5c9c4c3d5238247329c3c1c104b20aec8818d4e8fff13e43ff51e7868a479a39ec0d307aa1cdc39e874f0d6a10fc9c2c831082a04c427753838f06151a9c0c58717c14df659f82b7174d4dd624c84ab18494a2e012801f25154da61ea93690e6d4dbe0e0825904e94ba6130830505dd4a2e1a38339251548561b7855489c7449c27192e9209e13941798267077a007c129921504494ba69ba936f25d20eac9b192e526aa4df49bfd37112ab195c32c8954a6fb475c9bd89ff1e07034c32d8c43167a14b430d8259056e465437886eb0f1e19942c884170b863c0c326537b81a6195c32c8b0d173a096430b93130a5a1bc4375878f0cca164420b85c320562e229bcc7850f0e1bd43a9827526ef17c421f51bd8ea61102271d127237a138c9bad2e526b54dce574865715c546f689384e3237a4dbe9729358a37b46f42c192e907564b940f7935526c64dcc9b880d313fe196c6218b3d0a5a096415b936f0b2d4dce32b8659173a2554586852d01a64c4c4b78596a37b07bc89392e907564d8c97291bd26b34d64983c657260d46f69aa91bd26d64db406993719302196c4ae536da6da2e8459e8c3f04b20adc871936f92de09c29b6c65b174e438c1ab878d0f221d3c39d84410a3e0f3a9b5cb790cb62ff28dec6590cae4d545cd8955161a2dcc871835701a60aec8de878ca6d31e042a253678862050427751c38812470a972c30725ca194427293658c023c7a988c0d32621138e305861f25e2413c32682e509c647729b1c30b26c318ac328535f86ae3c8a896c26122594d5e19f83bca5d313e42fcc13f0bf1449e9749126a5bb4b74328512784a6449a9a9c5d90c994d467a89112a65b18a430448f58322063447a5303a606255a994c4b509722362809c45308aa0ce48095323828a008c1e152e9a5d24ca427f808726464d440a5935302dd4c8e27f86430bea4c8a994d34326ae4ca4996935ba5fa4c2a9abd32926b64d5a7a5c0d31e954d6e0f783ab265a475c99186110c5218ac9ad86570cb22c345c48b9f173a096420b935d8a5a4c7a9add359267a196c61a8c43167a10642968259263d4cf65cc8bab17422e3c58a841926794c8e32883c305ca0d141a383390c1218fc0429322a6b32eb432d8c44a6af4cb49aad3550cae1964563535595ee196c567535381c200741065351804208329a7c023269b007c070534b803e073a32ac30b0ca94d26052816c8cab18ac32a53478ea61e129a2c6270b014d0e106802507854d0630185fd090d4cfe05d8144a67b3b9c12c852d1e854cee3d786ed0e9a09c42f8843c9e973b9c7a59112a28b451421e5339a3d20f0a99bc13105dd4bae25692eaa66b0d14011860b0c4612448f4826101f94cb630583c3068a0d1c996524ba4961eba999c02704d24cc62168608a65f106486f8f4b08754cb630f860905ca1942995c52918814ca60fe82510786008c19c8145010a4c8c1ed85e7204e0bbc3008650a647104c1f752e9a6464ba2993c24f04554c8e0439323041a06b4992c25304554c8e27b813f1dee13ba990c65b18254c7e3ca878d0b2d4c760d68554a62f0d4c7924ac395d6196c56152e9a5d24c5a98dc37b1b694c66566865b15e94c5e27b85f989de17e43215315856e4652989c2bb23294c4637a9194a61f071c2aa530d8f2a1e32985cc170cb22dfa984cbdf0cb22d8a983c659173d21d606880d310e944168828546a60b12a42558be4a607063c465530185764bfe1638880a4d749ac22052fd8cb6195c5c352fb981212745e152e9a5d24bca97cc4a9092a2d7a97bc1b304194bd61698322a5e708340108142a5e3187c32852ef816a038a976c4a9095612545e852eb8952125446a52e989ee0ba4972d2e50c854b9e3068642a5cb17d432852e38956125457652e1895612b445a513d88e644f280cc04b20313e4e0be8f928d1b05f434652d180ca47ca8e1c3512385435611b90d4a01b0fdc80652a98c0a0bba936c5b5255147b601a926ca3c305fc8f642c9859247828e9c60f23a5456e200915aa19b00cc86647a980561ea241ec4f5107906d60da92d0a587012c96152b987e24ae293bc03324ed4b7e05d920aa29713e48a550e58b624392953c567254d3cb62cf8f2ca1e316ec2d785b90fd60efc1de8833003e022236ec5af0db921861df83bd08460ce422c485f877e0ef4012834510be082a32ec55b0cb920ce32087ff827e13bc30382f28ff71fec044883d077d1ff603380690f251fee00f804121fa0f023f5c207004a0ef236ec7ed0ffa01ac03280690fd61ffc2db88610382086c36e873b07aa0d4441947eb8fda16ec2db806500d21fec3f590f10ff607043f547ff8b761ffa96ec60105d921060e0821a907b04fc95e47fd8b6e))) (q (q (ReplayFast.packedGroup 6 0x4c645d58b9f172e2e347a5895a9757196c5234ba784b248b24c4c97926b22596271898912c92b0e1a991cf234a1e124bcc4e312f22ab64a28989a24e0efa4a2c5b7128925e69b191d709c63c5c1d590f10b72449c4b289790c16187c77a864d0786170c1a283470c12095c99a8989155a14ac2c8878d0dde1e045618547167f07044c94ac38cb62b0c957895112812b0e0699315139d2ab6556865b13f12ab659b8c3b1862309430e852d08324c324c4d1d7075644145618ac715922b2c5568ac5082e3b9c295861b1e8525e627193631e2e25e431483c300460d148814985987e196c5d34979a28a138c878912712ca4d8c8eb83ab0786461419c85c323722cfc29585910f221dac623898512ee26047738978930b034c781898513122eaa623d37b12a92cfe60f8fc1188e186c59f51b98b72104c7b45185878600942dc864d0c0217d41038ef526460bca8a2d0f109c6449c9aa8965860e4b744b283c29ed313fc7b451278b72449a878c4e3077d3f0660f8c3f0cb64cf260fc6570cb22e6a583c1e50b012bf67c0914895f3034421e4af38a6a4c72560c4a906a610ea53bc0c704e9297e02583728eff0d5c3bf4a5786ae261e9c88751087525960128206928b4a2c1e1473d8042081a271c4e30c7a19042dd85b70b721cf49b18a5d21c60c1c8eb885f1286307c5958a9b183625945c349438cb229dc5c08b83160e24de0e08259057648aa42fcae90cb22b02419c96f04dd1cf627185b90b6e16ec320863d0756475c52e90e3060e20cc42f89371f824c1c6028c490e7a2aaa49bca5f126d217e27185bb0b7220cc32090e3060e18f452e93630b6e250c52b8af310be261c4b3894512ba07046a78a6ba332254242fc65914d6255a419c64110be20ca579d3630b7216dc87885bb0c820eac5798a95125620cc09f816f03de031c9b64af38b762aa632c865714f9295e32090e3060e18f42dc8a5d26a9250e271864121c60c1c31e85b914ba4d8c8eb935726ce16dc2dd83ab14ae250c5548af30e7a4daa579cf03174d2aa6069865915e614ac39e8af89287034c4a18aa9152a29b4542835715fa4c524a1c659128610a4314910381fa124252bc5b90b6e16ec52b938d15c24e2c57d50e38b7216ec3f592dc94af295c5304a5d8c3e4bc432683bd23b60d1427782e70c11295e52e8a5706ae4e348e683070efa4b743c5905f83de438a139c4b104e53d168c2844096234a4c6884b0981a64de48a44a8181a229e68de878494c7189416582aa8e6f0d5c2a244e38e6e13dc97384e28bf3196c60a44e38e6e13dc53192e50bf2468c2e184e3075629e45c08b8514ce29da53cc73714c617e42718a2b09ee468c2e1904f075629e453386591835299e29581c114cd29e632c8a9a94c726c42fcc73709ee4b9c2fc498984b2034c296861b0b221e3437787952626105c5c74985962a2c44584852d082e12648a2494381a62a145408a6314f24c4c30b852d04b2417a494c52d237117e639b84f70bf24b949b191d709c63d148818937125226144ad898912ca250a881c4f72346170c2fc92e50756240c881852b0b221e343c0937d239e2482881c5f912ae196482789869e8b1cdc97284e30756440c7a29386a7131bc43c19114a70f13dc82793589e8b13dc8d185c326c6413c7a2530da61a16428a2d1450b214dbe12c91b98c3619927a2c0d323ae46e47a2852b0b221e343778781270e2a149b78b14a70f034c989937d14c53d165d38ba3161e14b47a29312a373034c8eb8659237214ac2c8878d0dde1e0498a938394da4df60e09174a373311c9be8b3f0a5a3d148ca51a39e8e1932881c4f7209e440a882c65b136d440e9729354983b0b044544ba984b209ba5bbc4af09562582594cb3d125a2a9a591c0d110e52b7e04191a2953346148c74a67a20a1642491c7550d4604ba3ffc61f0c991cde27192e50f3e1cdc9b191d70ffe248c54c8c1d165230645c28965838214a449fd19b12a1248e97289f126c6248c32d8a97038224fc3788b2712a3096415b826e927f14ac9c1492d84b20adc0e0826e9247196c60847ff89c64b943cf87371582196c571479fa5160ef239bc4e30ffe4b949b191d70e6e24b43cf8965125226244a1898512b60d5c0e0852904b20adc88185488f3f1ffc972936307562b7c3cf895712ba247c4a8852b0c3e07043268d4f0b8646e23cfc3ab26c64b943ff8adf0cb624fc295892314ce0d5c068939110da07046a7877d0f1616442e1864d0c22187c314894512ee096420b879e927f1ffc4bd49238a56248c49f89670382096415b861f164609ba56fc65912ae247c535c951270e24ea496c7ff25ca24b432d89308fff13e442f87fe8e6f4b948eb84e307562b7c535873716ee2a0c5d28ba906ae0704038852926d30f548e085488e6f0eac9b180d30cb630f45fd8357154a01c41ea873716761bbc98a473d86ae01c439e4a6b89c62b7c06992e526c64d5c1d5936914d6299c9c4835727221bc43a88441087e124c2f88417259a09d40e08a78a71314ac5bc8b0514ea187c12c81c10c9a09d42e18f459e8a1bc2533d36326ae4e241ab93910de21d44220843f092617c420b92cd04e209d415b81c114cd4e463c191cca713196c29592e507562a4c0e0936b0c16187c1de864d068a0d1c2e186090b22095c3c686ef04e929ae1d584e326c6) (ReplayFast.packedGroup 6 0x13e4796939d09e2350c13483bd269a05aa52ec41b0a0a29747e453c1a14a0e42990cf490f164c829cec01d00424e723dac5890f694efe9b593bd8cb22dca5dfc2590832461a470c8e1177e1284469534981364d22475c8eb1796126c46b53bb896e2f229dcc4b115ad4ede2e185030ffd4ece05f8100a76310ac99653a98ff63b9a9c7c42b0c114dce7a484d691d7125c25888ea91c3127425b88e0a6e31d9c3a792949e5b04fc27c8f2c9e57106c2828f2aa6430eb477884d90bda464628185910b861ffa893d2b31e6b0a441764a9981a22a62796c6070862350c00e939c98870984185930d17564d8c7a791271e5a11ec99647b58f6a307627c92448cc7140c9c7425f8b86193206ac25f0cc60352602c0d123211ed692a928b0f6a4b849b99355183a195c5708c0515b5307656e8ad715de2bd41a78419075a4c82602caf115fe10649d94c038a0624a631492e68f6b4ea492a93b70f6a195c4948f4b060e3cd492249298cae4a2c20c892918064e8412c84190cb6195c52883ad27622dac18386fb17ce186c2969370980710645a08b1f273e4eca494c65726d630145de8b25060e12a412c86fb1806186c29686650e9610f406888de8f6b4edc92a93a925161ed459e8bfd17be4e6c61a8c4504b20d3c49493a125290f561ea82150b2d24a65fe83ad0e963d2426a850323ae24a462147b594761964945841927724eec12c86170576307420c8659277a1ed41a78b6326e2160c2968bdaa77b2f741a787b58f6a4a529ddc41927322cec58d8b0d075a0d3c990c43b265e1d2c0988f492642140c26a53b997f62ed45b98b21095e0c1c12c861705761bec5fc852d24a54ede9459245276e4bf41838f35a62a058479a5371875a1e543b39370a76f4a2c51253b588320eb425493b1869e10249d85371a6e23bc29d9c34f08120eb49d8c43b079e4ebe39c8750a75b106426b53ab803a00941b753a98c1a4e9e9868bab274b18ac185826126c647d4796851508f618228a5c51322954e869d088a8a74712ac60ec4af0966235a15fc9a9057e30729d0c4ad09622f7a9cfcb3d09522c7a9cec0e102d54e6e61a8419182d4b869708adb15ee12a457452e1a7364b8425a8ad2a7372b5c2578ae2a7332c9c2578b1aa72f0b1444248a991f2236c25488e8914f4e4c45388a9057e22d29c8c2c5149146168c2931ca5db4cd417644a389464bb446a88e92546302a251c4a3272e4e42251cc07182e128c5e05397893212bc5e5539588260fb29c9c8b7117b22f44ff539197be125c615538d9bc23a046738ea51c6249bc759538b81fe0aa29c3c37b1bd94df628a92e6a6e313540989370a6f7132422953718a064c8246ac4b9093e12d446a536d88424cb29b3d335004e04ee09d8d42a6cb440c09d9364894f4d9c25384bb17954d9e46b84a311d54d9607f930ca67b2a8c7e48a9ea66b099c13480269387221415c89c2a6472c4c15c88cca6434d9497348bd858a22f298cc307064522f615b82c3117905ae0b5809702dd22de15d82c7058a22da45dd31911760b0c586531d967a0adc5d05319856e27da98ac3071e7d4c4e30a861716594c36130830b0c563c0c159465584c21954185862b260f0bb47968608a5cf0c1c32852e586720ef2949c60d04ce14d4304528b89fa49128dec19d064946e618282611265469620a8452a347108425f8452a30b0aec1628b0ca28b3c140e451278c4a098417682ef256604ec499510384c20c2c17750f183de2eae130830b05d91d66376875894bb1d9c3ad8f2a88c7118c3fdc75b0ecd138e5d584e309ea183c52e87faa1c7063c0ab49378b72413a3fdc4e309ea183c49b935909c61fec8d583be8ff71fec271860f09ea297683d8a5ca15707044cf47fb8ff62eae5d583be96532ca45d0503b93fe196c5244fc186a237227a5cc350cb62e6279cc023003e036a29dc62f0a761822781d2b305d9350e10382f2988f0aec4e84c3b83822672612c6590cae27da5d5d1ab09c52e762dc903a970f128c61247fb89c6183c27a87fb126f24dc3214b8584b20ae41374af38dde1e0413a8af30a912e0e12c80cb05723ce40ad4aad89ea108c22991010672299e0248370926f0c1c871479f8b6e1e7a3fdc4e30ff616dc4b247fb89c62ab449b935517061fec27a8b8514ce2a125c2c4f50cb62a9c533c5b90756468c2e18a668ff7138c41e893726e2138c21184f5107a4d9c5c1852b155a24dc9aa83ab170e2de45d08a8500e207049b4834b0ff611640cf88cf01b6063c5c24b8789c6108c27a883d26ce2e0c2958aad126e4d541d5865b154e2ff40e0807126d20d2c3fd8459033e23e406d818d170b256c6a14b83926e26125bdc62d0c1124de55693550cb2307c32b91d726c629f45ce893716192bce1a580c708b12ab62dd84e312cb13d4855495b89ea108c42fc04b0bf3011c22c44e392b6138c4b285f917091e462db928a89c7259455690f110be256c27191d707863c5c1d591850b864cd43c8932117051e4629685910f221dac512865b16fa3b9c5bd4aada24e43c24bcc60b04c21894304485f92ca217a4a1caf3040d16562dd859490bf256c271885f12f22e1c556895b26c6475c27183bf224e250a4bcc95b12f129ae0e0898994d645d24bcc6590cb6305a42fc85f12b725e44b284e31e2e0eac4c4860b07860efc99a85b91dea)) (q (ReplayFast.packedGroup 6 0x4e6c59e852b0c3a2bdc12c87a50ea6463c47c40ef8be64c5409f80d526ca05bc60a8c17152e301c6068b270a564c4c20d8ae30382096415d922c81ab17cc9b29315027e04c40b7814d0cae03bc06a834d18462cc49e388ee869b4c5409f8131069a30e45a093c711fd0d3620b852b14823f243b3878127da4e0a077c65714ea2caa06acaed15e220344058aff15664b8c20b85051f9214ac30e8a7b26e21fec3b3834d06b203bc3a7879501aa444a550d3ed0ecd17ce0b785f326b24c2c9aa852b154246145638659262629f45c48b0d0382105c5d34ac79856105c5414aa1a20604fc5494a83967a4fd459445f382de2a849ac86570cb64d542958b8f150a4aac20b81c115062a4c58a82590c3a17cc45ec6f5117a09ba541c417027e2a0c8818b79162a0d5c12c861d234d2a860b792fc952714549b14a83a10217ec09f84f90276350c00e8ade94f7187407693ce925b18744964a759816303c47492a327a129a68c1843e92a34dcc375492d81da1fea0b7c16f11970c1c462c255237922ee1d68b0a87ab096415c8a9882df05bc1ea87b51485101e06884b1230d0f5630587b502de310c32d93db080e452c9f583d4880f1ed40b7860b1886196c5878ac904b24f6c5ba8ba51716101c5c983ad161614b42c38ba2880f196c0b787b51716101c5b293db273a13f43058c43161e04fc21184f126ae232c9f2858701da2e8c9a49386880f1ed432d816f1592182c6218b0f17023cb45c993c711950f565c993c3170105be0b7914b27b6101c30587b518860efc9f58a7b133e4fac45d83d5125a07041b6895114d21e1c37a88c527e529a66a793fe92a32544599492da7d622ec5778ae306da2c14462c357075a072c73248bb952624b45f58add03821bc4466878322910f562958a7d16e62b1c5bf8b0d172207041ab82591a9e1d643c284930ea64a520b7d3db0c16101c621816f154a2e7c5fd8af516762f7415bc1c106a229d20b7d3db0c16310c203852b11762a0c0b78a5b15422a745348a8d04b2187420d83510cca1df48e6416f880e4f6c3058c430a5622ec54183d509fa0adc5998aaf16360eb40e0835122924da43be878700da1e2c99086f50b2e04c40f7816e856f101c9ed860b188614ac45d8a830f6a23141df82b692a32bbc9fe81c112a226268cc9148856f072c5828989075a26dc15b82cd1cb126264c48aee95072a4c4968bf116422fd49fb8adc918b14ac53e8b73158e2e245868b63118a070430e841b04b20d4457e48bb87aa4f6c3da860b09fa187c6218407027e108c2789161077a2ab443093e504ce161c00f8339018e07b40e886391506286445d8b05133d22ee8ba8acd0f0e2abc37a88bb04ed2c160e089b6959b37244c4835115ad2a0e5b98ac7161a2cfc7e08b6287ab4f6c203860b18860f5453dcaa5173e30545fd8af516760d5c0e08a7592a21bc43c1924087ab3cb43da840727b6182c62183bf0a564fe40e5836d1432267c466852b14ea47343be87850f161cec53d83ad07aa399253dcc21092e2f4a53ac8cd0a5628ec82f83ad04ae39940e093f0919b0d5c46647fb8ff6135a466c35317691d6630f863b056a46b2203c65b0eb24f5c3058c430f6a4fac20388c5077e4fec17a8a7515062c4c4668acd171a4c8c0e0825901da18747c3826e94eb196c2958a75075a2c1453d4b0b8c3a106c9f14b0583960b344e18b3f1cb129eea00851523ad29d65828b6f157e187420d8259206629d2462cb71161629ec5cb8ac516c20704295825906a215243c386f504de0ae446344078f6a1d649eb860b18864fac27e86430dba187c32d84cd027e108c41e84f122c20eac79f9357077a2ab40b593e50c0a099c79e864b003e2c1c9a481d103da18e47d888c52802270c59f8e5b1c0639846e38cbd1c8a395c7208407081208e40bd855b200d500655e91c3159523169eb865b118a2afa9ebc75909fa24da336c66d0ef91d66796875927b6196c4fe865b27ae27d420c94009e5b4f6c79654018cb62b0c52b8b5a8eb3196c4f8446584e21d6423253cd875a4f329ffd14906a22f02496cadd16e624b459053f3a7e62b8a96dc0930ee61422139c0d104e53c0e1308f0325b504ee010813aa7fb2fd41a88bd2a7f7145497853f9981a2b8c6038b2727e64fde20d93f58c3a096481953f3952e2dfc4968b26a7e32bbc5578aeb15c62b5c20d861d092e0d4c8d353ef84b20ae4068827095e7105457953ed84b218743ca53eb8c4613f421084bf23461154024837101ae0cdc9f4c0fd09191cae3958784a7cf12fc87953e5a246040401082691a854f8e7a18ee694ef13f48d1416f85e605bc12b8a76a7c30d2c2a449c393860b0c15b8880a7bf14ac2c953dd8382086c9ee9174a2c345846a153dd8dbe1e1a9edc60b21014f660e091aea7af12a425688c2a7ab02740b853d38b2614ac2968ba28d3f1bb434f53d181da187420d93cf8a0a3f243fdc7fb08c94f3686f8ae595ca16429e5c02508654f2621f934723994f1e12c82b923114dc69b893ac918b182c6218b71160a04fc8a5825916de187453a8f3f118a1bac17a80ed05721bdc14343cf875a0f3a53ac8c514ea2c1415c93c583822ea29e1cb7516ca4ed45d2539d96ea10245b243a98f0a1cac1d4505f875a0d5c94a932f0ea204c43c7905f05e52b0e2548ac2a69b187c8a14f2d827e) (q (ReplayFast.packedGroup 6 0x48525c7cb8f1b16323c0868d76973f03cc006877a972f02b40794b8f971a327c08c8dc0971b04140838cb497170944106822497130d141dd4b1981fe0aba37fd399096a2c62267c6ff0f42133c16f4b81959a26aa5bfc46119012de629885b70b5606b45954b75876a0f9a5b9ccdd1d520e5c7564b71a4ae32a25b7c3bd09e12c6658c8b1b09562c7a5a0ca111492102450f4af795ee36a259ec62f11ab2c9430444a791aa129a162c2c513e52cd61578b33817e1822598cea51cba084474c4b2d8c624cc2595c2050b552c961318b24965311b43044adf88522b7a592c265004d2c4e58988d309722f02589c4b30956235a587c05324cd0b1616289b2961b4e8445493bb182d2ace55989b6960b1ebc3a6843b252a105c6104b018c6210b4132860895ff13f4775802701ae115257ec60705552bee9cf8b2a95ef378c0838cf091c34bac47042c993fe0b2444c4af5859221fa15ec9c3135226ac15e887e95db02dc05c860895d709941554adf89f213b2567c25b04b22c02566c2c7272d2b1e05e848c95674e444fb4ab18c723ae2346c1a70d192aae2048aaa914f10c427742bf857e229a555c34f09523b6a550c081044d22de2e885a6857f22dc15f4a9f8c1a487254ec081049e089a549d25b04dd2a166f48c9907363792541c2b9113129ee09f84f094db07044d349899c8a39842c78e58930b00941c6492d8a56164245ec30705d922c63d7863484cf0d5c133440f9f86103a3dac78122e917e620d892c8be7105c52b426786a62ef20b7c4fd08a9035606a87b504ce05bc61f88cb183d17be6238ab1058222c224fc1ad1eb9099e32b826685a3127c604426781aa05bc3da88cb130903560b788bd1196035209dc98904dd035606a865904ce14ac2f9813b04c217ec12b816f230a29f484081c1277e09bc3788783238a4c22133c16f11964d5206ac13b02de098406a8307033a4bd206ac5f302de17bc61a813b15ee2a9c0e080d509fa098413385fb0c0e1ed498e8b290de242043c18bfd077e0b448a483ad1cb20d2c2fc81d08bdf05bc2f98af7154e04fc98a85ee8be717cc0b788bd91964d6241ec255065117ce32b88cb0be5198e300937c8be705bc41e865b150a17be09d8257038209840b79393235d04ee465813a86470b4c190413b82de4d6406a85f30cc604ec27e860f02de14ac45e865914fa2e4484081c1277e0eb453684210c520c8c8b091850bdd29b632c8b9115262e2420d8a9c917b14ac06a85f30cc604ec27e860f02de2a9c0e08c3521022ff41d688bd084218a41919161263a17be09885ee917b30d42958c2b1526106c54148bb8c5a182429cc539257520ce1a591a48cc704ec4db465586be116209dc6570275135e2f884d68647474c21084fd0c1e18c45d5930d064619540dd847101b2114c19d9366827703543078833084222f406a813b099a183c9d380d51066108409d84fd0c1e05bc9aa939326b2196c295862921022a148b0936b038204c41d685ef8bde1d9c3c6866309b1097e281825e8bdf1e04377827704de031c2f793e108b120ce9b288bb0276133406a816f1e3e04c453d8833155629b454f933d0a56106c5504833826207045598c2f166214ac183825923560bb45f981ef075a23bc2cb82b910652ace7e487670ed21e3c5598b4114ba23fa559c41b0a564fb418391ab05da2c940f7918a94f72acc5768a5d116922ee09d84cd152605bc09d9359107a0354307816f0a56196c8408b8f162a4dac12c88ba907b05bc9aa413b81aa183c41e813b084222f61838629260e42ea09dc83d02de03542f98aa3117a070478f830726ca0bb459a8259033a04ea47ec30b0c563c0a45ec0d502de17cc57848a7a726229c1648ace907b03540b78f4b0be704fc177860f084620f43249160864713f49869365084243cc2388654827707bc1748323064a0ad4120901f04dd03be2dc83ee81ab232c06a87b5183e03540b787b5187e306c57d80ef262a04c409f8c3702761d9c3a78c0511f904ee7e493ad180630b2077c7b502de261206ac8cb0be603bc53d80ef117a17cc06a914b02de4d6432c93550a562e440e08419153a09849868bab26c604ec46493a508e203442598c5b226e314a54ecb0d230a185c5d34a7b8cb229f253acfc3081522f646580ef02de4c2a2f9c0d5229603bc314816f186a4e6c2f988cb117929ae15a8986917b05bc622852b15ee193c32885c30a063cfc09884d70ece1da4377878f165243c42c945f381de05bc6228aa7060e0c2c5d08b3d14d62bda077c657117a03540778a750cb617ca53ac8bd1189261e19080a3064517ce4c3841902de452c31487b5175a193c32886fb0b86140c79f813109ae17cc3b485fb0f1e0bb40f793d2930f05bc8a588c51e9522f60b7830706b205bc32d830b060e2b3c5d68b15038209648ba88bd0f0d202e9a392948ff71c4c33d45f38a562e64840864f16f2170c9e643598cb62a121a6c22d22bd03be0b788cb25f903562f99315027e4d9406a80ef069a4c4c1ac8c29153a2bac5968c210a56070412c82bb083248b21acc5f326ca03541a6931301de0c1c24c841706b2202c59d87fb0df64caa405c0d501de0d341ac841709324d94989852b0ff6261c1a98b1a8ff7096415d925286b3105c24c8af5130e0d4c56b434d81de17cc98a813f01aa4d940b78c451856) (ReplayFast.packedGroup 6 0x1042631c60b04a20b5c305860f281612ac2658c62a817182c12882c8a813195c5215407828613baa02c60b05ae0b2462c54038082038aa00c40d0e821cbc1d853ff8092038a928c3c724a14ff643f888b01a621aa9fdcfc308193fce0228ff2a7f33e9c1f58971802a0df243cc87912e2034449a53f589c2051a9f9d3f527e54fde30482e50b554fd69fa8193031e24229fac9f7031a244a9f9c891110a064443552218182050a59fc9ab167e27e208dd221183e046c641810919214fc61ee84df23ed4d262108b7a9b1f105c24c843c9a8335049a44d7d84b64622572c3ad15ca135269dc2150426363a65dc5c11de931de03883d698eb34ec6be4c7398ea32ec639821118ed32ee10982151975333e0a881969973113c1b94c7598ea32e410b8ccea7db10a427953eb804a008c13553e58b76413a987c5bf06d64c3a9f1c20124da4f8604c8228a7af0bac30453d38a2640aa557c657155d4f461848320a79f195c44850ab8096073a454c4eb0a2912ce8558a42895712ac45484b3097612e43078bc09153182c3078b0c895712ac305860f11514f360128372895712ac307865711c512ae25588909f033e042a253c39782034c4b053bf810a08aa5cbc181172d4eee0d692129fe718343078ff29827304c25c88e6962b12ac25988f692e725cc06889388873196c58a4039807210e29d3c38b09214e9612d81f105c533761838cdca6330bac85e930699bb337498c53a1810208aa854c60f21514e7e12c91aea73b16048f7829b0c114e6e2379024a7330d1427383c2a72f0c1c190539385ea0b72721c5c31c854e46661839d1cd5415600e9054a71f010404453878082009c06b8088a70713ec1b28452986f30dc013537388522e229b8c4f709d94da6027805100aa326a0ccc51d03314d9e027822d01253f967f28fe8a6cb19041134f15884243cc22980491e2919b620c852b06ae15141d6866c9bf301242294d498b6a080417882ed0c0a030494785aa982f14dc60b4d379a9234dc0a98df8817302d405c84eea6b313f422c4dfb8b9e43226a4c1551a6d2bf62ff8afc8cbb100432e4d399a72054c0a78d489a7334e40aa8dfa9afb35f468e53499a4636040a88d8a9afb361c0a88d7c9a6f351c0a78d36a67b293453689bea21b00f48a24c9f805e0172087d10d193e04440878ce6993f443464a8129193d44360938125021a3782649cc93024e4432649ccc50222324a998c1eb03ce0a5c0db532b805601ca991c0b101e54c8657680daa63b02c409b530d89d647da985c1b320154c268b182049fcb3f9412252fd8056017297ac07111494af600d92bca44b097416f411b82364892971ca1d00e2268a912c1872442489460f52418096009c1b19240a57b008c1b84eb1804a008c135833a9d0f04140878d1684fb09f473d82831d6109f613f827d1d0d1c6638c868492b325f443c819312b14aee0d981e4a55702ec07f52a380760382950c33f072149f686e837f24e70044933c01703a541fe1cc907ea2c316c48b0525b8b76089286cc3b721b1495e0699194a4a713d49654f139e26017a928c3f10819490602581d0a45f13e4827492392461102916c6290c9a144c1dd52238b66413a90ac42d0919484e0258ba6a413144c56f51d182c60512345c04f0d1546fe2b88efaa35b0fcc22f9208a34b0fe4199837ca30f02bc0b98136a1230e8c1e590908377082410281bb0b49461628c8179204545f605d928ea09b060c8264439865a0e5421c835aa2c314c42d3515f89ea4af2393c74d0e4d44360868dca9d670a0c75950efa1de3ef2878d19521df460c88950e985ea45f286ac537104d431e11d82fa90cb18042ff813f21d22192832c5a10779417e0688d769f6b06547da805ca06718ac169501f8852144c24850078c0a17f41574fc184b619927d1ccc70ab6338a7c3c4611b913d762e890e49ea318141594f4b8b7e49cc2aa48278b6a209a79ec57d03cd3cb6019927c9e070fcc9094eaf84660932756c17d21a939160828e44982f16bc60b4a7b89f229ea754c5a126853a962de90ee827b13e409e4e9989ea443274bc0b301fd3a4602892a09ccb014c9174e5380a23e8a6ccc1071b31392e0bb90c687d7014492843e987d619041f44e4582ea2e5a6f4c3a11bcb00c402e46c98d9219d402d800703b93726086921307363c343d18015000a3aba640c0671901371e01e8f5e9ac30c1c192824f262935760698fbc9ab301241b74d4f9ece3cdc7de4cf18832033421e8f511ecd337605183209933215c6d38ce7020e3782623c88b058e26c2622c081264d310e2d38ef30b0130fe07d838b091930e607d82ae986f2c945964c2f8bfe18040624c2d8d4e19c2614c57b0c112bee20c843e8dff1bfc57d4c2382e205b405a9136984301240704ba38a6a2e8a5c0c42b06912bd6318938e95df2b8c94a8aee959b083411442c985922e045668af4843307c410c4c1fa44232a49118c8492df25bc2c94c178b9e169a607c62d26612e8e2db8ba2981b3a4472282171ab1302e74c8ea5042635a2604cc091d2e358410a8e529813302410882171ab930266aa82131c95229e5928c02827b04f44534c03885247425fec4cb237d2fd60f882dc97e700dc8324bf1835a082a5f5d2e905a5215e42b811f0212327a5d6c5b70a62176c2d34ba78672009a5d1c01d004a))))) (q (q (q (ReplayFast.packedGroup 6 0x8b469392b51a25489e07f8d089fab05e47ea513187ee3f4e0538d2085fb34340ba82791a2a015c08680a905fa345c1488d19289a0c54180870b0ada3ecc8ae948085fb04340ba827906323eac38782fd130a03c478686751fd21b446874985821a05d405580052262515c7e9479b83023ecc02894511a2619bc006877b04764c2c688401583020144086943f1ade19bc7d9871b0d2a503c078845d001a00549cc8d27130a34741f9879b28a2155c9134d6f989a37a468d833b00ba0e6c1d28d1d1a464a9c2b88d6f071950fe0c0805100060024002802f01e2343c34e8fa922ba1c942ab879b1a3a15f4693939987ee08fc7d0512d88ba1334284482980a6027468691ff1a3620a41c98d250fe63f52836c12700b920a6a14809d1a1a50fca5394390482155c04e8d0d091e347c1f98055189a06fc4148d131ee6349c2ad916b1a213dce2eb85a1273219148b1822b040d20a603482111ee50fae1f5837c86835284050809f1a2a50e404e8d0d067e347c03583371a360d040118c4d1a420fa46db83f11622348c290839f081620a43a0873f0e5e1dec95c817502e613346848d0b20da1204080912d02952c4604e8d0d287e2c44a53cfb71a1d52861c594a1294b15c468854a3846650a2a50c3890902342423c845d0716155c62694a10ad63c2c693823d1902078468591331a3152860508d2107ee4adc693549787ee0fc4a4b549f8e921ee2a4ecd152937176c6935499872641f2a4bcd271a3e0cfc95b54958bb2349aa49d1630419421610683c305b24212a12d4251a193bce18882311fca0bec10782111a260b6477954918ae2079aa47d1f91a1d52364f2865b13b1522e0178d0ea913100469354879a3a155c1c754858802100c1fe8d1d1a4a4e6c68f54838022344c1c2855722d552067f48d0ea8ff4aec0348d12a8fb09e40f245ad89ce16b49cc547b88c251e63258d24a8ef08e4693822d1a2a15b4a31544d84625132a3ac22d289951ce1f8832f076151c6852838aa8df0b6c09c41e18302014414186991f423eb4363801303c11a66006800f0d3151b60ba817728d734241508d18966702f45995469814e34841f883f307ea347c68e8d25067e42d2a31c09f18da028c68680a71a42518c688946928ca079aa34c09f18da029c69080a31a1a518c68894691a3a519c0f354698146343404f8c6d021a05d4034804f014e34841cd8dc908c2327c692866f1f661deca28823928be3462a33c0250715519662683f107e60fd468f8d1d1a4a34a4950546380d204340ba82350f7649341fa83f71a325186692945f8c96349a9a1c10d1fef03f468441f7845a08447f28ff703ed47c66268021018247c43048b2d0c5a07b28f8c0210aea079a8a3c695228e09e415082911a12345c08980f6a28f15b477446a19a2e3e74687468785d247c462686871a3e4094275934308fe052c2d186a08d0f517c17491f100a2313403583f10d221ccc3438d2320d211bc68d914707120cbc1d8802525e71634106468780a20fc403580930d7a0ba408885210d0e066c0a6830f22a24bcc88f801b004614dc59e545f80a244241c591211a3e008c691915102220534343545d802607725cfc7430e7e3ea45cf545b8ae20e2a17ec27905b20c2c68c831305f9516616c9457829a050aa2ac17704621deaa29c31302ee01a411b80931f161c340a6902905f6342c16c8142a8a301a411b8fa0a89f08bca26c0a71a29512e89f944987e60fc41fb8d1d1a3e349ca23c56b254144be19d912ea88b31347f4805b1a1e00a40d58031004e0cec68d54438256411aa20c311030250de68b82951a11123ea1b848ea87f05d40b98d091a1650f623892aa891f01541f8806b013e3454a1c848f0e863e840bc817502e634946848d0b0176502c823cfdf1a45123e1f8805500d650e48238d2502f2123a823c697234a1174823817502e634249558d0aa08f50e402a806b07e21a24397877b0e7e1a5c82383f11a4641fca1dd1ff228d411e1f8806b1f6e343c5888d1d23fe346c1c992b9234a13348234b11a242155c2b88b10a87308b411782331a2634449858d26a86f0e4ca1ad1ff1a3550ce18c819aa8630844689542f813a44fc6369427285b00bc02f542b8b1a07e46895429813e3452a13c39b284b0274636542384220922a10cf6f1a1d497e034925ea83f344ca0ed11f1a15506ea0b94199f6e31b2a0bc23d07361972a0ac3f31a87028469041d3845e014c0e98fbf1ee606840d38775041e344c2e3911d040a16341728d42a8271dd43a34ffd9a1245047fe529d830e05d40b98d091a164a748be53a7989a190a9d1d2bb1a25489e8b58d129bb7040c2388d2307320e746908dc5814231b22b4d0eb1f75158e2b4856299f302040b84b13962633e41cd8eda96270e4c1cb8d04961b2c3458993a3097612d44714d7988424e9a1acc359154d34de69b8d789adf11cc23586089a5311e423f81b694b3296465a8e310226370252cd227022a04ac6de4925822a04840938d6e923b247410a82111a59247669482131b89228624286089137226c450892501a22472450c0cb019a296244dc8a110da034c44d4dbf9bb604940898dbea823451c6d74db7a82236dc1e58d20a8230f341e38d1ea06f40dc928540f821a03da845c3f32115503630681ab039d261679e857d1309502e1f985210732) (ReplayFast.packedGroup 6 0x14c062848b228203d4286cf0d0d92529218bc0230712014c684850d1a4a11bc691851b062e31b228dc09d06820444686431780460e242868d2508de348c02980c501ea1a6c78691411efa0e9433a8317050a3442286c0230716155c1c4842d08ba014c68480c5015631340c183f51f5a019c34c8d0b1a2203042bf43179bd246fc68d428580be001c0ed40f580a63424055845d08de450407a42819a1603040618f0a82730084a3e40938506076a029c0bb1a1602fc05e8023189a0a0468e805302fe3494240851a80a7014c686913f050a349c0518d1507ee04e468c85751a2202ec6858067062e074a029c2811a3a0a14693802300a6100c85a8d2480a702ec6858173062e143468f82851a4e15d4688805300ce031405580230042024c7df86ab0eea497c2e68d130b1a421218bc2811a3a008c83b42818a1a347c1428d270aea344402980bb1a16019c05f80c50046156c20085271a1a05cc7df83170eea0a047c3450d850a349c2ba8d1100a602ec6858067018a02ac01083fd0a1a34742ad85271a1a05cc0498fbf062e497c35587751a4a344c8f08b2d0b99149e04e913f284e1974636450d817e02f40118c4d0a1a146e78483908a1b0a1469383fd0aea344402980bb1a16019c05e80c508ba3c74692817f09a24c2c049431780ce1b1493e82791bb50a1601180bb017a02fc62685751a22158c45081391a32014c6858067018a191c304864b1a4a05fc0498773050a347c17fc59d1f0d0a160bf84d10bb2143428d8d20850316342e341398daa02fc05e8c4d0ac61b9c35586d50176342c0be82f50aea344405f80bd0156008c01088a10272347c61485770786344c266946e8273008c36a87330176342c062817d0aea344402980bd017e2284373870d0d560bd40558021189a1a342bb8d130c8a0b6c7c98ead0c1204e417f82850502149c26987950d620c5c0ae468d80a631342c686450c12167c34647338daa02ec6858067018a05f42ba8d1100a6008c05e80bf11421a4439986e70d560bd40558021189a34947f08d1f09a2478416d8d130aee167c2c6860907660ccc68e848507213f866858c291f0f0f0c1de84f709dd30a6029858d0b421a363468d12914331346148d2507fe0fec68e8d1f0722455c4504c29985234741f98d211f0e0fe468f4f87882617441de4c2989020e42373c6d50176342c0be85751a22014c03380bf017a03140118c4d012630a469286e707e60fc468e8d1f090242c495046e7818a1b9c690913f014e34347f08d149adf19143044c29989a0ffc68e90b107151b5669380bb1a1605f42ba8d1100a6019c06286d518523e8434b8d6f08ba3cf468e855b24ce0e1279ec023071535be61480230722347408185751a22156c05d8d0b00ce03140be82790d8930a605e80bb080610041fe8d251a3a347c78e92a08dab1b54316862f02051b5669380bb1a1605f417a85751a22014c03380bf017a031405580230042313430485370aee344c0d382db0daa07ec2c78d1f1852024c3558139099a0f0a614c0bd0176008c20184011a4a347478e83888dab019c06280ab0daa1c7c3558689027210041fe84cd1a3a3c5c68f457785de08322bac0bb1a16019c05f80bd018a313495a8279054e0a8414a86091a32345c0be85771a3a015411a85750a6e349c7c392f70802344c7df870f20520c441898d15014634322bbd2b5017a02fc62682a70c1200842bb81e68aff15dc2bf8608965b0b6497940c5818a30a469342358042079a062d2b1046a00842e180c503ce16bc86440c5846a00840f292b10472344c2d182331a2a08fc68c80c51a3a08d4048808d01560084626827904ca0a8415182910c12342468b843103ce155c596809f18d92cb608990c501e2346c7868ef9258619d46908d0f0736327a062d2b1046a31340628d1f1ade2cb46934d6f8046008489a857d0b3a099479e4b2d846a00840f280c51a3e4ac411c8d130b46008c6268265165a0e22062d2b1046a00841d5939904ca503c68c82a11ade031469382391a2608142da90c903cd0316011857d072210b48f880c4a81f099495882350046313411f82371a4e344c2be859f1e7b2cb41c84d6f9ade31b411a80232946349c2be838a9adf4e6411a82a104ca008c6b78d2128ea344c17480c5085a0e226b7c08d273208d41508d0904f202ac1488d17022603c47868675054609941d580211ade3cf46934d6fa56208d400d80210b8608e48728d13040235bc0e8948aa73308d495ac02103c94ac611a802103ca08d46148d270472344c97b823f061634627c3c26501760a841774c29846a008480545758aea30a211ac0211a2208bc11a8d151a263e1c12982069f0f344411d8d19047a349ca3c8d11046a344c11e8d270b42347c2c6823b1a323e1c1748d0b05b208bc68a80a31a1a513c6908091011a02ac011851d09a2478435687330eee0ecc284833308ba0e2468e4f879a2208bc68a809f18da08ec68c80a31a1a513c69082351a2608f4693809100460084626820d040a167c127830d04ca2cb432587210baa349405f83911a123e1c68e47218c8e167c304447787ea140c62692b105263dec6858103017a10b422e847508ee3474304839b256a347c26891a50e424c2e3b98510a56b3dec011829302064ac495a8d150636455c3ff82d4a2af16748ab52b58466)) (q (ReplayFast.packedGroup 6 0x518ca35450d84f20a541488297051a342400a8d18898f0e748ae8d0f285a19bc38d84c7073a4574687942d0cf21d2433786cf0bb234841f991a506fa347c19585db1a2a343c6268411081a145c1e28d25077a3dcca1544c780a6117422f922687b708bc0298fb30d8e01841429141076709e407e43179a1206047fe42fda2120e2c1a185df0b490b6e1ce83a31a3a3bec68d42818a6215520fdc06b1a3d07b68a88d0a818b05dc06241d3866e4ada09cc1e5054234241488d170226524468e81e70aae15b46939131218903d62da822a81e705e48aa40c5862a066a061c0a71a1a31b468a80c31a22192c17e8d19062a31b408680911ede343c2b68fe51dd250c2061d26f0269014e626802301e6347407a8d0b0182030c029840107fe0fe46938d251a3e13ac1e1859d1add014e0298d09018a02ac0f682811a4e07ec09c8d21227e02846868c6d021a4a3209cc13905b6343209cc2811a4e07ec0f681d31a2203cc68e80531a120144062809d284e31b482981390e461c947be8679050a03a4030413981e63474a1382811a4e04e469281ed0bae03d46858023234a0df468f832d09d60eec68d83dd274d0b6e0f680f31a3a014c684801b1b921432140c0f31a3a074c688855b03da014c68480c5034e05d4686809d014a0a0463641ed81e634740298d0903a6344409c8d2503da05d40c08d0d1a3202743258c6d1a4e0294140d4171a4107b614081fb03da349a140c0531a12074c68882811a3203cc68e81391a4a014406286910e220b6c32585cb1a4d0b6e2ad945e850303cc68e80531a12074c6888051018a0a0c1408d2703f63e847d986c705b60dec96282852832343a16dc0c503a61b14688428183a634440798d1d018a156c36281ed81e634740e98d110ab6170c09c8d2501ea342c011806900d60b846898d1f09d60f0c2d1934483a703d468580c30046006c0108c4d03ca079c2b38b3c827300840e98d1128fa074c688813900a634240c180f31a3a118407a8d0b0186030406280ab00423134826869d0e4a3eb4034806b0022344c68f838505d2155c97b81ed0b460a8c304424d8aae079a09ccd1901e6347405580531a1204e4826869d0e4a3ea40e98d110306118402880c51f5a5144a41413983a604e468841fb81ea342c011802103f5074e00d81d30a1908d62d0820c83a7014c684818301e6347423080f51a1603140118021034e156c69381d303f701a40358d131a3e168410681410785074e0298d09018a060c8088d1701e6347423080ab1f4e3eb4086914104f20a0c6868d19063a40fa0d3d0dd24e60e1207ac0f5046a349c0e98d1100a634240bd806701e6347406280ab013e028c0538c6d1a1a348408683f316fe394c6928283026b192c68c40f580a634240bd80c500ce014409a86910eee1a2438f81d31a2203d413f8d170506346413c82351a4e192c692824d1a26074c68881a701e634740298d0908c208d4693817b018a008c62685110a1e13342688d1f07860eec2c6859b03f60b64186831d1a1a190c28e83db1a4109360798d1d00a6342411a8d2701ea074c68882831a32192c692846102f603140338051026a1a443bb80230a2213342688d1f0b420f0a09ac0531a12074c68880f50506346411a8d2701e634741ff947881eb34540e98d1101e634740298d0901ea0fcca0a913f18da1e7468640f59a2a03d468c82351a4e014c684817b00ce03cc68e80c5015651ec7d640f5846a349c0e98d1100a634240bd806701e6347402880c50042093434487ab01ea04d4397845d08c2344c16c8d25041a16342d08d1f06664a441d9424d81e634740298d0907e63484050913f18da49bc686423580a634240e98d1101e63474200817b018a019c0288ff883a708d40798d1d0042074c0f282790522093420083ff28c1093668b80531a1205ec03380c50156394c3308e872849074e2b3856d027203cc68e8d270802014c0988c2f1a1205ec03380c50156008c00d8021189a3eb422e845f1a4607941328b3d055a3bac263413580a63424033817b015603140288fbf0e1e1a243538e4b05f604d4686830f208503d60298d0900ce05ec05580c500a23efc38786890d4e420c16d9029029a392c187819f1a1903ce0298d0900463134079817b050103ce0298d0901ea149c688827f1a2e0a0c68c80f31e7a155c13c8051018a008c00d8c4d03a6345418d830d0c4e4cd42b2856b0c12349c0618d0b00ce1a3a0e9c0531a1203d413f8d17050634648318c6d1e7a155c06280ab0046074c18e8d0d021a1b24786831683a73cf40e985730af2014c68480f50506346413c802300360084626830d26660e220e9c0c501e63cf42ab925f1a26014c68480f50506346413c8d2703a60934033830f283909360e9824d001e340c37245278ae23cf2079c01b01e614360318c6c81e73cf407a827900a63424011801b00423134079914102260434a428d171a1a349c89a85790ae634441418d19063a0c34999944a81e7023c79e855700a6342406280ab00460e2422e850d01e50c5e80180f281f300c481b840d1a3e0f148f240f5862e34846e2831700460e24216845d0716014c68480ab01ea11bc692818301f23c34293810d0aeb44fc68645278aae014c68480c5189a1b24688857f0afa03046938d0b0806320207ac0230716155c1c4842d1e1e) (ReplayFast.packedGroup 6 0x345c189851103c608141278884834f005c2ef812918da06dc68885110c5a069a0dbc017014634342ef81b71a3a029c69084751a4614840948c6d074a28220dbc0f30e36005c0538d210bbe11740948c6d0736456ca4d41a781e61c6c00b80a71a42177c22e812918da3134288855723de11f468e9469227503ce00b85df025231b462680f31a22144431681a71a4611b40db81e5002e029c69080a31a1a177c0d38d2308e2349428e80f31a221adc0948c6d05420a54293946d1a32345c189819a834f177c0948c6d002e03cc68885110c5a19bc0518d0d014e34840298c4d074a049ca168de91a1e346c7b781ab053e44ba079c66f002e028c68680a71a42177c22e812918da03cc691847508e23474692839b07e605e403081a7024a08ec68b84771a3103ce1d2812700c1005e2ef812918da005c68e847508fa12142408d231a4a03cc337873f05b634841fa83a506210b6e0948c6d00a631340528d0d024e01847f4805b05b6343c01483871ebd03ce2ef80171a3a11d4691812918da0c041d280f31a410c062ef80171a3a120469284751a4604a46368d15060234441ed874301e634841fa83118a2e1042079c76f0bbe005c68e84811a4a11d46918d1506023444117812918da117402780a51a1a05e428c80f31a3e143c2858403099a349c88485d51e2d005e68a83011a2208bc2ef845d062219bc38d8f99070a0ecc2b981dd002e0e021d9c5df08ba0c44337871b070a34541808d11045e3e640298d2107e60df400b83b303b50e16188866f1a2a0c04688822f0bbe11740948c6d07360e746908d230ae611c41c28d248623014c07e812918da34541808d110bbe11740298c4d04f218c41888d2508f611c4691839d285a017c0308d0f00621a34782912f1a350c46117812918da0ffc0d381791a1a44fca138341050a002485186cc834f04a4636804f034e15cc690839b06210c0668a85df08ba04a4636804f00a603f431882a1052a0a7c68c8d170462167468e83010cde5114a2185271a4a34341ff8579227e509c188d05300060d02180c59d1a3a345402980fd05423464118829f0bbe18c422e8c4d0602155c2b383850c1211ec69243018e12014c07e82951a2e0a8468c8311046209e48ae8d0f091e348c7ef8d250af20c02247c12918da00bc11882790256131c7798d27011651b424785748b3b04a46368d1500a603f414a8d170542346414f85df0c6209e423a84811a4634940958579288a19bc3848ef3291d0e161ff871b025231b40278383070a0e6c008913f0b3a1dea348c0310742017a347c1751a191a360948c6d00a604ac07e828f1a2d1a1e23786458ad60e3a074c27900a603a47fb45c780a6117407592268ae7156ca4a451b809e1dec7d0868b20a619bc363800700c203b40ed448f825231b41cd83f706821a2c33b9441091d0fae025927e86ff08b4a1143418736017a18cd3431a1906d62b98142825306d469381291a3a4adc00f80628253027c68a94390142348404e8d0d025234240ba805107e607a469191ff1a360e4c3f98fa10d2e0dfc2e688291a2107a61f9817502220e6422f81e900224fe20dac09f1a2a50e40508d21013a34340948d0902ea01441fb81b51a3a0c6469181112816117c5cf43198142171c69041e982220e641f541b5814234841fb85c3013e3454a1c809d1a1a04a46848175063206d468881e900d201ac0338d131a3e342c812910908ba155c0f08d190d0e47520f4c0a11a420fdc04f8d15025234240f48d250a362c4469141e9814234841fb81291a12014404f8d152872027468681750d221ddc28e9017078a07a468f9025225a3c620f4c0a1287634820dacc4d0ae2516c0da946706860e3c57a81e886330284690809f1a2a027468681291a1205d468b8e8706320d04692851d28661afc247c6e91d5d04a66a185df013a34340298c4d025205e40bb81731a4a34646858481090634742478d1f253a13ac1dd814b05ce47a22efc05301fd04a6a148645287202746868053189a177c68e868d1a2e0c64686805301fe11d42408d231a4a04a41fa87d10f9e3e22346d29f01fa018c23e828f003e3c2a2efc5df2869191604e8d0d00a6147429090471a49177e1f980552872014c1c9832d01fe11741be86970fe63e821f5c17508be0faa2e6c3f3072640ba2e3cd1d013a34342e38d112836156c68792070d8e1b94757830f06323f1468b45c78b8e1b9434b837f87e647fc0318d1b003a0e4c19681e70aae0dfa2e3c09d1a1a3abc3d9830f0632346468b8291207d16760bc8d0c8af3060c0c2946a8aef31342bb83911a52079a2bbc02503cd0a9e293946d04f2013c02982a71a2a15dc68b831328a644c40538d271a421efc1f983f107ea348c68e8d1f1a4a15f423792a08aef0a9c68a850d1fa50a9e12082a68ae70b6486542a78a4e51b413c8d1500a615dc68c8315054e15cc14a8297051a3424a22898522d115ce68a85771a32149c2b945778a4e51b402982a105220a8c14d8d091a2e0c64a2282790cde1a54078830b13090a9e293946d04f2014c16c826121961c2c3878fb31f5651141538d088ae7345468b8319030e0bd419388848a4f043409294368a23014c05380a31a4234342889343024a143468b451183d64574687802f014634340538d21009e51b402d8fb303ce45aca328d1328a2))) (q (q (ReplayFast.packedGroup 6 0x5ec6858c4d0aee433c2bf409380b203cc33786cf002e34240bd8d0b001a003c6888015002634540948c6d00a6024c689808b2841024e8a8819d223d022e0d281f680b300340078d11002a005c684812918da013c7b88005005e394c68782791edd00560298c4d00d201ac0338d131a3e342c0d982e9223a4bdc0a585b509ca190a007c00d002e34240948c6d00a6022c68781a3012619bc33a86cf1f321af40ed827904fe345c00780151a2a07dc6898059061e0c7468681751f5e1eec0a6806703d901660948c6d0116343c0d1800d012619bc7cc81db04f2003c36780151a2a07dc68981dd002e342402c911f1cca05ec685400f802e34240458d0f0346024c3378f9903b609fc68b800d025231b4027810d01d234343bd831d001d024e0458d0f034604a4636802f001a005c684805b00be044c0868d171a1a44fc05186910682345468d8d1d0126435c77d845d0aae484481886988117005c684812918da014c045810d1a1a44fc07c866f0d22346c0d086cd0d8e3df439281a700d201ac68993bb1a3d069e0948c6d002e34240868d0d227e1a4468d9141009e3e848f585c71a4a41a468e839b20a20d020d0c0171a1204a4636808b021a343489f80f90cde1a4468d804b034200340898d17063a415c8a041a1825231b43488d1b00a60684003802706820cdc68e40f9801a04a463680171a12022c0898d17021a343418e804f00a631347cc800f0ef603a40bd81db1ef2342c0d08d1322a244740b082210c85003e0348067001e344c685928903b5022e00a8d1501f20c3c339812918da016c0798003011503e600680171a1204a463680590116060c0ba8d251a1a44fc079866f0cf23e643a480f91a3a505ca2f40f9802e34240ba8d0d227e060c692817b1a1604a46368053189a433c04981a701f2346a0d3c04b066e009c0d08f0503ba11fc2ab90448127005c68481751a1a44fc0c18d25025231b41d083a50126346a079c0171a1205d4686913f030634940948c6d1bd2018468d9427074a3474049d0691a45022e00a8d15002e34240948c6d009e1dec7d08f71161e19bc363800708ba01840ee837b290d016600b8d09025231b403480670116344c68592890d95005600680171a1204a463680a31a1a05d480886cb1a2e09e418d801300d2019ca0f4013802e34240518d0d02ea029c690812918da013c3bd8f710cde001401880611f4e346c1cd845d21ae3472006c12918da013c00b8d091a32060400a8fa10d8e3ea43bd86b70cde00340788d1b01e63444141924d0d8a0a1404981d50aae0164009834123c6347422e904481e700340948c6d01e600bca1040f3801a005c6848d19030204a4636804f002a1dec33780f11a36014c7b893431a1a3dbc0db40f1825231b4018812918da014c348805b227e0c6200ac00d002e342468c80151a220a0c3f74015a8fe003600b8d091a3206040948c6d00a609e40798d11002a01a4035800d1a26347c0d981b51a36484c68781a7227e343408680f0834f014c0348d13036601ac68f92131a1e019c685800d04f2005c6848129080a078405481a70cde1a548f1845d21ae347482688a91a4903c60788f851fd1078600b8d09025231b40518d0d021a1f0a0dac015001a000c13c80171a1206040948c6d036a345405380a31a4234341d0810d22d201720dac01500ce342c0348d13001a09e400b8d09030204a4636805303c244fc686810d062a03c47e3869b029a1c3c0da41e183ca1c6c0d9916b292207820f2c12918da19bc348401584f2005c6848181025231b4027877b1f4219bc35b8fa903aa00543488d1a83c334742ab85cc83ab005c6848181025231b402780531a4244fc0538d0d1a2a0ac418a8e4b1a1651647d74015802e34240c0812918da013c3bd866f04f2014c6268405002a02a43308d17051a0a5c09281b79a1e069ea1791bf1a3904960d5912e802b04a4636804f002e34240c08fa11f5209e402980a30a223434317810d0a1a0ac400a8d171a160984a2b8f8a81e7005c6848d19030204a4636924d04f2005c6848d19030204a4636810d1a1a44fc07981251a36435c68e839b0a36000c0078f8300bd0496018869107421a2c337800f1f32076a079c12918da005c684810d1a1a45040ea8d190302014c22e86310f5607841598d0b0aae181c1308143029613e4079846f238d03ce0948c6d227e005c6848d1d21f20e6c28d84eb03f5005e0948c6d009e014c2ef845d002e029c0518d211a1a03cc38d81b7034e4d0c09281270a4e345c6918d11052611d468c8d1d02ee08ec1cd92ce836f51a400b41a7836e34440d3827901e63e643848017014634347bc8d1303ca0c3c15082d9054e34640bb823b06050a9e00b80a31a1a0ba40b493f2854306dc68880f31f32069c13c8f791a261dbc00b80a31a1a029c69085df08ba04a4636914f1a1e42749629469011a08f468c8d270c96349414fc51d0a1d07960db8d1101e63e640d382791ef2344c2ef8631002e028c68680a71a4204a46368c4d110a093c0f282052612068423681db1a4602343df41e5836e34440d3827901e61c2400b80a31a1a0b641828d1902ee431a0dbc1a704f203cc3848017014634340948c6d0a220a8414a946d1a32345c18981b705b20bec11f856d1a4d06de0948c6d002e028c68681a7054234641538d13052a) (ReplayFast.packedGroup 6 0x181ca494829817a04023f9c14309e11a3e0b98cce88ef11dc34741b384ca06ca3f7c60f26911f3e034936687f30fe48ac47bf878e51ca3ddc3f32931127e10f849e8cab13ec32a47b384a2496a3d5c02b00bd1e8e0a791868f4316bc45b479d8b764c9a3cdc4f5107d1dd60af823e8e6716bc6fd472b8b762e2a392c3931d211c8e1328b348e2316bc595470f80ae3662386c10b17191c2e27b8b748dcf0aec54146d5a5d623aa29dc2630a751b360e581cf035a4d92365c0471ebd1b2606d80df00923a62362c17b26451afe109932a8d57011419c83df06e11a9e27583c28d47168479040f981f22c4c1ce8399072a33da07cc0f90d460e8c1cf8cfc8d473b541d28cf281f303e476b4593a47a3b0229cc0d901ae14e224cc5290932164a350c51309ea4b349ab883e8d3f1cac772469b897e0cf47b546998b7642a2347ccbb01a91a3630385ff25ce13a478f4673833a0ca2285d1c906120b2c7b084710a16099487b43a988120ea2330c5d325a9177e2dd825107b64c9a1d4d1c506a20ea22c9c5931e45171e85e848c8b6716241b6459d8d461d822c9d1770ea115fe19c923e81f303e476f41b18362153c86941d1a79a07422bec0d302ad15ee0e091148af3151c8cc850c8aef23844758bc111c61294603457589f6114a18bc44f062d15ce0248cb886270c4c48e8d2a8ae3410470045278a5e2dea28dd3eb2149144624680b327d1143e076822e8a1b096c13a450b8c4a3d8416591c90612161c7ef82ad0552098c0f344c7a54a0aba247ce1f1b9a0434663448594e6196c546447d8a521cda19ec42121e6114c024837100460cf419b848d01fa4ab48e944778b663bd2140c5b1050111b612e87a086f30de424643fb892a4d7a1edc1cb039e16ec7ee43b387e637221c2c175032d0e0679c85411e5e007406d437f84b62a4a18cccf7079233d2180cd2f1bcd0b6e16d830114350c5e024934f06e50c4e036891d1b86085c6e8431180da084c6064303a14a0e22180d16705b60d3c50542dba592459a158c8790562033406988b28563239c0658ae6854f034c93542a387de13dc1e183e88543174496a429b861a194214bc3fb22710a461a083f324690a162c9917905b90a0e2da904e849b16ec4b2423f816a0512117c0cb057204b434f9194844307bc11341fb8ba242ea0fbc5b3248507b6313861f0b1507961db908683c30d1c1e041d589f624da0dbcab11db506d62e8864e83674ba488d8305017645ac15941a78b9e43520d0c367252d04e62e0822a826b2c5460941298252084c10a8e4f079a3942094c129042e3a4c1e68e948253391c1e68e48821304246ba8ddf023e3272084c109191a044c6d241098212041c67240539932014c0948d7102423252094c11502163212092c5ff0c0e0ab2091c60d2465045e0f88c0c821f094419040f996260e8467f40f78c1618947b08a63055a4a9c59492aa81e7043c52c40f184b607049d281f11082054c13a40e981a6486422040c38b7e1552049c49926bd024627e937a811706fc8a440598b6a08042d5405390ae045c0958122802f0fd40c2877a802b037c60f4013816a4742007c045174d00360078279002a344400b8d09001a3dbc68794772745003e0948013001a003c68a80a904665252007c0151a22003400b8d09025231b40298c4d0a22022c68c80591a2651dc11c8d0f1a4e3dbc0d5857b0536003a02cc08b1a32005468880171a1204a463680131a1a043402981b300b2342c7e68029005e343c10e81c88117029c69080151a22005c684812918da004c686810d001a0244046823f287e349c02d866f0f36491a02cc2e922a244740a584f919f10056006822f047a5272009c00d014634541188d19045a344c1198d27045e344404680171a1204a463680131a3a0054337947b228d005689f812918da028c68a80131a3a0e6c00682311a3208bc68880171a120184a1781130d41004e00682311a3208b468982331a4e08bc688808d002e34240948c6d00a631342be8eef05220a6c1518d172782044c22e9445228e19ba006c017025231b400680591a3a004c89f944907ea0fdc0498d251a4e344423783170269004e0068129018602a400a8d1f1a1a016468e80171a1231b40458d11002619bc34a8f99204a442422e855728ba1e8a00ac0171a1204a41fe83fb0029004e686808b1a22005c684812918da0434009800d00b2347402d80f1000a346c77d90d70aae11743648f0d0f45022e0099421002e34240948c6d021a030c68a80131fd219bc33b86cf0dd203a4689900901163462074c013001a016468e85711dd1030e00691312935004e00680591a3a09e40098d11292e005c684812918da348489f80a71a1a1e7468a401384f2016468e808f002e34240948c6d0026343c049913f1a1a04347f4866f0d2a03dc22e8fee8127016468e83f507ee3494693857d0aed016600b8d0902520fcc20083ff1a4244fc00acd2701863492009c1ab03ce47e42b694891a39003e09281391a3500360078d11001a005c684812918da004c089810d1a2e3434148902c8027005c68480590d1e016407986770dd219bc38d80171a1205ec685800d001e344400a80131a2a024c14d82a301d2347407c8d0f06fe344c0d982e9223a03d497b40f9a27e014c62681ab024a346c12685cc81d3005c68481831a4a)) (q (ReplayFast.packedGroup 6 0x4c4c20b852b04ba469a2fbc4f90ba216bc84485f50bee19342d284eb04aa06743f3816c87f72ef45e883fb17bd21e63148879116d22e627b8efe91630a4c08148af885247243ff861f09f204f44579208890b2ec424288d0915f413c07e859b26ae12423bfcbcd0986236456c8efc890b0ad456842838efe22c213ac5c1209d097e50189db04be2d4c13a8b1d140e0a0c4d68a09278e221a141d3db163624f445688b884eb280c13a8af9090a230c457865b15ae0a0c46b48af925e22bc4b048c396c6253c45688c284eb2d4c305825f19762be45b28275090b26145b0427594b212140e0858704b62d0c32d88c3095a09d25a1cbdb11ae14a46884af99686196c5a742758832034413a8af896a7347c12f85b90826095458b85e694d70c245354b51857629925a6cbdb0cc22c6a5a5c25111cd2c5e2e9858a95ab32ec6318c99236e06b41068cbb18c6239e2dc85d11ea51ef6399858a8cdb13fc911458f81a20ae4473435fa04a310a141c2c3031a1ef210cc21922e9097e12f835f050619b45dd8bb316962ebc5db858f163a2c5a2c7c419169a347429587950c36345c2e18f4f05ea163a336ca0304be0d7c141866d15a92c761658ae58612261a56acbd516a22f8c20c83ad15aa140c9c0852d0f2a2b9496b8b1c95ab475c8e48be1163a1e5629687948507187c30585d10b5e344c55b828304a22dec2ca8501014a3fc404d90d325a62c3a1afc35f15a9086610c878695a3486c5684b4d8b0e2ee256acb5b0cb62ed255bc1bb17124c221afc35f117d1e5612e861b0f2a427c3c69190917f2d7432d8bc086bf097c5b2835f0cdb281c3368a0e86bf0d5c30f846d036a0bd468981ef117e2adc3be835f0dfa419c56a4ab786ae48e4506435f83de1df43c286fd0ea6419c1af9294917f2d345a9841924721e143a9843f156e034445f4b6596ca196c5ec4d13a10e2ac43d0425f84be344a2c7c52b0f2a1c0468b858f05b9347612d8ad09a2f1e54332878d0efa4f7c8ba81ef03e206fc3d98a869a272ef45e4c657176911b637d85d30c4e16bc29b87331e322e241dd934518864e7400f8253281a3fc42f3425f9a26347c236858b0c4e174c96a8b0704be345a3d8c65717a5097e12f84d589aa2f2212fc7b10c4e097c32b8bdc8f632fa4295841906ae473412f877d0c2218ac332825d163d135632b8bc088db2f545e18be50832348c5f183ad08da2f842e991d725aa34742818b1d09aa1d9c3d886171a4d11b620c8be50a5a184c69285c325aa347458e846d0f5e349e31a82c111b134961d68ae50b22140c3c691c90f2a097458e4d238ba20a842c58627160f14dc39983bb1e3200945834d21875a441a68fcd1f16d6195c5b14d1f8cb619645ef4d1da60a2f62689cd1316a919ce12786729a3702f47bd466d86ae0eb433693b7220d097e1d683570cda097c8834ad9856a486c56c4d1980424f2a68bcbd30cae2f5a68acbe50cae2f62689c657169d344606885789a1f02248da80430501099e5e4826717c934362a686089a1740843044d0984d2036a681c8a90b492ac629e83ba8e4f2ac43934cff84aa17442d7832519fb02942f34c798c3e0a6a59ac2e9028d2cce2308b348cbb2ccc07f4319863231e211ec23d0cb90d6e196835a99f3096c9154cf78ab63b3267ad08901a933ce1cb8e3a88cb03b412c846499bf13d487e4ccf8566181c2464cb987e60df264ed37704e132660438138992b336492c8cde990f395c720855b1cc11b7e3be87870dfa1b7c37a80f099031824175930898ff184c30b89d298db195c51d4c4d89fa116a61bc62b01aa0c2c0da4c3187921e62617c657141130b625989b6985330a40a981511b1130a6006814f1a99086636f8218983f05a406a814a982708446a84c0780ca01ac69e4bff89ce2e222e5cb7f28260fdc11985ca973f18c4246924f0c0e2e7a5f6c3f10792102c7e18076973f2bd461b4b8d8c122e2e218842f004d0c0669783011a620f346f84b7f87ee1042574ce0127fe15523d1c7a3185a2ba25bdc5b50a7e07fc2d34b7584023fb259ac7bb21a242ca596c0671fc52cae173922096532ee45f6835317fd29967b2863494ab138c3cd49218142179a44fca8b113e299452a850f12412c564cf8657134d2c4e1fb8f94962334ec0064b0f82d205c427c814a95d300b408c805a95cf01a41168fa0956311742538bdf0942236a549c35714f21cda393c4a711de2f4425b8c2a892f125c7928727074d2a0e298858a94e714a48e24a63860616024a3d3830c063a92459c49d0836141490b48af90e6251c12d82c3231122b60c784ad19e10d7e456835f27722b8a456c8ab115e12a4456433d8b120cf21afc4b7095a2b4a19ec623084212fc8d188b31ed60cf41af838a8afb1c04382874f0d661dac7ac857d0a324eb252ccad70cb62af24c2c65b17a525ce32d8c3091e3196c478491d990e04546b948eb822231fa474c38b249d1ef60998d5d1e6e15f226bc3c907e21ef20abc1570d621abc3778f4909ae09c2473d2191eb122d645a8973019a032c57448b591d221ec06988b491c7488479d814291c30a3c24648a1914227e245bc4290a264b2c31490bf091522ce3118f15091908de11d82371ce5143622091830a1909d68c1827490f321e48e348a193720b0c449487988e242fc88748578ba24f4a41fc6010bf6) (q (ReplayFast.packedGroup 6 0x221c5028a0f038203b40f88dc28db7458c10545498126086c30f93db0c1e13f4844869b0a92282a2cbc2b50b2d152634c84fd132a26b40e089db138a281c5028a0f1402096c30e85488db34cfc15945c5a14a3c2a2cbc92f132915fe2e885af12c1141e5da8bdb17a62c6c5e58bdd075a106c3ca42e3860e18ac8e48a8f25a9097e2e885af03f606d480a86010bfa340c177421b9a3e1dfc10d423984aa3d4a10dcc2f0afe258c11c8a9117be2d545f28d1f012646ac5de8adb04be086c5f482a10b8a2c7a10dc25b00e214ac0f8821b0a0e1b64171878b026204cc2cb8bd7075646022e2d1ab16aa16bc4b28bd708da2a2c5f38bd10a52186c282841b0ec915fe617823915222d545f28d1f0126183c27e90a9235642245de8be915b6097c2bf8a8d163d15fe0f8850720ce0bd437d8be709fa097417181310c3615245eb842324a613c42bf80908a9307c4295918d075a1e34579931e8a0f14ac38087030f021b6c3c7854910820f2c2cb4239985e2f7c5aa8be51a3e024c307824d0b76094434c874b17ae46ac4b18b1f177a09742838be70a5208e47f385c517d20eb43b58bd10c52108404b894e8ed7097458545c583f6145480a423996aa2f5c4b1825d0a0e2f9c09982f5244a051c38087030e0a1e043c7876b0471141e2368a0c84732f5c5de8251041e20d441b830f0a522adc5f483bf075a24b42cb8e0709b208e42e285071ee92ade12885bb0ba216548d88ff0951f4c6488d4a8da5aa024c2eb90a8941b09442dd8a0c91af195c46b4a8b8c1e18a421093091a25283631385d3141a165420a809b129d2a2632b8bca950f11b42c5435f8b5e1744313853706be1cca531c1f1263d296612c922a8e970c243a54a578d32183c27e8cf4941b04cc8eb86fb0a060bd47a649858c52144c3284961956e344a287c18f0942143a4a8c13312a121ce3be878b27bd12e64b188730972258243cc51310f10bde5aa8b6b05ee2c7a4a7d493044d24f6649893d1c3204546dd493d99263292497ca0b135a276c507825b27b123466fa8deb078e37ca461c6390651119630e82b908c922be45788bf917e0f241e38d62917f3adc1e68d6486330c6463e83c7079a31ea457cd671d8e0f2c75c48ab9d6209ac857489f8a2a19423d2c32906120b4a22cc459189a1084264425f84be2b6a36ac6030c0e298a12fc1c11521024e501812901260c1c3d28f4f25e2187c0da88cb19ba0b2c30589ad04be22ac0e593152632095424c83250a26061c04b86d50986302444f48ab860e4bc466e861f036a232c06f82cb0c160c3c16c820f0b7643841288fe7014a025c3ce85df0c724b4c00f804b01fa0a8c280851309c21b546d48d9f1b0235dc0bd8f1084bf097c59147a5812604a43bfc3070e971bec2c545f3860e46f2279c64f0c0222f224cd0bd028a09a498344958402344a242c5d1104e080430285fd210e0bcc454864c84bf034c06688aa83db14f49d8413d86ae2342078d2ab0559024e078825f012604a409e81ed140504f630f860b0852144c42b91d7239204f443c84f309ee4d5c1de8491004603f20f6c1ed012604a40788587141212145028a0d0a52105c48589c5135a4dbc069874b222512162618f608863182c84441ed83da024a09ec1430862238a094ca090cb627b2078c25f0126182c4ed84f927ca03c45448bc3117e4f6c2fb836d027a2ebc8278bc7098607c477e91d9063641641048ad3039604a49ee40f18126097c27c93e513b603c49ed85f706da04f424c8a090be6130c2bb8efd092a12141048bcf06ae07c474e4495892a413c3058efd23b2121418e905906ae38e42918eda8be74f6c5048a87151e2a2c26ac417092a295a24cc25f012603c49ed813d03db1dfc4ed413d8a2622ba078c09304be2d9407893db141213e430f860b027a10a428993d324124bc48eb8c7923b641bc8e3413d8cb62d6c5af8b6925f217ca078c25f13b6024c27c8b6514124f9442b813d0b0e196c5ad8abd16be2d9c97c835704b6105c30c8529234d024e26a825f012613dc461849904be024c46181ed1a3e276c68a87a517a22f7c5f4896315b6105c295825b01a643bc88982b50ea21d2c3aa86db0dfa199437a80f10c3a2a4458f8309021d1e9632b8bcb17ba2b5c20b86150a56096c9e187a5119b1d4c6c748c39a3e024c2dc825f09ee230c289920923ae0ed48848413033a020c7b492cd0ae605c2461c25f012613dc68f85b90c8617dc56a89db0946130468a88cd0cae2fa456d88c3152123365ee8a8d15ae230e0f881c118be2fc462d44998a26475c43c41ed8b72174409e82531ea504f62dc85d1076e06ec0f2409389aa097c09e81ed012610a4314851323ae21e431f88e309e64d5c26592cc812707b468f89db094634540498bbd17a217cc5f440938cae2ed44668bcb17ba126420b80930c2a14ac5a6874b04ba19920f6c13d1a3e0db412f85d10b5e215c25184c11a2a07b445b892f0cae2ef41338a911186258a497cbb5119a258454688c380e235aa45bc09b0132179a0f6c8570b5e17442ca80a5013633fc41e879d1f3a07b42c583fb9bf614dc8128580827b347c12f84f907f618a428991d7239204f407e91c687f7097c68f85f713b6128c68a83fb0fcf0c2446243fb8fce2f445f483fb163e105c295875304ba18743d247e78cae23345e58bdd1636) (ReplayFast.packedGroup 6 0x273a5fcc65717f125d620c841712e91d7e3af8f2a97ab0c7444f416b829605aa5b9cb7318f62f52503c37b11b521861de8a068a8f0dec2a3426790c2099a664c30d03690ab631580ff0559330e0f883ad26b932b69b5835726b52ac620b91a88b57415419d85408b530eec2d545a78b4e2ac42d44ca9885a11ec7bd8650868300bc1a04c9b96223632639c4df0c992e860c98ba08abf14a42af487989ea21e260dc62910ae15fa5d0c18d124d25760c9818d130123e65d088cf03262602467c8cf1742257218cccad1c6a0e84679430198be0c64083830086270c4c0838c7291b323e443d48d39c7238fc1d08cb48e2344241c580250e2104f6469813d11b1300624990a102291576861869322bd10be6548cc31c510ee609f84f9085e0ee427845478a52157488885468693181c1a447118a7a1c425f7d3e1044921864308c1b069e0d4c600486186a20d4c5f747f38caa13d464d88610fe52e860c7818d174123e647c8191119d330e1cb8e2a97832f046544c9b804613d41dc87f28447088c11585b52925324e209809707d132362a9858a99170e5c7354b218cae2c82552c65715492f2e5e58a509913195c44c4bc399122f0c1cb83a11da532267688ceb07363b3a626c4292659303e63a8c6f072e34e40068c4d02a235ea10dcc0f0436009a63ecc8b1b5e0e5c6d94c7b87420e6c7534c799912323262fcdb7282236b2626cd85072e361a3f7c5370fdd30fe0118372896b30fc44c84b51121310e2db8554987f12ec25b8a4898774f3c44c416782ce0c92608c58b273a1bea605c45124892f3e2db85350aa92f0e676839319dd2a165e78c108e4f302c663412b950a2f0c9388c9a822b1c9c25388ee8227044c74081151b99044e09581131b9d30ae665839519913046761926319cd302e73d839b1cfd0c6e18d8c07840e0bb25f4ccc51ce20e6c7364be780920dca5f2c657133d2f7672b839b1cb52f065e08e2e83a3154c0e8427f97ba333213dcbe504f63acc6f0427b84fe09ec6f14be5a22e3a225f1cea31d420e5c66b4be18ade0c0a5eece8d072e3a3a599cc0b1bc23b2c6b48ec31d922ccc75d4aa795362a9c5558a9497b733046618393197d2f668dd917497ab33641c98cda97870e841cb8dec8b27164c5e18d4b19c923be5ea84b7093a23ba5eac8f9094a30aa5e7cbcf19ca0e646714bcf873a49822dec5bd21590d2630283489797287c1d68a40977b2ef475d4a79819a0d4c53c91ce978f23bc615818f12ed2f0e6d5839319c12f061d08e28977b339c1cb8ec29777079c1574497869e125a5dcc849164a474a5b7c42316de0ce42784a9fa2962a7a5dbc52d1f812ed62dc8b6184a64efa54fc62916c120ce2df8a9e8ccb094c9d045458a561514419866496df108c5b7470b8b7a0d843854a7d831e29f2545c4cb27d1255e06c80d7109123d64ab88f526062e6a297c52f15152c2e2dc8b0a847316e411c429f87ea0a7a17fc60305fd2ece15c9196976313e487d4baf80ce301a414c29d105119562128654973f0ba498c40f7859603da5c5c04f1ee11a6e311869a962708cc5894b7b806e4242148c39b05210c46120831096d305e484d429f82f20a7a2d6c3450b590bfe1a382fe96cf16d49f1497b87e641fa0ccc1790331255e4ab8877032625ea36ac5ff0da923761a9835111b92b1e5638608965f185430b8b2e96cb38cc7178d471c5238ac5998dbc96c7032c6a7483d833a20f25b0c51305350b469ba82d096bf4c044d482c1858221fa5aec02308564fa25a9c047004d250632b894094c70c1c37d425d84ba298a5a6c2510be52d0e0698f449647025c1134b1f85a6337258dc5c121592c6604d8226961713ec9ca4af9875a2bd60f880711ab523366ae80d3119a1bca579c3bb20d5037657680dc95bf02141f649338c5624ca56cc02710922bd256ac51309ea471a569c42d12b12b4628990c0957b195c5224ab78c660b22548c60d0a622c024acc631187d23de4ac818d032223da547c36b10912a366738da7023238c2545c53311d1283e7978b00941b196c4fd41cd804a007c0e64125824a4a92505c421092106ee0dd85a8940f1fcc05a84f094032b7c85f93ec932b195c6164961987626d24a8c60f0c110b461688c10929f0104115445588aa404a497c0cb031a360a496c4f724f213b403f8b8a81e3098407882ee8e9708943a5822688ab37e422a48bb81f62e7a420c9511f7920de1309103061620d695582b28f2b08c400b477f837e3ee2391c2f50509165e05982ae8a9313ec1f342fd8e462c6210dc42b117504a620c8a691f79024e10d8129163a024c10d81290a920bf41838f4f0b2e1dae2eb89648b2f187c18381b51e9e4b9c307937d097e47642ed8325012e165c36dc4991e7d165e11585df0f4e012c87a42fd8ed60bf410d80930db6165c7b546db8a921b6a3b5c2fd0436024c30f860f0b5e141c4b2857e8db71b6c50445078b5e42b217ec1290436187c049860f0b76094417e85070842524c3d98765844e3c143a5c043039d141e049821b025215242c3824d13b60bf40ea85070db7242c4e289ad110e143c50242fd8b76161c128824d0c3e17443ff859505fa3fc428a92d3097e10849f445498126183c27e869921120354049860f09fa422410d93db0c3e1a6c34c81cb0a92108c08189950db6282c4ed89c5135a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185e14185df937a173e2e88238893f24c44a086170cae25b4493894903822ddc53243fb8e26403a141c5430506295437f82830dbe06fc47b8259057648ac5fc83fb0cae46bc5fd43fb982e1ccc2e781cb093e177c00f83bb27a60fea47bc28316411bfe141865715b90a0e6128b5f05061b7c69581cb037e195c37f824d12d623dc5758ba891ef2ce431386fb060e23dc56791af167525ae319922b163e2b3a37fc65716de18cc59386ff1a710a0e4988bd312621b7c0df894104b20a0c8d7865712fd0a0e36f81bf12620a0c4a082592456183c32b897d0b5e1744313873312d623da141c28317a70aec163886e8507250430b865712da2ddc1414b6f97521bc43c1854b960e152a498c657126112d630184b491370c2c44d4aeb8de21e0c575854a87f716bc60b92bb07f51b7e36f8c24969f09647c046df834a502436f866116dd1b7e0d982b5169e06cc0d28b6f1a56195c15a8cdd17a6244c4cf89e50dbe0a845234bd3985a2f1688a8a44971b0d445e24b4f969e1e7246ec1c100e2354a09ec8dd02792dbe5af81b2867b161c19e4b078a862baa569c02315a52b56307936c8b5b180c2d648f78b9e2c1a3f5c62915a91f9e18788f68e130c24499457d81a615f217dc6e10e120bea2cac39718cd0d7e1698986836706cc3f381b306be16ec62244af83e24592142c4af1a71082e1008d4925b906ce0d9879d050a0c24105428583661ecc3ce846d03de2dbc6958b890cae27942ca85c30ba2291c2958285012e34c22cac09b0b2911b6183820a83672dbc1af82a10cc206cc6958be50382195c4f2825b27b248ac62041b38cc20a848e492d50c56446c13092e919ba06cc6918b9f0fd605148dc863f15a10d7e5b78b8d1a562e245f281c127b2195c9158a47148a0d7c42b846c971b0c1c12f86fb1a562f940e0865714b24e7c4e74a59967629646204b8984b2096c4e04b6f834a50225a7c097246d2bbe319858a95d70d440494ae9997a0e5c72b4ae38042051256bd3eb23cd255e601842912ad2abe07d84c6834b0694612483584c220d41774a558cae4ef243cc8790a262952548c28115221b0a4c8c4f513212a5e2648e98932305045b74959882e3f024abc29d0921226e31581b48d43182425acb890b490b06301895726b106961608633034a124c25a8b0d094e13f460090f301ae1b0a25ac2c125aa0c2425c85db096912e67f380970f3912d62c182c125aa0c240d28493096a18343198b0d094e0b8c350874d064243d419282b5018e3ce47d881870716344425c865717a62d3c6a78ad68e9b10841b189590d870dac1b18bb8834b0b0436181a48e572bb457446c38bb64b520d2c5830349086e10d80270c0e0e1c24841a58d864a2c0d246c385821b0c2df822b0612025c19246c385824f4416081a5096a18cc8e4862b061216dc30682e304122594192809717aa10849988ce30d8611c47a88c428d87112c92242e385c64ba20d2c1a505820c248de41a5896a0b040d285bf0d8608aa371c30504191b0e39583050417025c7f341a58582082c0d28ba3061218ac2d8c1e704972bac9c5420b834a12d4160824b04c20c1488d92e91a464aac15985fd18864eac10341a5896a0b042d8872b0c660b0425a85b104960c3c5d1820b09960c240e18327030e025c0d28c09188e21f4480899119e22672125c6330582132c15a84b5061e2e8c10581a525aa02548da809b0112007c95b80f9185d070e28991c8834b037c2a18c09113600346ca8d9d1b3e00d40d2822d04961b9437186c30cfa070c0398d39152d16c631885b10b7e08ac88d81fd03660c14130860d03ce1b6403e8b8c8b6318c4974911b060a098495982b3267e10a49498206896b0a84160c4b505824bfc55742c1858212d663d84b525162b8c2d88c250e9a1cae5d1872a95c712d43a68b4d18491d3625a928b0e9a096457184b50b62035430b85830cae31b45128a471432267c4f28a450832330a571cc1d096916c62d88c24818713f406189571e951d3625a928b0c664b8425a85b70c1a487430b86350f5e1d3432b8ae315ba2b5c1a78aee8b6312d429882810b62183490e85d11a2e16942ca8d3b8f220eea160c2bb05812a5e32b8a969a73034c8e5933b0c6934c617a8fe69253144c4944a6981a629a492b4d2f813e08aa25ac4b5184a18cc3ce8251012e343e1698328896b309412a84b498ff17448b044b596be12d2598c30704bd12d62c18c7f184a18cc6958657133e282448989cf143201c469782d3096a35a49cb8b311a1e0822697c4930c6a1ebc3768bb3112134ae32b89b69a5316fc1154d27a2de425a68ec5b10ba2259468e4d25841a2fba36cc6d905dd348e8b58f349a3b47dc8724d178bb23be48724bad840a2eb268acc25207534462ec80f8971b21245c64cff8ace474a67ac565249d33ce04a80a107d132a632d899e95fb18ac57e8ca9056533be2a791d299b7176c66d41bd837a1822676c4f720f506f60de8eea99d714049224ce581364d92639c5d118e6421a671cc09162921c632c887091e723cc1d688de99c305a4174864e89173bb499f848a99b7176405443fb8ba2189c1fd4cd989ee4072439c87322e9335e78290ae8ebf18743af46658b761992666c5af22d925d62e0824f225602147f5820c92d731cc321496992ea25a420d896a99972d7c31a4c7b8cae) (ReplayFast.packedGroup 6 0x4d94a0342bb8b6e162421282bf059e309427182fd0576164c17b442596463f9a15dc4e30b120bf45e189ad1422242c4ed89c5140a0aec466824d14050bf62c1910883ef18c4667418d842e3e3c0c6824482e302cc19d86ca82db05c40b680b52545035e0fb862f01ad078e0258045159905ae27e910102de109c0b540d78d3218cc8d581f705ba150c0e581b305ae035c27e860f0cb2185c82c8b6d0126396c65e83a507360e8472e8e571caa41a48eb40d783c6112430781f705ba18cc2a191ab01ae0b5c17e80d9089e13f482c8371066e2a1404942fd81b2018a06bc0d70c1e2f4a0f1d1ab03ee0b742a18633088e078c0d986990395078e27e8453084a108406c860f05ae0bf40f18afe888f03640fb82dd0ba618cc2a191ab088e2f5416b80d70c1e14ec01385391f6213f482c85812922164c04945818c6616041c3809097ab036416e81b30396073c0d685bb15392f4e16e88f703652f1e1dd87bc977b16bc2e880a30bcd2ec65c785d1177a13e49228bbd035a4afc0238043176208125decb8f2132072c69d90e4976b49140e54ba9871615bc785847906052e3e06a8bf092e32cc42fb914d0dbd0166873860500b123062fd82f2914b22940f888c08bc7178c115492588f6120c78243eba0aa0faa475c58901251c361f883c720090ffe34a871b08c20ffc4b89282823b2e3c49288eb0e1a047464848eb924a23ac64144a1894237546eb8d2d0e2a374a250c1111751126e24d84a114492ea67128d451c421c547114b6f99aa3a7c1cb8e9c95ef1454326491d8b762dba085caf7123a04840858c96971b006c61f4b77939e03b45184b6f812a34ba5b6c09527a92dae6378b27073631d2503ceb5177924be5b5896311b624bc56d495d9b4632141cb8da08b2f3ce406d8b250b2d233e08a84c9033e1f9c7188a8d11b11f9e08a84c90fce3ce41c68ec28fcf0454264819f1c62233c5e3895d140e1f9a086cdbf021a0e5c6ee4ae995d2395259dc2651e752ce6315830904950bf62ff82fc96530dec0388d6c858b0b1451c4b27985237fc6148d3f1afd01360268554955f18c45928aaf004d2c862df8535038a1552588cf3923f909d627b8274950f18c454349f58c5618342a689f495bf182c65d44e7936e0b1e16388908633183431585d1036a31fc32690e506164c24273851485bb0b7418c4a8f88462a3a54dc6150c26309a547c60f12b64512535c4a925f50b7653582dc85832a3c16048a18a9a0b0216ec2dd0b122282026c04d10912a0620980ee86c30d841b48b2493eb0dac222836311a9057679b815c93db034c51648879536034c49542dd85ba0c6653582c88587223c4fa82c313690b7616e8a6b16220c6415a86250b0e18ec2498a81110e0d4c32d8885062e27ea443c88713d92a064f882c311150c5e540923885bb0b7415a8ae5062d1d5e04280a8862f2c4418b83198cb626aa18bc69927e60ad47b58587071e067c588854301263bf43ab8adf058627ec484837b0d3e032c4f78d87062e104c18c4adf8c162e745674757911a0b0c4f945478cb627f218cc5b909f603bc1f3809525420c6216ecadf163a161c16e8b110a86024c32d8885135627c44fd80d106a64de488a42dd856a3dac2c38b110a86024c1c78b210b0e150c0e582dd03260b0c4d989bb0c321a7c2a3837b135e170c70a85b9014633f216ec2b50c4a161c31d8493111a21fc44a86190a5244542a3837b0efa170c37e87570f1247d43ff856105ea0c2c28182dd11052c8615a8f6b0a86024c30589f313f61a7c5ce89ee910f0b0c4434b11912226dc16189f695d7196c4424adf963a150c30b8add8cb630b2567c891111a2254443869f11110aa64de81c113490496312860b024a0aa255cc00d1622085c6cd4aa591120d5c44545eb8bd621f2156c02104c60ab2543c2651871298e63e8c7894b7197479780fe81ef098418280f725d10f068f383c08dc7089c11581ad0dc5296628a91c892eb07042a342fd8c06181c17e496d896248c234fc3510d3e29ca4b5d06106e2115a4a4c53d11d125067318e6707362f6a498c54316520d5c5c64927a2c62fba433c3511a4117ae0e0887e85bb119c2f58fbb1f360b7230bc543167d170644a82c7137515f61a9835116d907de612808796be0a0c043860f210215f2043c2830afa24c45a68617033a13fc2e08b4d1e523bdc043911902da02d40fb8927064907de0a581f70c96219a30bc9410146185a4a0d1b71f2e326230bc4ff0b82021c88c816d016a185a498c2830afa13fc319854303960b4c4988643132a3162498c5b90af9249e7a38651014e052c27583ec821f0b4c08748f78be61b2a37fc24f16e9185e61180e1003a2b322cac59518d117ce012934a8afb0a0c3198543036615f412885f30c2e16ec7cb8a9c8c2f17dc543457d839606ca16fc57d05bd0a0e5af8282893f0c340fd428385063092236c46d0f390a0e1418633163d0a0e30b8283093e16344ba4617893e185c5f293d90cae2b3a30bc49f0506150c32b8a5b157207c411c85c3185a21ca24fc49f05061bfc30b88f7060e195c37d8a59037e2ed247bc49f0c2e25d414147338b8213dc1db841315bd1bfe24f89bd0c2f2d2c141449f850646ac24f861716622a940e0865714c6296230bcb311379127e24f86170dfe150c32b8c15050a024a37fc5cf0505)) (q (ReplayFast.packedGroup 6 0x103e2b98e850cce103c73c8efb0ade1932393c1551f1a3912207c6671d06062473f83f70742331c04f8095013a39d46ab8e1f079a1afc28e840e8ccf062473f83f70ae641a49cd846f1cf239f41c483a100d60f1c0118cc7013a027c04a920b1c3e39d46ab8dcd0d7e08cc02881750ccd15ce0c48e7f0e4e39ec1c991ff1cf10dc619c9065077a0dc4739858d0aa607e4720436f807e1afc1e283c91cfa0ce42b9836f089e365a35fd1ed1f6e39022b9c5731e5a154c720438383a639ea0e6c14d02a2381405a928e831b3a5c6e641898312176474241898142331c04d8d570056029470f818d03123a041c18e830d7e46cc0e6805d0803123c08c84710dc1073635f8e7b08020e0c74180a71cea08cc0508cc7009e026c6ab8065014a387c33781cd0ef605cc70246bf83123a041c18e83031a39e40538e750466026c6ab846f22420e2428a90250aae0cac2668e7d07fa0f2c1d78ff50e610e0e0c48e81031a029c73a82330b860284663804f0136355c0158065014a387c201817925a21a5c7d9838323662e2c05080a5091e11d483a4383998e387c97e848f0232365c74b845d08ea0e0c73d4189831a39e40538e7504660284663804f0136355c0158065014a387c1d1906d0cde0624741840302f21dea0c4c0a70142026c6ab80a51c3e063473c8cc700560e8c83681890cea1af4338867d1f66049c0278e7518ba0734702815102e62dec35f807500e606549688e7d1ce60f14107831508022ffc8a68e771cf60b9419f8f0a839b19c433e866f031a39e40538e7504660284663804f0136355c0158065014a387c0e694550ef639dc0ba8dcd017614641e58e7d09d645f47bb814d0d7e0ba4739451980ee01d4109814d22a239ca0e6c0a70142026c6ab80a51c3e063473c81890ce219f462e840107fa39ec73e833f23ca13ac1e292770a2a44247878d9708f2159457686ca831319dc37486710cfa3ecc73a8233198e013c7208f2d23da3e3c10b8d97079605340a882451cfa38140c480b525a24a3c2018e82831b029c73a82330142331c027809b1aae00ac03280a51c3e317428c8e7b08020634740839d20da19bc338867728aa1dec33e86e91cee05e40b981751d0638146e681cd1c823e3c10b927a839b02ec07e92ab0c620a74492912e831b146473d8401014e39d411980a1198e013c04d8d5700ca029470f8ad90d1219f40e6818c8dc33a5c6cb41cd809600ac2a98573039a083c03b90cd078a365c2278970831b0194663804f0ef61b84344867d005639d4720818d17152b660528e1f02f205cc0ba8e831c0a50f46e6457386e215cc1e292771b2d14660538e7504660284663809b1aae00ac03280a51c3e435c28c906908ea3a0c247840302f22e2a28cd0d708ba0cdc7878efb014e39d411980a1198e026c6ab802b00ca029470f8e81024e146485b8dcd15b20ff473e83d91df21fec2668e051f22160c5338d9695b305d45c545198142331c0528e1f1d02049c22e80a71cea08cc027809b1aae01947418519080605e482592db029a0544266848b1c092ae66638e7f0e4e0e8477d8e78952f387c663848f02322a367e78d969513187c186864e8bdf1cfc9634321882649e2120c2dd010e17ba10cc25b038245d40f88219235e1df412082b50dfa4e4c1904a058dc60c82501c90d1362032c44549db820e349a4e1c60504be0b943d0415d81962ecc0c7815c935b08b47ea44b9841a08240d684b892170ea408f8a9291df242c47749718aa60db24b7c4a51ec5242e4d982b9111923be16e89ca8ff713ac1dd432f865e0f2c14b87fb00e9233e2278c20919b09e4076838f020618e46f743138626229e55c8c9a90df007484a4833906621bc6598399196921be1cd839d1c7d20ce71d8caf074a38f23aec2a101a91a6e2658b0d1b4d0e0e83e83831d7a156c73c462f84720eea30bca6d149916063068ad88a7313f434d4467884212fc3118a7702de0d8c1c5851088a7032c0c78d4e884f109c5e6858915122f42224c1f112de3ef2223c2611a4620d2213c54301251096185864e880b2b7459f434797d24e441d2839919810d169328db486470b7416b8592838b071c0e28026857f0b744e142bb81fe229c07e427b8c123c14060921281e70aec0da861f18fe1bec3158ee9202a18042e881fb0b6e0bdc07981ad1fb20c8c2f3821d229e028c8208f6d03922ec494783bb008e256c78f84c109460afc16781011a822a3413d886e86470c8c15d8c7f01e6154c2e882f7036a187c37d862b1dd240540fd85e5068e0afc1678344868f40540fd8515014a3f9c4b84323857631fc07985530ba20bdc0da861f202a18ac30086fb03f60c8c6668347059e02945988fe722990d1e66681b50c3e31fc37d862b1dd240540fd834506420afa1a2c515014a2a5c26084a302064e32191c21d229e41045d8928f1e3e0afc16788ce81e70aec29885d105ee06d430f8c7f0df618ac0fd92a10b6e15540d2832304aa179415f82cf01461324542810301e6236a191c34b036a187c37d862b1dd24054281861103f63334202834506460b3a1a2ca4f1422275c51c834506f63b8c13e875d08cd0d164778a1085ef16dc050809f0bcd0aee1de8339068e0aec1df84df24890aee2db85550f3e07141de834500464d84329865109c6176410685db0c520efc41982bb012a) (ReplayFast.packedGroup 6 0x67c9cb914c88d739d472083411f9647b21fcc5530125074e1e280110316355c0c48e7f079239f41e68e7925ca02ec73d81ad177a387a0d6cd57198e062473f83f30712061c0e981ad0d761d0c8458e7907f2102c34783c507923814206d30d1cf90fe60c485231cfd074693b807507f2199a0c5c0bb1cf600441c481891cfe025404b8cc7035a0dc473c804503160d0402e802d1b2e113c4b8808503a1062e0c48e7f002202ec73d8095012e06b41b88e7907e60e2433786770cf21ba43a4840d08220f140c5440188ba11c41d98dcc8317025c70f80991cea062473f83f300aa0e241d78e770c963a140c58e7d0d56154c0d285891421062e119805521b6062c75743af85ea0c54a2a832710490dc604a8cc71cf60e24018805d0cde19e47d98749031239fc38d87bb08ba025c70f80991cea0fcc02a838924a239f44548e0500ce05cca2a8333a3e639dc14bc64b1d0906b670f8401198d02ee0088c5d08de2f841c74011831239fc62e8e830022145c74080b91cf602ec322838f0daa3c2205dc47308d6171205cc1891cfe3a0c28e8e1f012e355c04e8cc70056028c73a8389017239f40d680bb1d0a08cc7898e7f079a39e473a8235841e085c1098e411ce6012c96041ad817239f40c48e7f0a3a387c04b8d57013a331c0518e7507ea06b410782170426390473986a31e423a142c68233201a41243a341ad831239fc28e8e1f012e355c04e8cc707ea0e249fd87988173062473f851d1c3e028c73a80971aae027466383f507120ccc1e480b9186219fc33d86970e26469428283ae8173062473f83c90712083c10b82131c8239cc790858d2801004674180b91cf600446ab81ad1c3e027400b83b11cf9005e04e8cc70056005c0c48e7f07ea0e2490080bb814639d404e806500aa062473f83f518ba0f141e683c723b639e4739833923ee08b41de858d046a1b4c38f86d71f661a248f5834102fe37340258e0501760aea11ac33903f2406472041ad802e019402a81891cfe0fd41c48179035a2da47d086890e7e074c38f840b198e0f141e483cd013e39f473c8e75007e0dc20d6c017031239fc1fa8389053e331c04f8e75046208b473b8e7300be1d0c3a086970e5e19f40d68e7d06660f248d28297075e118470284cd1b9a0ba47bb41ad831239fc2d083c723da39040d68f21046a083c174856b00f10f1e1e283cd20ca0ce473c429f831239fc1fa838903a61d0c20841d38056015c0c38389031239fc34b8fb325fa41b424781191d02365c0598e9708ba1eec4678e78802f3a1400b8e75013e331c0518e1f0712062473f87b90e861cfc7d9876f25fa0a7c247811908ba1b8200bc06500aa062473f83f5071231741198b7f1faa1d0c3a0873f1c3e3ecc33e877b002e2cb404e8341030639dc7028cc7076237340158e7d017614641e283cd01fa4aac73c82a526e63c149094011817239ec74180111cfa025466381891cfe3a0c1c483c703a639e21e3c3f500620f1c90041d39cfa01ac04b8e1f013239d402a81891cfe0e240e989ad1ce5074e0228095031239fc0e983410d23087c9604341998e0d0472040118022074e33c874903a500460c48e7f07ea0e24008841083a70e240c48e7f07ea1042008c0971c3e02546638055031239fc1fa83890e861cfc34b81d316d21cc45968011091e38141be833f88ba4aaa0e9c0991cea31741188233045a39dc7428e730b42074c1de864723cd074e04a8cc703121a4473f40b9831239fc74183f5105e074c73e833f0172355c04a8099198e39d4119822d00be3a14739874320ca3ecc348c3df0d2102e674181891cfe0fd405c86850e92017a05cce83105e074c73e833f124a331c04f809d1cea387c119822d1d0a39cc83285a1078a3c5c8f6927709ee39046cb80b9035a2d4a492c1891cfe0fd41c4805f0e8622fe7d987aa8ad7054470241d3831239fc1fa83890ad61d0c3a08fb30e5e19f40e98e750132028c04f8d571c3e331c1e4927700564bf46cb906d091e3a0423a8e9683a7062473f8231046608b473b8e851ce6074c6ab840f25722fcc26684d1029a2cd470241d3812a331c74281891cfe074c348c6911cf115ae1c481891cfe102c1e483c71aae39e404c8e75046615aa417c1891cfe3a0c1fa800b1aae025404b805f198e013c70f81891cfe0fd41c4873f0e622cb4093848f1c0a4b7c7404731809e1d0c39f8fb316d2000c02e405f871206242088e7e8017062473f8e8307ea0e240058e1f013a331c015805f240219e41e687490adf39e45bf856b83a63a12207c1d31cf10ec6663802b031239fc1fa838907924802005c065031239fc74183f50712103c22e856b0e262da402780010016331c04f8e75204a39f41e48bed0762083c10b82130b1a39047908e728ad70e240c48e7f0e7e102c1e490251cf9103e741817900ca062473f83f50712103c3bd92db0e7e133420583c5079215aa207c82f071315bc0c48e7f081e3a041d28cc7013e39d41cc8e7b073e39e40e98e8504660fdc19b838908ba027470f8521012a355c03290b71b9a01440888175202e1c9c82583c90ccf365c2b9c1cd1cf915be0c48e7f081e3a041cf8e79073239ec77d856f03a619322b5cf191cf9103e2b981891cfe103c0e986450ad611742378ab922123a0c04f8095013a22fc73a8d571c3e1afc33d876f053d))) (q (q (ReplayFast.packedGroup 6 0x365c742803b007219fc3408fa90ec61af436284bd070a381421a814d25dd00e60028601031239fc62e8bf3216605340a8820f042638147398b9f01c9004e009809d1c3e00dc73d846f09023a040888dcc806f000c73c80951aae00dc0c48e7f079a11743dd871d0e5e19f40e8401388ba000c73c81891cfe331c0098e7b00620cb4148401388de12040894003831239fc00183f707e60e0c7424011990239ca001c45d000a062473f800300223a0423784711cf6373401791ff198e3c0c7868012805f47fc0028cc7020e365c05b88ce8023000c0028493005e331c008811302420a74546402f8926001430086070712062473f809f013a39d470f8521005e123419b838b0aae192c2e58e84805f00143008607053a02f424093e88023000c0028cc7002200246e64011831239fc0088e1f005a1a743a492c6805b11740098004802311740028389012e355c97e866f0d2a00446e680138d8a44cc7024011800a002614e80bd01f9000e22e80050c0a18043038389031239fc62e8e770006355c0048e1f013a028c6638e7504620044740801302fa06047028dcd090239ec01692fd0cde1c6c65c91a5065639f43fd827b078a11aa016c1212186365c13090b88027331c015806507121a2a008ce770012387c0518e750462000c6ab809d198e00ac032838908e237340c0868a801339dc00491ff198d00260bb80031aae019422e80050712062473f804f005600447408521024e0024836866f0cea1a543bd86bd046e0be4347902322a638140a68dcd05d642fa001c389031239fc04a8099012e331c73a8e1f062a05dc0088e810012000c0e6401188de100473d40098a42049c800906c800b062473f8011031a355c02f8e790026001462e83f707e60fc47428e7b1cfa11e423f83df23b900160c68d5701763a0401c8cc7012e387c09381891cfe1484847801308ba017c73c818d1aae025c70f8039198e00440c48e7f18ba00b40178d971c82001474280091cf60ecc6e6848308f605c2004c05f081d001600280090006004c22e80bb1d0200e4663818d1aae025c70f8127031239fc29080991cea00441c4823316fe4a343a18dcd0d2e12041be8e7a8027017c73c80bb1d0200e4663818d1aae025c70f8127031239fc29080991cea013c008838918ba023c73d83f3018a3a141198b7f03d2423c39f8dcd000600b401794550ef6040c6cb8e411cee05cc05982a51c0a0cec36584e9002503160c48e7f011e39ec1f9818d1aae02ec7408039198e025c70f80991cea00441c480c520da000c28c81cd809e51542f740c5831239fc0c68d5701763a0401c8cc7012e387c0938521013239d400886750d7a192c0628e76811f017c86b8e7880bf02ec7408039198e06346ab80971c3e049c0c48e7f0a42026473a80110712379433a86790d7a1d245bf8e8500be023c0cd83150a31063601c8cc701763a0400881891cfe074c73c818d0226048438a8d97214e39ea0c6c1d31cf207340c68e1f014639d401c8cc701763a041c481891cfe4bf48b8866f0cf2083c10b82130e261d247208e73206a3c84742858d0b421efc73e41d3839a063470f80a31cea00e4663838903a608d611a917083a70734008818d1c3e028c01c8cc701763a040c48e7f18ba044c0908d971d2e02cc241848108f60cec365846b1cf507360c68e1f014639d401c8cc70712062473f83c507920f3473e8e7906724b948fb858d039a3a141fb823303a64bf4337872d0b91074e01c8cc701763a0462e81130242365c02481d3016640820e6c3c50022062473f83c91cfa0f3473c92e527e2166c0e641d3809202cc15d41cd98ba190a0c6c039198e00ac05d8e8100220e240c48e7f0a4241b409386710cea19e433e86bd0e921a3c702818d1cf207341e283c9081907361c481891cfe49dc03a840b1b2e0fc42b9418d8072331c05d8e8100560e2483686790e9219c433e81891cfe148400883cd17e61c3493b8666815707346cb403981763a040088389031239fc04a809d1aae387c29080ab1cf20f3401c814d02aa05446cb8e05039a08fc73e84cd07e20fec95c4039812a355c0c48e7f015639e41e680391cf602ec740809d1c3e1484008838917e61a0434286bd0e92102c7cf808f1d0a4174088864509023732055c0391cf6004462e8337175100e604a8d57013a387c05d8e810022062473f8c5d007239e401f818d078a0f2473e833917fe4b948fb87fb099a38140a8817303a604dc05580b11a16373424180fe83a71ab43a4940a831b062473f83f3013a387c04a8d5701763a04008838912f61d0c3a086970e5e19f493b8d9703a200241be845d08be06320e8c0951aae027470f92771b2e01d40e8814d02a213340c5c23f1c0900e604e8e1f012a355c1c481891cfe0f3401b897b0e861d0434b87170cfa46b41ad803900ea373421a8d97029a3c0205dc011017639ec0c58d5703a611cc73c81891cfe0f3404f8e750712148c7428f9f0e8219f435f452380aa062473f83f3079a146404e8e1f013e39d403294550cf61afa28cc64b1ced11ce8ff81d38316355c0c48e7f017639ec0088389198e06b470f80a303a611ac23983f91cf111ce0df8e1f031239fc0158389065a11cc33f86850d2e1c5c3a487bb0b9a0d747cf86190abe444488a4473814639d4015879900ea083c109814d1ce6) (ReplayFast.packedGroup 6 0xc605e920a805b000c05c8e7b1d06062473f85171d0200140bf8183030a38146e68e77053a4492005c0091c3e02740098d5700063a0c016808d00160ec473d8017802e39f2016c1891cfe0e240018e8307ea004c6ab802d005e39e4002850908ba00c40288dcc805b1dcc3a284108013004c6ab81891cfe000c74183f5000a0e240c3851d02f200b473b80091b9a00bc73c80310a121dc43bb8fa90d8239140cb8d971f62123a018c0031d06117423080aa805f0f3453a8bf2805b000c7418179031239fc28e81870026355c002802d032e066418a8e75013e331c2479185017a03fc7408475053e39ea016c0031d06062473f8389293e1b02009c1891cfe000c74183f5000a025404c8097198e39d470f804f0a3a05e400780091cee0c5411881990d6e1dbc5968509067e3812007c1891cfe000c74180971c3e147404a8cc70712373424783850d761adc3608fb307fe1d246f2856f1cf5000e0028389031239fc001802d1c3e017c0078e790072331c01b8de5006219bc33886a50cfa004c702802f17e63ed401a8d56805f01546ab802d1c3e004c702814f1b2e010400280b7005e036a009c00f1cf20e240c48039006e331c6f2866f0e2600bc0028e7f01820514947801280ab003c73c8389031200b401c8037198e37943378713005e387c0028e7f02a2023c7028e7d0182051426692b8807300bc0168e1f000a02546ab803902a205547028d97244200fe01d8d088073003c73c81891cfe02546ab83cd07122fcc34287491f3e3a1432581891cfe02546ab800f1cf22fcc34086bd013e39d40178005000600b470f805f0c0a180462e8e77064e0c544a981950cba092c6e680ed127500be0078e79005a387c1c481891cfe05340178039013e025473a8d5722fe0f345f98f690d0a1d247cf8e850c9639dc193831516b500e60178e05029a003c73c8005000600b470f805f0712062473f8cc7006e379401890930cde3ed46ab86a5006b026473a83150a2a39dc2668829026e02c46e6402f829a003c73c8005000600b470f805f0c0a18043038389031239fc62e802f198e00dc0278de521263ecc6ab809906e202040418e75190247947398e7d07e22b9a017c14d001e39e40168e1f0712062473f809f012a39d46ab83cd17e6004434186850dd21d247cf8e850c96406c73b400f800a000c0168e1f00be0e240c48e7f001e331c04f8095007e39d46ab8065006a3a048348e7b00aa0fcc01c802f1f62365c0b48033002201cc33d83af0ef639dc1198296805f00b470f800f198e00fc04a8d57006a3a0401c809f1cea000c0028389031239fc02b882916563734702802f1ff60dba02bce751c3e39dc1938ffe807305340a881551c0a365c22792ee806b003c66380951aae027c73a8005000600b470f805f0712062473f8521006a05340a8808f1c0a39f4008922107e22fb416c82eb0002001c1a68e72806b015c0078cc7012a355c0028003005a387c02f81891cfe41743608749007200d419b83391cf639f41e4897a8073062473f8057005a387c002800300be417435c867d0a42003c66380951aae027c73a907300ea00e41e483391cf9017e0bb81751cee20a46e64035812a355c00286010c0e317401a80331c82365c05b8dc680af00b470f8003000a18143008c5d022219746e6400f805a387c00181891cfe017c6e6800f1d02015c055d0d71cf5023e0aa80aa80af117c1d9400f805a387c02f8dcd02ea015c0278005031239fc8348e7b07e606b404c80451cea02cc7d98ae71ce606e4047806b00ce39f470280c1001d023e02b802d1c3e41a473d81ad013239d4027805f1b9a05d40c48e7f07e601140598fb3011e0cca059c057000a062473f8341035e49fa047c057005a387c8348e7b035a026473a81891cfe0fcc027838928aa19bc1fc834080bf000c0028051817a03fa01bc02d00060014302860118ba1974247402d80060014302860118ba0274663802d1cf200dc32e8dcd0226041c6cb844f098500de0168e79014639d404b8d57013a331c00286010c0e0e240c48e7f18ba4bf433786cf006e0f141e48e7d06721fec1de8e050b1a00e43d481531b2e02dc02480270d9606e472081f91ce500e6002820f042e084c7208e73035e012c99a8204806f0e2411a402d814639d404b8d57013a331c00286010c0e0e240c48e7f18ba0f340168e05006e424c8b88153041e085c6cb8e41016e011c36590390656150c91d4037805a381404b8d57031239fc1e68065013a331c02780a31cea000c00286050c02181c1c48c5d0cba3734083817b1b2e2c4c28a80b71d0a192c73b8231006e083c10b82131c8239cc0d786cb1e3608141dc8b8e806f062473f83cd071201940278b131d0a0014300860518ba19746e6802b0e4a135c73d94471cf900b604b8d57031239fc1e680a31cea0274663800300221e6433d87130a2a22a4009c4cd00a1004600286050c02181c62e820f04260042001c005031239fc22e80031cf2004c01b8cc71bd219bc33a86790e361a5438986bd0e921eec73d846f09023a046e6802d0d8a39dc7028b97030203046cb80391c3e1dd426684eb00a34ae473e40398a42408c386814d251e39f201bc013000639e422e8389031239fc04f8095013a00dc73a8d571c3e39ec03283cd08de12047408dcd0a4201440ba87271626)) (q (ReplayFast.packedGroup 6 0x8d625786ea845b032c8714213895a1cdc1ab880a83f3176457b41f58832468457d41f391d607b66178a1083d30b2c7b541d18b12074452441d3850a28920e8c633136e0b4c2c18a451122184c4e78a090976332c3d786ed176620f448941cd9f6e24720dcc44b06d906be10092e7060e1bfc6a4816505e106b612988e68337183429885d10d4106665ee8cbc832f18342e88c7f248a43946fe83dd199a453c140417798fe2ec402e406f875a04cc6a785691f7a05dc37886eb0de61e3c7a486fd0d663bc426c879302b617b420e841f03e607d403785910806197a0cacd3b16f10636298801f06d64c3c579914d0501062e314860f1af206269f581ec830b42f49eb4183a326390c5fa417f860a0442001c003033d05ee6d286391b7105e616b8bba82eb2664189888a82e74ea4795417195ca18ac1848447006905b675281a482d701e41e141639d62299a0afc0d502d502ee47f80bb023222946ad40bf92f20c2c1308afd250e02fc4994155a68e29ca0a8cb39055a079a0a7c2a1010d04de20483d7238229ca09ad1931379049e2ec87fe82430a3c080411991e623fa089c55306920712088c2610db103be16e8b5e81bb14cc2aa40c592c62d5456d8fa517ad02ee46f92f510f502e669b895e80ff01fc540408d949e28e41bd8a1080f301e427b8bb5011902de3068526811b13dc922808c815726a44c781c113a1023604681e5015613dc2dc84e3076a1a9c46086428157104c05540b38bd6224a057d2af185a064459f40ab811a16e427b83ed0132179c2e980ab175607aa055c5b9011a13dc1f680990bce02bc32580aa8163283452240af89ee13b4907892c8157190c2fd82ec811f0b5c155408d811a0edc27b85b9015601e449b8643262a440c16482cf011e3162055c4eb09c502362dc84f7011a190a047d33d0cb22cfa046c5b90642104c03c84f70c1616e41f3807f0f7a183c9e6820680f316e427b864318c64efc03c85b909ee190c046821f06410236631912880f316e427b808d0c86318c042841300f102362dc8253010a08ac27b924525a501e62dc8227045603bc0fe921280ef0b745af89bf0dce275a03ac2dd131d01ce16e89c480c302540b6405f8a264bc202ed2550349015e2e1887280ab010405a816301b5014631c8346809f176401fc5b91ea500e632d8a24800b4dcc00240379f4633a201ac2510b760c241508fe709722c8a019c47b276500c65c48270805f07ac31391ee805b0e449f593c08057265499e4017967a47ba009c8b518be229c54a4011949e170415881351b4d003e01088ba801705140a3801b00464bb2004c151065d001678c84868007132c27e845880030014300800b1c3e00046ab8095198e00240a6800302322a5c6cb80410b2d000e0008d57012a331c0018e830016387c0c48e7f07120184a4f8678801300046ab80991cea025466380031d06002c70f8179031239fc1fa838900121aec35e8fb30f9e39cc0078de5193e017473c8e4100521a42007c0050002355c04a8cc7013239d40c48e7f00063a0c1fa800b1c3e05e400486bd0f9e39cc0dc800f017a046454b8d9704c20104102808101b500260008d57001e026473a809500063a0c0058e1f02f2062473f851d000a06640cb83151cee0a7454b400180063a0c0058e1f031239fc28e83f507120194008840b0e821cfc3a2867d0d7a00240cc8075000200ac5b48cc7013e39d412180788013004c6cb800b1c3e00240a68151031500460c48e7f079a004473c4013831239fc0018e830016387c28e83f5071200cc0aa802f1cf2004453a8074802300240c48e7f078a0f248fb8e7c8017000c7418005012e028c6ab8e750016365c00986a9002e083c10980111ce638140bf81b9040a054c057903c802f004c33f80971aae0274663802b0012062473f90b3186201dc73c8e7d078a47da009c00b1b2e025c6ab809d198e000c741800507121a5c7d992fd020e04846e68e81017a03fc018845d1cf602e48d280168017025c6ab809d198e00ac00480031d06001430086070712062473f8c5d016e1dd4702817f0016004c0d786cb0656073c0e485430aa6083c73c83cd21661c641ae4013812e355c032809d198e00ac0518e75031239fc0018e8307ea0e2472087ab0d16085c3388233045a19f47428e73186201dc1e38e7c8017028c73a80971aae02746638389031239fc02380491c8239e43d582171f9642ca004c003000a181c0c48e7f099a00240058e0509de190427b80131aae05440a98e1f1b2e028c73a802d008e0124720822b1cf2085c1e68996805b00142668009001638140098d5702a6365c001915f029a18143008c5d01b9004e0018005099a002c8af8e050012053404b8e1f029e365c05b9402801700240a681891cfe000c74183f5000a030459581431cee0bac13081851ce6002c6ab80950132025c6638e751c3e1f3c28e83150d7a2a5c0cd400b800a00240a680c102860bac7398069165639dc11b80031d0606140058cc7013a387c0aa803f1b2d002e0c48e7f00063a0c1fa838900561a2a004c1891cfe000c74180050712004c6ab80650012387c04e80a3198e39d4027802b0016145c05c8e811cf600b40188dcd006e4c747028011006a01cc73b87950cf500de45f86a8806b028c73a809d198e00141c48b2b0022057c3d481071b2d) (q (ReplayFast.packedGroup 6 0xde418a41679dfa053c15a8f611226273c50c80cb232a1bc43c18166836f0ccc8ca41678b0e16245228a4314e607ca083c00d1dfa053c15a8f61020e4f6c0b381b701a216244658b8903e60b6c0d78f44836f3d8451281678a7216142334107820e4f6c2c48efd029e07cc25b82b51ec214e41b682db142610240db85d90b0e059c76e81eb14520e2c74682138ab63b5a083c00d27b6041c77e814f01a210d40f984b7056a3d844e382590b120b6c7a241079dfa053c068843503e612dc15a83c508120d3c91887510eaa1ca437a83a71f7a16cc0f9834f029e12dc7b08aab0bb2161c4658edd03d6279c2ad8e8c801b053c305800d020e26bc4db85870b1226ec29c89b903e626c41b6852904262aac4da84f920b1041e9ed800d8c463d8400683150b0e0de2006cefd03e600340a78f6106720ebc08389b102f612c464783910689041e0f98623056a49244d789b7081212dc083836f01f90ebe19c809b03e6240c311814f1ec20e441c28393136212c40528d40872710849f4836f09190e462c38efa867307cc0a790f5136205ec2588db106a604162c489b8801b053c7b0809523fe02840f9809f1f62018c7db82df013a006c00f817b0b0e1e7407e800d06720e2c4c6821702090e267368e69072639c21c2d0c30b8e12221b7c0bd085a008c00d836f21e90e0e1798d1b05e10df62168ac686f33ce41c54315862a037a1b8c38d208a47f21b7c9510a9a25aa1aed1ff1f62116a1adc2590c361bdc3c4936f0512158420a80e706f1059e31185891ec2182c2158b5d0be60d0c85293eb069a19041ad80d504a21ecc3ce82e502cd0d6e884860b0b4a4fdc2ed91bc869b182c84493e501a90d069699136867f08ac01e86cc867b03b41bd84a5071e37bc83c8db4867336446ca839f1b250cce8cc923884ff09fc61583a3073a3a2a197c32f1dc23b741cb8d06865f0cbc76c839d19f50cbe1ca83a31a010cb646f8ae117ee2d8c5ab4327a6520c9a195c5bb04a248dc04b8a04864f2e1c049432194ba05cc269875e862b108428841058942389c6ec81051b3d0c4e48289c1139222b44e642f991a632cc1d18e3683230be4436889d0322228a17ccba114fa247a175c5db15110b7e8ff8fb121e90b667558c94838718c402f81c3011d0aee32d89e48557195c4f2428386a60dfa0d9c0930b12235c46d41af896e12c4512417b940603340688902820f34146fa810702f5053e61d831301ae124c0d9863b056a053c1588893035e2a94445888910fe14a423e877d0f0a1e1c3a986f5193a10dc9b788811ec20baa0d9c14f0562224c0d78aa5111621fc30886210c46189444a888d110214a420b8b4e835f30ec15888930b0e053c56782b11126035c2c38895029e22240f98a730f0a1cec1a8853910d606bc43e88910a3e31da06bcc3b01ae031c0a782b111260a0c9fe81b311120ac425f910b055643d40d7888f112e0efc1f580b3075a39ba141cc3b0562053c4448283111a07cc29c889111160c4c158889306a229cc8e1878507561d4c9049295111d0a0e1418c3a8367161c56741718cc205c206bc2b11126053c43f80d711162a9422087550dea06cc44c80770cb249ac7de8885037e02cc23688828367053c16c814f0562224c06b8aa5111611043a8878310fe43fc7a240d785760ac40a7888901ae0ad40d9888d1122195c44c93e709fa0be40d780b28367035c15a814f10fe0a0c44c82d70c2a06cc31a81bf24950a0e0a7888911220ac444981f30d3e0c4a06bc28301ae2232141c8911ed6322206bc2b11126053c16f85871132196406b88850cc20a0a16fc45d05622b3c44942bb857601dc0a782d98b0e01dc15a88890562224c44a85291526222c7b58ace85770aec44c814f11120b6406f82df035f0ac444981af0627161c44a42f990fe09dc8cc82b10a96224a16fc0df05621e9c435888910fe224c43e80b3271e01c46aa844f03e60d4446e42d9857622640a7887f05620b6405982770de21bac3c786fd05be221443e860b10fe0ac4449861f163a220412c82ed1106060c44b85f70afd0bb659880d485b30b64175c88505bf196c44842d9857622640a7887f0562224c16c888b154a3d1412d8259110603dc44042d989fa4f9215dc2b1029e196444281b303964b4c89b86990f4d053e4488aeb026721fc0a7886b279e226415d887d163a09d458d8881111e222c9fe889104b20b6443f8cdd130e220c17a813305bd0b6643f82b5177e12a40f942bba79e226430f82bb1106182c107814f060e3d3c973807904be1b6a15dc87f0562224c0e093cf1132187c12d8587112a14a496c87010f1a060c2e78896829f0ac444982bb0cda053c44c42bb8562224c15d80d5110621f444b821910fd0aee448865715be2262158c58918750aae155850711110aae2c488930b0e22540f983c506a229cc29c878510d61cec448840918ee21f40d7c87f055622347b58623067a07cc15a84f506a229cc448888f0f0a1e1c8e184090e761bd41d683d70cb6225c0368885035e1e743bf888285570f142ab845d159d05ae0b583bc801f006c00742a58a6e252214fd1ff19e5090e2118242852f29549b54121817a0482148c241156d086e316821a828f12640a342858c62255a13dc60715f9092e1468d228487008c3f9423f896229e211bc0d3083204cc42090e90ad1) (ReplayFast.packedGroup 6 0x54e44d8196825f29c44958a61110e353c551412d8c561834130936300f24ce41f49103175615340c24121853e02a2085cd2b0cae074a083c2531a5103b615183e901da094c3c840ed8b6e18ac30682a307d2479c3c88261107e089a075c5e5163103863068b010c562c9401386090356023c159847b2391033e0bd80b2819330b4059818f255d00c603180f8805f04740a74019841a089a006c00d029e0384018802f1dfa04bc58d80c9018e00640a7800d056a3d840f980cf139e27344e3818f0812141420d85250ef21d6c2c38f6313a5033e06782590a1e465451d86eb08361bdc2328f550a060bd497840cf81da26d44db818f1e5616740964031820e04bc8808019029e003401880ed024235dc06589b5019e054c0b140cf94ba26da018cf611dfa0034097814f003226a4065803113a200bc58d89c71aee03ac88089cd041e0ad418781f306a236c48ff811d030e0c7418f8d4f0216367c11882fb048900c622e815e805f0064097814f001a11747b080310206033c4d480cb005e057e2c289d303e60dc498d40cf9ec23bf4006845d025e00640188103029e03b40678d770196048418f8dd902be058e04b8d3482bf01c410b89af1b9616f40e541219aee032c6e0818f136d033e0a7898d0a1e267a018c019025e00c40a7800d08ba3d8483c886f1e721e5c067812101da372c0af898d0a1e12ca0afcf611dfa00340a7812f0032117483c803110de3ce43cb80cf024203b46e5815f1b82063c616415f863e025c69a82171bb1048677e8f611352031c01882b5001a053c097801908ba41e44378f390f2e033c05582770de21e0c4c789d11f6248a404b8d5500e2271c8ba850713a9033e063845d0b0a251c0f9838d270e033c4e3898f1652274a067c45d01da0cf49718d34803300c40a7800d08ba3d8448280ed0032031c83c886f019e1e5c6e592af0b0a059c48b40cf8062244c006814f1ec2241400c80c7120604bc58d80c91222106c2828464819300c479c812f0c1613d436484231d321cd44c8886080333bf401889031ec2241412c800d029e04bc88089110242033c064891301da18743eb87d508ba0ad4795832102e61d8419a866b1eaa0a2411d81a900323df40ee85570ab22332090c14f120a03b422e8120825f00c477e814f001a11747b080df02f6126c09789051206244c48680ed1e8235dc28188b125e104be0068efd029e126c018817b01be0ad47b0812f02be27244e7918f24362a640c787551382095c6c586b5063a4cdc116415f8a1e0f54512412f829e11744d480ed0243040c6bb4107801a11747b08102806300340a7803101c312940f940318b124f6c77e814f001a117415a8f6102c626bc01893b31162448c83c812105de05bc4ee921b142500c69ed810702c6057c09780310d3203820afca1b135e072c4cb81c11b9503864d7814f01c2417c5094031a7b6058c2c38a1d135e00c40a7800d08ba3d840af8a1301a2059e19e81f282bf182c27e869901b242240af4163a7b6059c1b693db0d32182c27e908902be3bf47b08637069a058a0b3c1071ec2003422e93db0206182c6f582db09fa480c74c90890bfe181c1e0905911a104be7b0800d08ba4f6c08181070042006c0118aff06ea0b6c6f540319ec24f6c4e389d10062273a083c00d029e03b47b089d127b6271c22e8b7700633d84006858713a61a7c0f9402f839635dc6ca80ed015500360068107005e00c492a8a328063053c00680311442041c017812f0cda28dc4d98f611396096430584770a5627842c78a2f04ea266c0e08758825f12c4213402f9dfa0ad400689b3029e00c451080d11ec2272c48791950de61d4c06f860b146212b4097843d082a00ba083cefd001a26cc0a7803114423d844e582b5020e2852097c2b501a246543798669095a063c6c5822f025e0c74387410784b2109c068834f09623d12018c03109fa3bf400689b31ec2272c12c82b50c16422451b93e5248a266c9ec8a32806300342138efd001a16245198f611396161c51a861b056a053c4d9890f0196465437887830dd609645398a1509f615142838a36801b003408385891dfa053c0b38f61062a49240bd82b50062161c0db8a291392289c8ca86f10dd61e0c0eb857b1331075e9248efd1ec227245138a290a521fdc3fa8623029e0ad4187820f04ea288c9b7835b0662107c0eb81d903e60d5412880190dd206bc1238d9e836f00c40a781671ec20c54924817b1dfa053c15a8f610c1607cc25883530b7227445df8f57147900c6018814f02ce3d8418a924902f636c40d781f280633bf40a781671ec2188c18a924902f60ad4305834b0b0e00c40fa836f067228a44e481b7144d0ce60a782b506720d9a1b7d0c30852436477d80fd1e5e0df21b3c9cd04b22d0c2568a3a8673430c15a8419025229a44e889c124ba4f241c1898f040227520fac905121a245448b82590c3614a492e890104ea07d448840318b0e3bf431191ff0696053c0b38f61062a49240bd82b5023a061c18e8efb070a123401886070852243448882ef0252241a018c385091a1054303842905de00c437986b30ea610fc5118f6713bd0c56311860b01be0c54210857506ce0ccc2b2932082cf053c0b38339096e07ca19cc5870b12188c7b083330c46053c19c817b06da0b6c6d84339866643d477d83928667))))) (q (q (q (ReplayFast.packedGroup 6 0x16d44b280ad0b6a005c3028421000e068478c85a5003e4ada056c017000e181498784210342007c0728bc7004716d44b240078b6a42a400b826304ca16d4003802700460cdc0728605174e169432a826105ba1b7c12180e3033e02ec04780ac81cb18c421084bf11c23daa071c01704c609940038023174e2a440f487bc815b16d405685dd1fe102b62da860f1e62176c225822b012a20ca011c01704c609942da8007004e195454882610c0a0b74210860f19be47ec9ac84bf0dbe02ec0118063015a038c10d858a81c70a741478986815b067c16b808f0b160e1c2174045865a259a011c26117de099413180270c0a11bc5c08ea90c623042003c0170046001c02240558b26046c0d9404584c6073a011c01704c6099436181ce802f005c25f8022802f005c8e9853d0a6214fc2da90f500aa03ec8558027008a4c9202ac2a523a5008e3f78a8323a5005e8e987ef002e12fc5414017815a18c48e9853f0a7a005c01180550a621fbc2da82dd0842183c47b81e71a1600a4024803b008203642ba822901ca167c2d180e11ed617941528fdb175e067c9f980e31bee384470c8ca51c2e38347098e1d02fa08ec1d183fd0d15038e13c80e303e6234c1d282f881c7329c65b8cb1194232ac0d183fd1efd038636f819f05ae023c7148e2d1a8e0f2c50f40238842183c68580d9004502b600b863123a614c405640bb97ae06cc56d8b5517be114c4b140ad8842183c47b8d0b00821e7200bd1d30a7e1fbc31880fb002e0c240f382b280ab16d4210860f21ce080405a80550d9608a2011c5b51e721b2c4a780da802f03ec13280230842183c3188017097e3c2c90a40178036008c210860f0c6202b416b8a870ace005a05cc8b51b0502b607d8265004218c40bc408f91f2236203dc9b71f72279200cc5131402407a009c0e30c5603ac003801325ca0064289901f26c6280200cc00701c6160c2a980190246199428089f50e99006607180070aa60694009834b0c1a0b7400c85890a9a2c043618ba3040e2eac03d8309237a22d4076407b800e038c02dc553034a162481d401981c6001c009860d014602642a68b010d8633ac6108c1e8027215c8fb8f5c800f038c2c1805b000e004c00c88570259006603d91f50bb603ac071807b01e6044c9b0851323ea160c02d80070b120064009860d0a9e2c040708043007a011c66d8ceb08ba09e487a819f1fbe0c3c0478b73178604ac5318231015a060493a408f836628441808bc880f70064009858300b6001c07580e30b6e18ac306924500f6179c2a7864b050a1404210906f141501ee18480190616491407180eb0b06016c0038589002618ac30682dd013e028c12980991eda1e7c82080bb22e6140421086cb05ae164c45780b880331624071858300b6001c009862b01d6043480f812d0032098418580d5169a023a00cc0eb0c56043480f80e30b06016c0038013025a0efc0898019208204a403d80a3013244dc60f407b81d618ac086901f01c6160c02d8007002604b41df81130a9e04cc04a807b01c20c24083413380263edc2db858300b6001c2f380eb19b6067408340198b6e094c5908081003104b6298889b0f42333410e8194821b162400980eb1f6e160c02d8007021a2b9416e85931a3d04a6210935901b22ee2089c5331701043614988c505ad004e07180eb0b06016c00382810b6e15542c4810d00260c243158bcf0a660ef430281a502f20b7407d8f7b022504864578a1e822728442c98a1f012a22ba009c62b179e0a0410685b70aaa14cc1de86050b1206942c1805b23ea4d84159808f0bb611c407d8035118a284442480f90076025416f8012821b1814315830b03860acc04792a9267e11b43ae405b83ce45745e7400781c603ac0038bab00b617648fa40bb829648240a1405b81d6028431582dd00b603ec7bd85d90c9a11c450381f280b7038c07580070c56016c184908d055d016e63f80a5013602842db862b0c1a0b74303860504ca15542c485d925aa193c9e9814b051641bc1df834902261b2c0b48d37023621c405d4007814a026c05380a10b0616dc315860d05ba09e48b5810b03f614c444d88570336174425a828b20de306c2c48001041e07b42178ec517c608cc12486e51f661b1c0ed81df000e00dc086805a8217250c3158d291642071c106826106164d8c8818581056650f456940eb8b0616dc315860d1df60e2c17e8025003e14cc852855504c2072408585d901d6169441f410b8b060e2c012801f0b6e3bec29985550392048c315860d214a098412981e70046038c17e8ccd041a4d9404a80970102050c8b985010c564294215801f1df6042c8908b10821718ac328828b20de053c2cb811a81c7160c2db841301c63bec1c59109004a007c29983e90aaa02140e440e381c6026404b810b06120c92085c41301c618342c483e5012a041e1918d1e81c7495407140ed948228b44f58129137d038e2c484130c56183416e8153025a03b41b2854d06c2300c071891b148228b44f58237137d038e16e862b082616240a9812d03da03b41b483650c1a153458080e306c2300c0a2932d02be154c083820926720d2c0908187013a042c8e4846908f604cc586817502f60d14491410b82a616240f680ed06ca0b74085895482c70e646a0415f84aa027c0518b6b26fd03b620985b701d9) (ReplayFast.packedGroup 6 0xd3c3e340ad801a124c305806510121f3402c80e5109e12fc422882d0dba0344075881f01ee2054056815d10763bd43f140ad80d6019405640eba1d61ff2072c7cd00b2202403380e5108a03cc40f87fd0e0a1acc11680ea81e720243e6805901ca211407b88150a1e03ae3f186dd215103968c7921b0eaa207c37a80f727de2052071c05f10ba2154072885108360034249806700d6136c4db876d0e0e1ff44f280f7102e187c973850301c503960068493097e26dc51287d101a2216a071c5f90fa102b6204834f08824ebc1e840ab82ba204a02fc06700ca02b402f880d01c6208c3fe87050d6602ac3f488310dba259442640ab901a038c41187fd0e061e3c055886321da17dc43440ab8c1a02aa071c3070d1a24a442980e30fd204fc53d886505e2193c0ce85a11ac1038e406806700ca1b744b2884d01a64d44418405f8fda1b74305921d01c62c744b287db0fbe1f0402f87dd27de3d6c3fe405f8c3e0c1c973805f0a063d043f040e381c613d482740e380ce0194072815b01c61ac2072c0cb01a61f2a071c74f0dde0034249806700ca056c35786fd0ffa038c8ca82710be210f458e881081c70ad402c8cdd0f8902b6033806510ba26dc05687e5163a205c5c187d0815b182c055c6dd243901d642b81fb092a0c32039c98b1256045c4a640458dbe011202cc1f300b201cc15c8077056a3bf424980750b0e16244dd89b90a5202b44778f6b1362242c05540ad8b0e26ec0f9869f01574f6c4d7405980e60ae44818077015616244dc8073057201dc15a8587137607cc77e849300ea14a402c89af0d3e242c4778f6b136101660f980730572016427d89b1047e177a055c073057201dc0828073057201dc15a8587137602ac4de81f3120601d411f89b11ed626cc34f91ab135d02ae218807680eb01cc15c89b680e70b7403b80730b0e274a039c07301d614a42a180ad00ee0394071807501960b7415a89c11712273c7b589cb0d3e22cc4e389cd04ea02ac2bc40eb80ee0b742c489d081cb01dc0568073035e038c03a80cb029a0b744e089c9139e0c4c2c489d10a520d4c11f890b0a1a27544e387330155038e05680c3057d01d603a805901870ad466e407585ba0ad402c89051382273c33980ad00b201dc15a8efd09260b7403a80c3138e16244e880ab0a5215e408f83a911d5030e336925513aa08644e840ad85ba26a202cc2dd0579009e0568007000a127c00bc60f000e02b40028189018616d42838965077637ec00b818d0b15005e3078007015a00140c485b512ca141c1dd908700b202b430785b50a0e259400b80050c52001c21083bb004e37ec07184210c1e192c39080bd0315038e12790e5039e088c04d8ccc80b3030c003835e800b02b428380ad0b6a42a405681a7000e001424a855d0fd500163078629084202b45b38f05000a13d4929845515a1001605682010b6a18a410585a70c96122c002805881b31d9411240c3897e3bf40068007059902b60038041097e00349a64041800e10843148041184a183c16980ac80831a6402040b585a6012a020c00705a6010431484210c1e02b666e9493009716ec0254041800e0b540cf80ad218603648d585bb0186259405a83bf0082018c08d40d98036030e2dd8965028902de2dd9324815b183c9298007173a023c0cf82d505920efc5e58e2c80970944591923680873f74115404185aa0b240cf8c250232023c716402585920b3c0904017804a16d429f81ff0b51003e4578296800f02b405b8041001e005c00386310842183c8e98f050186036400d804b008e256c42f804321ea4d6432080e302fe052412886e3241a1d2a071c2d7200e11c48eb40d98842183c020863120b602da061c01719fd02de2dd8bef015a005c210860f0ac6001c31884210c1e1094a4940ad8082003c2c5407d8c62183c2d591d2809325045ed83a11915010600b80070c62183c2df91d30a6a14cc02480d9015a03ec14a8f7b17720b0403e8041159a31c4088407d802e474c06c85bf015a03ec361853317720b040248f7b052a14d4003863119be044403e8acc815b005c8e9852f015a112c09140ad802e108405b91d301b202b40248535001e001c31880c319be0b5c0f387b302fe0832056c01723a602b429740d9802e33ba056c44d0245012600b91d30a6614d421080b7001e001c31882dd0c1e131c07d812309f613f427a81e1155e1b0c0e2804900820cac0704049802e474c29a8421016e14cc3078631098e03ec55781cd038a1b0c2df807d009900ee497808f085d003e007803b097e005c21080b70e99003e9f2803b097e005c00386310842183c32084fd09ea11447b591d30676012429d800f03c625aa024c54119ae249a007c6311e12159c67a800f1ef6044201dc4bf002e001c3188421234629dc87a8e990c823dac8e9886f03622c4469280490702159c01d8cf4809318c405b81e711d200ee7ed8110802f004c13180070842005c0e7885f0c82008e1318261041a094c3a5401784c2001c13185bb1a49001e011801704ca16d400390a901b5008e00385b50c1e01240238041004613ec2f183ee8047001c00b80470b6a18140208023045600ec25f8f6b051e0a3414581f71e32176c2d2403b800e011c06c86df05ba005c13080490b6a0104011822b00761e7416b819f011e17945e080ba800f)) (q (ReplayFast.packedGroup 6 0x183487a84bf0066061c04b80a500ee0b4c45780450a9e3c14820826b15a900ce01690f5097e004c12a8d0e805b00cc2ec8001006616dc4a1804d00be095400885830c1a0c24016864b0b12343c04b831d020601dc08a84c9166501ce2098f2680bf227c008c5b70002250c019804d0b0617f4308861f0c52310c1c781bf0022284409f805589923442026c00b0cc622f2019c0010b6e250c019830709e500462538010806716dc02f8c430b12013402a8af70bfe42a482080db0065017e03f8055809a162400085b7128642a43068629084208e44a288b7228a01ba026d2d50b12160c00085b7128642a400d801f00aa251412a823901fa0b4c03b8921116e0e2c2a79369009a06940638073019a29045288a1f00be27aa03fc5fd15ed01be0d280e480ab4b5400e801b04d616242db91df15aa145402a864c802303bc00840558bfe00ce2648456802334ac53282aa8003000400883651a3900460008f5d0f2231fc2988c431fae256c1dd84fb00fd00062c48c7f0a6201540008c4305922ec42b880330021000602a8f5d0f22174463f85310c1a000431481fb002648b4186836904064cca000c0550ba216247ae87910b0631fc18c92a12502004477482c9059e128c08382f70002339c7668ec3150a08f202acf5d18fe2cc4037828100aa0954666406f98fe2ec4093857100234a0463f853100222cc4037914d188501be2c492811eba00445988c7f0b0616dc3068c8d00aa33345d69285174501561ec93ab0409004618c85d10b120b3c63f85831dd20b240008f5d2542004452784a3015900462c48177094631fc2c183191dd23d7495085d10c662adc16780011d863b342ad801080673d743c885830ba231fc29885b70c1a18a40fd8013245a193420985cf0716332447382cf05ca028c04f8ad5265a190c037803307ba015209fcfb723fe155209cd1271069002e98a8307125203540a2873d0015049e12a8b3110ae239c8a68d1280df1834395405f80be01ba08dc11b113104667058e09072e328a065c069021d00e64da80cb007225840938139222a1e1c37a811905864f144e640cb8072258409391150f0e1bd416e82771f72278c447889b01aa032c488413980722672099c61f0c1651c2093c587147d048630c8974823f070449f41198b0e00e44b08119136a28fc4e691150f0e1bd45c2888e8233142c52c40b796e218e441940398072150c04040a981f2029e31c85928103020412984130eae021409c803d07b5020612985bb012e104c47391ab045617cc52f82a2807300e42c38119145e28ec50b869f147d012e04a833e8073012c01393e50a02009c0e685bb0a86161c1298665010233348ae85f30152010c1138f970a82067405f8038809716ec30f8543024e029c04d80b7044e04840258f970072047c0da4121824e04642a1836d0b76161c090809b016e0294053861f0c16487c5ba803922ba047c01185f304f6335a094d4931a320832093c0270a2a049a090c0a1071e14542618d110ffd047e18585bb014a4f940538501013608ac9698341161d012e30f860b001a094487081290ce648dc0258501014a110c6669492807300e408f85871866196c5ca411f823e04844db411f8232047c1a9861f025a124c18b412d801a450a095c63919b904a631c800c82331ec408c80928243196c562411f91e2231a08cc58917ad01a60348034822f4b4c0a241138eba0b8a088c61f055a16c2086c30905960542085cc0d06220854726410787b23562069ca39123628b406990ef22262c0c9888754820b18ac30f835e81f727b44df40f7810e5022079ca411492141451c40eb957a293a073ca390cae28c2072c91b134e287c5e58a5115ea27aa071c059029d00e601c8b7c8173037c0cf808f017103364de8ae112722bc455d8af914c102b667b8ec280bf017c32b87f88157137c271406b8f2205aa034c2a1060a16dc88d82511fce029404b85e70f3a160c3688553021605c2033c5051dce106c30c837b093a118a032d10309c24d8a02fc05f0fe2196c3fc405f80be038c03487d301c6017c0348859101a1b74055884d00ca063c056406580be038c0348859101a02ac42686dd00ce01940358853083614140ac80ada1521fa2055c0d1095a216a035c05901c6017c03488590dba2034032860f2152005c3f4815d08a62064171882280d302b43e180cd01ca1b7402c806b00ce03ac26c850309b617c42f485ed082a3b9c006806500d2130c85491c901561f82034c503001a182c0358069097e188c973902b23924bc440e85c310220bd43fe84cf0e061be43c782870b32039c42584910baa06241c540eb801a182c033806b00ca1d9c3b4876d0eb61ce435a8707045a1ff407582e101ee03cc25f87df103a20ac23b883908120f4a07bc06b083614140b9896f101e03dc40d40eb81f6003441580eb097e109a07dc00d0c1601ac03280eb01e612fc3ef881d08ee20e420483d106a2161442340f3908642a43f040eb801a01ac22e8173098603ac85487da81d703dc85487dc81cb0034033887f100a12fc4038801083614147e487670eb625bc2c382e0819b1b74006849310b6039443f80cd0fb203ac40184ff209d03ae006849300d6019c997834f10010396035806721be1db438387670e9e0034249932f10b6182c60280d30ffa1f143e084770f92) (q (ReplayFast.packedGroup 6 0x16240348587001a017489080a5012602740a78059014e187c006860b20aa0db495e84bf088a04344554069829e027402c87ff001a4bc418e85d90b0e182c2c488eb1e6201cc261836d00d2164a039c4bf08960e3c2c9405d81460172034c00d026611bc1c591c927d5017e606810b1826357a02ec0a5199900b60bd82b0802300440128068802301a40098011005a014e2ec8238805b01a4008805d00e64954029802d0c1a019c793863300be0ad40f68657136e074c489405f80d2004402e807324aa014c016860d00ce3c9c319805f00ee037c34d4073800201a2008c06900e6014c30680110a02467a008c01100d1017666e80690c1a044c7e8402d80d2000431386290c2201a402984a7005a195c4db807f13ca139c5328085037e0172042ca25094e18d469c87ad12d225f45db897e80ff01a40168657144a014c2db8629094e18443008cdd117a0ad44a1863506962c12034c06901ed01ee616807a80d7045c5f540698cc22bba033cad70785014e3198053162e01ac289805325aa021c193806b00fe144c02992d5010e2cbc12680670cae30b4034407f80e601fc36f81bf00d6144c0338053010a174c2538657136e279454d824114c90216029807300fe1b7c0df806b0a26019c96a8087165e0b4432b806980d226da03fc06b00e6144c253863319da037c262805f18a501ce319806f84aa06743d291bc80d747240438053281101a659b8b5113c9019e18389290c6604144c3864f05a60a8488d8261106e04e40fe900a80ab18a490491730032488489e8c4c80a7183402a80530aa24872029c05300be014c3198b0d00aa06fc32b89b7144a0b1c13b91cb0f6d017e32b89b710ea289202ac60d19b20692029c4f502460042027c61912b1011e4c28c4d05ce45ca022c5e5009d010e2c480251a2900fe612803a807b094c2f34033800e300c2804025804a00cc2c4810e806700cc30688b9049a0094183805310ae0112019c0250b7e18340198027007a49545a68a9d007e3d742e881890c5d00f601980270c1a438412885bf0a0208e489580850086162481380ca8067162406583070b0600f42df90a90b120094019804700ee0b4c0e684c9071e2a1405d40478b0600f430690e10b7e42a42c48a4f01960bd401281d1008e01540df8f971eba0eac0529237056a031451c80671481015604d879c807b00f40198054807b18348708501082618348708501169609442df85e70b12032c18386470079015692a85830b1200c2029c60d117209342c18589006600c2023c25119c901162c480b5007f08347cb8ba2807b04a48954033804a195c0e8402580d2004e2c4803d002618ac00180010b6e18342c180470412014c019854f0aa645748208f6d0c121c242198045007e176c04c864d0b5a0a8c01240458002104c1de8024807f004c02980332082160c8ae87090aa616dc02a838f0bce309402240338026160c02980550c560e3c306803323924b5452c85d900b6153430484dd248900ce009858300aa0e3c0198413007e016e07c81f2807f004c019860d07ca16dc00980030946014c02a803308260004023820900b600fc16e8cdb1812061c02f8945233a2aa4097405f8c1a336202dc5b7002618ac000860d0bb6179404c864d006614543859279054616b46864055a3fe025400080470412004c00184a30b6e028404f80550a66153c1518c09034a2a9c50840558b6e04fa029c5b70c0a04fc0098583071e014c2a981f30c560b746888a070516193a029c0130c0a310c1b08032809b2aa41ac40478026000430680d505c601ac9b1851500f2009201ec00300261312012c003004a1624260803320823edc612803c808b3444508403d913244dc07f82d700a500ee16482d7017100ce00185890b060694018c1f3145a28e450f8b41011a125a012c0030c1a18a40098429130a2a7c8b98b2b061a31340a085330b123c2c54540038b6e000c012836301b9009601680310842004c2c180030b1200048d5879f00220e2c01285110b120b242db844f0aaa2f3c450938701c1009601885830716004c01683930062004c00882cf0592000461291ab005a000c3cf8899004a00cc34980fd0ca2006c05e830d15aa0354044854d01c100ce08d80a516820422012c095014247fc01240038b0600440188013184a1084016860d1e0a4104022910d1eda490487a9359071612fc00182c905aa00ea018c0330b1200b400885b70b060e3c023804d151e07e42f38d1f007a00742648030807b072401e8054809b16dc2c180112356011c2c481a50aaa132430180910592115c16b87e6808f00448d5805a806700b42db85db0c9a259428a402da356189c0088629071e00043158c250c3e17fc3cf802d09ea13c43cd91230c9207ac16782c9149202346ee827d087100b600080110f3e189c314862b0c3e0e3c16782c9184a2f2c0468ebe802300441b580010c1a160c2c4854d191a00b42ff86070842108c9be8209037a29640f5402d8b1200442a68583191a05b444c91ff005a3bec1b1836b0c1a491422580330c562352019c2d300a6040c3148392805b302c008c5b7215200042c1801110f23a642c484c8802316dc8548001128601340088945005a01cc019938f084200044a2860d0b1201bc022c047228900ce00089450b6e250c026802d002601cc21080112152) (ReplayFast.packedGroup 6 0x1bec02d83090b0e01b40e5802b00b20b4c26481151cb901b602d8587002d016e2c38d14807f174c11c8587019613fc2dc90ad007d015e97381050c9d010632d817c804b0aec0c44005802e16ec0128057000a0244021804116360a5c5f785bb12ca00441d680170d3202140df806d04ae2c1c8a493550efa04ec7a48ab31dce0b12002c00500af16ec0128bef00b6009400b81bf01ca0c2c03b8091008602140458017052e4d6c02b808702e213540bf408b807616ec04382530a0210a406c407780ea121202dc0b900b501b608b82f280b7005c01f402584a6016c10081ef0b76104c0af802480b7005c14b81f30402010c042835100da024417282e903de01dc2dd808b012a03944b280ab06da00ec8b984c1013603e402d408b802e16ec11581bf22921df43c593df0b8634cc8a487850ea64d544b293d326b64c5c584817080db08040488043010a14ac0f981ef002e16ec008829723160d44051878d00da1e0404540a38a560eb48c5835106ed01de051804300ed025e5ec83ad052d01de04285bb002e029466685e70122170c04b8077037e19940cf40778b7608844394057a6aa062c584935a804b02442dd80430bce015c0424017802e07cc01280850b7630ec03b84cb161a034c05e80bb01be05d40b7827306a606fc6d8879d07c60db205ec01700ee30ec0f98025010a09440ac80b9002202f40ba817d02de05dc13980d1276a06fc076926d0121005e1268025002e14548eb858a8117022c1154085810a293203fc08500fd00c60428030819b021406640fb810a03ea079c08501e503b604280ec811f0214047418f810a185a0c6c0851681062e0428cac831302145a44187810a2a520c2c08515c10606042891a82ff02144c0417d810a29220bdc08516ad05e604289ea82ef021450f4175810a26fa0b9c08513fd05c6042897682df0214516416d80e207cc1a88136825718ac18593610df60984177804301ca42f4032812b028905ae13080da82d309ac06d41678a02034a041c0831615058e31488570b9e2cc4085415f837e2d820aec41b1e6618647a1415b80163f9a0acc5bb0211054e0ac8cbe819f072c07180df0332033c9344151964e058c63a414d829a05440a9821102b3398c1ce8e6882a73a6c1ce8b6e82a305341d1839716de0844736414d829a052c1088cd5072a334a0a6ccbf042233420a5ccc1072a33120a4c3890292399c1ca8e6a82930e641cf8e62828f00540a7406786a20f3a030c06100cd00ce030803280ab018402a404780c2011a0a0c06115ad04fe0308cec81b3018406c413980c2146a097c0611e6104ae0308b3a8253018452d412780c24a92091c06111ed046e030828482270184a49410f80c2335a085c0610afd0426030921c820f0184507410580c2051a081c06120dd03fe03088e281fb018414c40f980c20c0a07bc061211103c60308eb081df018498440e980c241c2072c06121c10386030932c81bb018485240db80c2182202cc29100b1035e70d8df709a2385a069c0610c85032e030907a818f007400f8540818b018431888e10c11030e2e8864c8173018465d4099936e12a421d403980c24202008c011013216244b980390131004604c8589002200e45c94099802202645c886571731026632d865918690016002848480b3016444c40118022026205ac5c30891026652080390b1228f2030c0c3010a026405c863f0c1a182c307863d1f6e0254030822b116a031c05a40c3813a026625580992536312a04cc0990172183430780cb0186034c6308c6706da3fcc19b90b7078a313c5f38a5f18aa314c0628c5a81a7035c04c40c3819607cc1d080d3008a030a06bc60b0c1e11bc26040d3813202e431e85e70d0e31aa065c0d303e61834307836d2532032a069c0d3253631a2069c60f03e60e6c94c804518d5032e2ca83a3073a319204cc5f526a60262063c60f01bd031610b89da813302e431e85e70ba60262061c60d0c16183c05ec08504cd02ee04288b48173095405c8c630c160b3c164860d039600ac62c40b985ba318c051860d0396182c16b940518ae02b659f80ad016502d699e8c50815b064c61640998c1a182c2c54093811a024400684930126016406b4093811a28ac2a18093012200342498353123226f407482a713d206fc23682a881230214528408d8a8e291a043c2530b762a8201dc03b010b0044612406b8bfa1804035407f8a5214b4624403b8076187c4df406b9042191c413404f81860b2201dc03b0c3e28b201dc04f0c3e189c527806b0c5618a430885ff007601cc02189d704b2292451c89a714a200c40f689eb082e14b412e88b3242e0eac520850326e101ce02180008077013c021800101aa00ec18381048077187c01d404f809e187c526404f8c3e01cc03b82590c3e189c527852900d618ac31486110bea292451c8a2d082e01fc06989eb009e469c375835704de287c65d8a6c80ff187c51686291472292412c806b0bea01fc50f8477116a43c203fc61f0c4e293c2948611156101ce30f862b13ad01ae30f86290945002e02e806b0016183c1838069130e01cc9be824d02260b4a039c3072066261a005c027001501ae034830700ba01cc005898519ba01fc280812300d611b203fc07300ba2d340054073860e01cc31592d501e220d42b6824a80e72c7c034c00d0256)))) (q (q (ReplayFast.packedGroup 6 0x660e58031106500560078007000a004c31591f525aa19341858015002f13d428a40158aee005c00a8092802f037c0cf88f511ca362a00ac62b05ba00b2007c00f002a00fc1c5842b000a004c00f8efb000e041c315858b0a1618ec902819f00c603f4017400f804600fc3158007000a004c00a838b068610ac0b580ff22e6037400f8efb05ba448423a864d23924d842ec828b001e46ac6798c93028d00560118007000a004c315803f003200440299103004e005c8d5803308e20054325858b007e18e40924015800a18ac003820900260b7496a80370c72072c14f806d033e005405989888067005c8d58027000a18ac003803f0026008c00c8053220608240f9803523ea00dc31d803303960a7c14985e507c2022c2464037a5aa345201ac0050026005c01f802303e617642c58033800a004c16e8b1d03960a7c0cf80b7006303241a34017800a00fc00380130c56008c00c8053220600440f982dd0a021084018864f0b86176400b8033097e03147b54033812202144338060802f1814063807d002d00c601180190a02009c002803f000e004c315805322061904184864b116e00c4302838100fa43d425f8d1480630c2400380050026082416e91d304ae0a2c7b58091010a03349ec804c804f008c00c81f30c564d8401380310a0210840818a0a806347248d58d150c5619342ec91c9000a004c16e81cb053e067c05b80cf01920142013d3610c5619342ec91c9004600640f98007000a004c16e803f0c061814063934121f20a4c00791ab17fa03a467980a6801f140404481b9097e003a00cc62b00ca0062011c03f2212008c4c2851327a6139417f811a804700fc8848007000a004c1df83c3008a0f7400f801783e60b742c580630151001e002862b05ba00fc2d785d111360a8406181bb01ee4fc426f810b11ce011404f8d1503e61c4405440058b76034c00281ad000a008c44d801701864fd416e81b50ba2010c2dd803f000e009c266896504a6137401e8921014a026c1c781f306da03d40df915d0b164b4c0918c0f0062252c49a898312620dfa018c36d03e60b740188639052609fc08e832f0aee21dc09e82128063046401b842f0f462572013c007000a005c28a80c2800f008c00285bb10ae001a011c0050002121459881ad00e9005e315806b0001001602185bb007e008c300862b0c5200ec30f8001000a03ac0488017010a01fc17789650262004402780e7030205f40ba80f3011e3f240ae81570ece09b43da402380860204011800101ca010c2dd80270a0200c401980350c9e261407186510bb61384177804b04d204041668146806b008c00080e5004e140402185bb007e0014129804b03e6011c1b6807304a6039402185bb007e176404d864d22f608ac26e82e50be6043a019c0230002067c018c30702b5009e01180010b76009c4b2937d04a6008c03385bb12ca009c0fc85e70086039402581f3007e0e3c071805d0372450a011c043004600c2003c00702cd008e09580350256010c2dd803f000e4f9401180810266140401992cd27a6476c02a4035829e07cc01f82dd006a0e3c05184b7033e4fcc03b8a0d06f601a2051c19f148a4fcc51884a506f601de71586391c7901b64de806d00ee3062016c0a30cb6264c4d5802d13b1028e4db89e5005a267a03bcb5911f635f461e406d811a053ca46825b005a26648c4899e80c3061c0bd802d03090096012804d005a4d5202dca271e4648c44764047871e0e2c8848343008d014e0a28eed018202aa000c00100c2014c02d806c80d3196c4f9406180a6000430f803f025a01dc03084690535018600080530c3e162403085bb04a6020403a811301b10186000861f00a604b4051803f03e6162431c806901c602b4666859300c6007400d8060815b072c07180a5014210bc0568ae88147000405180530c3e162401f80f1171a0dcc00e826b01c23324063408b882a11e416c814d0115028e02980010c3e028c25f91428147014c02d800100db187c186889e80d3014c175800080c3031c0b440538002014c12a806d03aa01a2029c0a3047200fc000861f00ee016c2e880610146014c0f9800d0c7200e42dc858901c60a7c02e80cf01e2297c5b040a384aa00040068639014502ae79780da80b7000430f812d0002016c7a780ab04aa0c32055c0010c72016c7a7813f061a028e034832880b71dac01f80010c3e016c09f80a3098601dc00c40a38c3e05041de408b933226944cf8ac3134101de09c838a80e7179c071805d814e344202dc0010c3e16bc2e880c300b6169426f80d280b7000430f81b50c06016c077830d04a60174036c8c30019016e000861f18e603da02cc9971336267c4d1869f134100b60e08fb90de21bac3c786fd04b6060a000c067005a0004018c03f0b1500b60ba803f01d60244296802d000602140c7919b00b100b601f80eb0a5a00b401d817d02f22e2458a81f10cb605cc01c818101f600c402d80e3016a193a02dc64b047100c632686510b861c8a016c177007e016c039804303e6000c01d80910b6e05f40b78031276a00443cf810900aa00b419980e305a61a6a02dc05b0056019e00b8d1480b7021401f80eb271205d402cc17901c63ee201fc5d3007e160c02d81f300da161c042802b00b2058c9e98091002245d43c2873b02ee063403340598b06) (ReplayFast.packedGroup 5 0x3617a8b3f05ba00344d58b3f222a1e1c37a82dd1f722762006cb47159229fc5d2825b046a3ee2005c005163a16244fc8005000e2c742c4861f036a47d42e18009167e44543be878b00162ad409a8a528017001400382dd0b122c7459f80090c3e06d488a87870dea01ec3c2875323ea170c0f9800313fa3ee41378bd914de17c41d5812115822d144f880830a71002601f89fa800f30dc00140058b12072c0f98003007e00040f5803905da035452b89c3167e17441b6813301c6003c4fd40038006003488240038012001c000800300f2002c00280130b1227e44c9890913ee05b44f74013801605ca006c00d0012001c000800300f200142c481f3002624144c789d1139e005c4e34013a70a14a408f8ca88013001c000800300f2002c002803f01d6162450e89a313a6292c4fd89bb056e07ca001c00b007e02c4006803f000e187c0058003071e0e2c00f91430c7211d425f80e3033e018c0a34003807e003430f8589000e000400180130ba2014c32584e30bb20014008800b002a18e400481f30396038c0cf91ff033202bc5b840098c7207cc0e584050092025404e806301ae038c0148e551cb2380c72f80091aa10056006861f000e002c8a1401381c600342c4800500161014006861f0c9a00fc003800b002644848a14013801a00142c481cb007e001c0f5800b059a321a007cc870c72003c0508148801f2ba431c832f02a6052c13f855b074639b2006c00b1a29000e00880050016001c000800d202a194497884e30ca600ec04885c30bb2175c0018085001e0d2c2a4802b012d003e0028003010a002c69091ab052d0036003800104be00340038001000a3cfa006c00d000e00040a2826900420014603400d8b5e17440da81fb0bfa340a005c007000200145988307262a0034007800b243e176c2f080d30c9e194c270860115c60c6a007c00700022cc40029315060e01e48d5803b00ad00360038cdd0001001e006812f000e4b54046862b000a004c00391f50616003496a82dd03e6003c0e58015080a067c0a788f51c1e18e4149893d1c320d740d7401786a201c409b4015a3ea0c2c16e862b25aa0014016400f81220094042400d8c82001c00280130c560b7401f81f3001e0e3c00681cb0b1618e447e8209002a193400b8515027e22dc1b680190bca017c02c40198bce027c0534015800a18ac003800d007e004c2c5863911fa08240e5800f071e07cc16e85d90bb6130c086819f0222112c32580a70252025402f819116c9003601f800f071e001c0028013002a17640f981cb0b1600340cf801923fe02540318fb10292007400d80c7255e402c05f814302a1)) (q (ReplayFast.packedGroup 3 0x3d3a005c9b705ba096c2038890800f0b7400481f30b120014003865b136e27946168283148500260208005800a05cc0378002800b000c0028009169a2c7400040098006001434c80b903e600242be85bb021200444f88419007e002c5658abf02aa0262005c00b158225b4464400b8ea21e0c4fd847d13dd00262c489f8800b07cc30f8589007e072c00282dd000e2c7459f800900160bd400685af0ba2030c0dd871100262d1c5648b9b1f721bac37986fd0ea6419c0f787a10b5a14f4093800f190e0d2c14986391e0e23a40f28aad14d6016a009c005000e2c740048589167e0b740098cf913b1004e0028b1d1355) (q (ReplayFast.packedGroup 2 0x400180d5138604cc30f85d10b5e295c2c4803906da07cc002830f01c60b3409680ad0031001e0048589000600fc16e80070016289452b8699185a01ec3788783178a290a005c65b0009001e00480050006001c2dd922f0022106400681f30cb6002c4f2400d8012000c9f29103061607340b0816519b6) (ReplayFast.packedGroup 1 0x481f30c3e1624002830f000600fc00380010072295c1b6800b01c60b340e68665010e17cc9699137043e0e2c2c985d9014a3382005c03f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32486 : (runProg 6 (evenMask 217) (s32486,get4 s32486 0) p32486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h64 h72 h76 h79 h84 h90 h94 h100 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4267 u90 90) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1058,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7303,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u72 Z287 72),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1352,Z5242,Z1352,Z1352⟩,⟨Z2233,Z6732,Z2233,Z2233⟩,⟨Z3376,Z7593,Z3376,Z3376⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4904 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1578 u63 63),(R Z5424 u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2396 u112 112),Z6868,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R Z5040 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,Z5611,Z1789,Z1789⟩,⟨Z2665,Z7064,Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4403,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R (R Z5148 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u121 Z2112 121),(R Z5789 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7436,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4774 u76 76),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1384,(R Z5285 u112 112),Z1384,Z1384⟩,⟨Z2249,Z6764,Z2249,Z2249⟩,⟨Z3437,Z7689,Z3437,Z3437⟩⟩,⟨⟨Z561,(R Z4925 u100 100),Z561,Z561⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5457 u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2472,Z6896,Z2472,Z2472⟩,Z3647⟩,⟨⟨Z811,(R (R Z5067 u20 20) u84 84),Z811,Z811⟩,⟨Z1831,(R Z5636 u112 112),Z1831,Z1831⟩,⟨Z2761,Z7129,Z2761,Z2761⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4539,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R (R Z5170 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5843 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7491,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4824 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1404,(R Z5342 u90 90),Z1404,Z1404⟩,⟨(R (R Z2289 u100 100) u112 112),Z6799,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3475,Z7749,Z3475,Z3475⟩⟩,⟨⟨Z644,(R Z4959 u112 112),Z644,Z644⟩,⟨(R u65 Z1700 65),Z5504,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6928,Z2556,Z2556⟩,Z3690⟩,⟨⟨Z882,(R (R Z5088 u20 20) u84 84),Z882,Z882⟩,⟨(R Z1922 u69 69),(R (R Z5665 u100 100) u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2818 126),Z7198,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4679,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u121 Z1274 121),(R Z5206 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6518,Z2207,Z2207⟩,⟨Z3322,Z7530,Z3322,Z3322⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4859 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2325,Z6840,Z2325,Z2325⟩,⟨Z3545,Z7829,Z3545,Z3545⟩⟩,⟨⟨Z682,(R (R Z4995 u100 100) u112 112),Z682,Z682⟩,⟨Z1744,(R Z5590 u100 100),Z1744,Z1744⟩,⟨(R Z2637 u52 52),Z6988,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3724⟩,⟨⟨Z943,(R (R Z5106 u20 20) u84 84),Z943,Z943⟩,⟨Z1961,(R Z5693 u100 100),Z1961,Z1961⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7253,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4283 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u125 125),Z7354,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1365,(R Z5248 u100 100),Z1365,Z1365⟩,⟨Z2237,Z6740,Z2237,Z2237⟩,⟨Z3384,Z7601,Z3384,Z3384⟩⟩,⟨⟨Z549,(R (R Z4908 u20 20) u84 84),Z549,Z549⟩,⟨(R u127 Z1586 127),Z5434,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2423,Z6884,Z2423,Z2423⟩,Z3606⟩,⟨⟨Z761,Z5047,Z761,Z761⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5618 u112 112),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7077,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3784⟩⟩,⟨⟨⟨Z35,(R Z4469 u100 100),Z35,Z35⟩,⟨(R Z1127 u94 94),(R (R Z5152 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5798 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7445,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4786 u76 76) u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨Z2253,Z6783,Z2253,Z2253⟩,⟨Z3445,Z7707,Z3445,Z3445⟩⟩,⟨⟨Z565,Z4933,Z565,Z565⟩,⟨(R (R Z1658 u94 94) u128 128),Z5469,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6903,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1844 u52 52),Z5643,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2769 u125 125),Z7141,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4571,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z5176 u20 20) u84 84) u112 112),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨Z2171,Z5858,Z2171,Z2171⟩,⟨(R u127 Z3256 127),Z7507,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z443,(R (R Z4831 u76 76) u112 112),Z443,Z443⟩,⟨Z1413,(R Z5346 u90 90),Z1413,Z1413⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6810,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3503,Z7759,Z3503,Z3503⟩⟩,⟨⟨(R Z650 u69 69),(R Z4972 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,Z5519,Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),Z6938,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5092 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5670 u100 100),Z1928,Z1928⟩,⟨(R (R Z2849 u56 56) u63 63),Z7207,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5215 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6638,Z2216,Z2216⟩,⟨Z3337,Z7542,Z3337,Z3337⟩⟩,⟨⟨Z499,(R Z4866 u76 76),Z499,Z499⟩,⟨Z1487,(R Z5380 u90 90),Z1487,Z1487⟩,⟨Z2334,Z6847,Z2334,Z2334⟩,Z3550⟩,⟨⟨(R Z699 u94 94),Z5012,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1757,(R Z5594 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2644 116),Z6997,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3738⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5111 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1972,(R Z5703 u100 100),Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z7267,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4331,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1077,Z1077⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5768 u112 112),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3018,Z7402,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R Z5256 u100 100),Z1372,Z1372⟩,⟨Z2241,Z6749,Z2241,Z2241⟩,⟨Z3390,Z7633,Z3390,Z3390⟩⟩,⟨⟨Z553,(R (R Z4913 u20 20) u84 84),Z553,Z553⟩,⟨Z1611,Z5438,Z1611,Z1611⟩,⟨(R Z2427 u63 63),Z6888,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3613⟩,⟨⟨Z774,(R (R Z5059 u20 20) u84 84),Z774,Z774⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5625 u112 112),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7087,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4495 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z5817 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z7449,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4793 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5321 u90 90),Z1392,Z1392⟩,⟨Z2257,Z6787,Z2257,Z2257⟩,⟨Z3454,Z7734,Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R Z4945 u90 90) u112 112),Z599,Z599⟩,⟨(R u1 Z1668 1),Z5479,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2538 121),Z6911,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3668⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5654 u100 100),Z1894,Z1894⟩,⟨(R u126 Z2803 126),Z7148,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4595 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5188 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7517,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z456,(R (R Z4838 u76 76) u100 100),Z456,Z456⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5352 u90 90) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2310,Z6821,Z2310,Z2310⟩,⟨Z3519,Z7771,Z3519,Z3519⟩⟩,⟨⟨Z654,Z4980,Z654,Z654⟩,⟨Z1724,(R Z5526 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z6949,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3712⟩,⟨⟨(R Z915 u90 90),(R (R Z5096 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1946 u46 46),(R Z5678 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7227,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨Z267,(R Z4738 u76 76),Z267,Z267⟩,⟨(R (R Z1311 u30 30) u58 58),Z5233,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,⟨Z3352,Z7557,Z3352,Z3352⟩⟩,⟨⟨Z514,(R (R Z4876 u76 76) u112 112),Z514,Z514⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5395 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6852,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3568⟩,⟨⟨(R Z704 u94 94),Z5016,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1761 u100 100),Z5600,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2649 116),Z7043,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3753⟩,⟨⟨Z1032,(R (R Z5117 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5718 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7278,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4363,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5141 u20 20) u84 84) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z5775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7407,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1377,Z5273,Z1377,Z1377⟩,⟨Z2245,Z6756,Z2245,Z2245⟩,⟨Z3427,Z7648,Z3427,Z3427⟩⟩,⟨⟨Z557,(R (R Z4917 u20 20) u84 84),Z557,Z557⟩,⟨Z1623,(R Z5444 u100 100),Z1623,Z1623⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,Z3641⟩,⟨⟨(R Z782 u8 8),(R (R Z5063 u20 20) u84 84),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1823,Z5630,Z1823,Z1823⟩,⟨(R Z2745 u61 61),Z7103,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R (R Z5163 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z5833,Z2151,Z2151⟩,⟨(R u116 Z3117 116),Z7464,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4801 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1397,(R (R Z5333 u90 90) u112 112),Z1397,Z1397⟩,⟨Z2261,Z6794,Z2261,Z2261⟩,⟨Z3470,Z7743,Z3470,Z3470⟩⟩,⟨⟨Z625,(R Z4950 u90 90),Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5489 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6924,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R Z5658 u100 100),Z1914,Z1914⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7163,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3866⟩⟩,⟨⟨⟨Z156,Z4643,Z156,Z156⟩,⟨(R u57 Z1239 57),(R Z5198 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7525,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z484,(R (R Z4843 u76 76) u100 100),Z484,Z484⟩,⟨Z1447,(R (R Z5357 u90 90) u100 100),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z6831,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3527,Z7802,Z3527,Z3527⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4986,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1732,Z5573,Z1732,Z1732⟩,⟨Z2629,Z6972,Z2629,Z2629⟩,Z3718⟩,⟨⟨Z935,(R (R Z5102 u20 20) u84 84),Z935,Z935⟩,⟨Z1951,(R (R Z5687 u100 100) u112 112),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7244,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4746 u76 76),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨Z2226,Z6723,Z2226,Z2226⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩,⟨⟨Z519,(R (R Z4887 u76 76) u112 112),Z519,Z519⟩,⟨Z1558,(R Z5404 u90 90),Z1558,Z1558⟩,⟨(R u126 Z2384 126),Z6859,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨(R u7 Z714 7),Z5034,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨Z2656,Z7058,Z2656,Z2656⟩,Z3760⟩,⟨⟨Z1046,(R (R Z5121 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5733 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7297,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4163 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4271 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1067,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1067,Z1067⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7310,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u72 Z288 72),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1358,Z5243,Z1358,Z1358⟩,⟨Z2234,Z6733,Z2234,Z2234⟩,⟨Z3378,Z7594,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1579 u63 63),Z5429,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,Z3594⟩,⟨⟨(R u7 Z723 7),Z5042,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z5612,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7072,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z5149 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z5794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z7437,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4777 u76 76) u112 112),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1385,Z5290,Z1385,Z1385⟩,⟨Z2250,Z6769,Z2250,Z2250⟩,⟨Z3439,Z7690,Z3439,Z3439⟩⟩,⟨⟨Z562,Z4926,Z562,Z562⟩,⟨(R (R Z1655 u94 94) u128 128),Z5458,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u64 Z2474 64),Z6897,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R (R Z5068 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨Z2764,Z7130,Z2764,Z2764⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4555,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1184,Z1184⟩,⟨Z2163,(R Z5845 u112 112),Z2163,Z2163⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7493,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4826 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1406,(R Z5343 u90 90),Z1406,Z1406⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6801,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3491,Z7750,Z3491,Z3491⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4962,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),(R Z5509 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6932,Z2560,Z2560⟩,Z3691⟩,⟨⟨Z889,(R (R Z5089 u20 20) u84 84),Z889,Z889⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5666 u100 100),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2825,Z7203,Z2825,Z2825⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),Z4687,(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,⟨(R u121 Z1276 121),Z5209,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6554,Z2210,Z2210⟩,⟨Z3323,Z7539,Z3323,Z3323⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4861 u76 76) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5375 u90 90) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2326,Z6841,Z2326,Z2326⟩,Z3546⟩,⟨⟨Z683,(R Z5000 u100 100),Z683,Z683⟩,⟨Z1746,(R (R Z5591 u100 100) u112 112),Z1746,Z1746⟩,⟨(R u116 Z2640 116),Z6993,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3727⟩,⟨⟨Z958,(R (R Z5107 u20 20) u84 84),Z958,Z958⟩,⟨Z1968,(R Z5694 u100 100),Z1968,Z1968⟩,⟨(R u120 Z2920 120),Z7261,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4305 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1074 u69 69),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2052 u8 8),Z5759,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7355,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1368,(R Z5249 u100 100),Z1368,Z1368⟩,⟨Z2238,Z6741,Z2238,Z2238⟩,⟨Z3385,Z7605,Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R (R Z4909 u20 20) u84 84) u100 100),Z550,Z550⟩,⟨(R u127 Z1592 127),Z5435,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2424 u63 63),Z6885,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3609⟩,⟨⟨Z768,Z5052,Z768,Z768⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5619,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7078,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4475 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u94 94),(R (R Z5153 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5800 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7446,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z387,(R (R (R Z4787 u76 76) u90 90) u100 100),Z387,Z387⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨Z2254,Z6784,Z2254,Z2254⟩,⟨Z3446,Z7708,Z3446,Z3446⟩⟩,⟨⟨Z566,Z4935,Z566,Z566⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6905,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3658⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R Z2770 u125 125),Z7145,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5178 u20 20) u84 84),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2173,Z6014,Z2173,Z2173⟩,⟨(R u127 Z3257 127),Z7508,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z452,(R Z4832 u76 76),Z452,Z452⟩,⟨Z1427,(R Z5347 u90 90),Z1427,Z1427⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6811,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3505,Z7763,Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4974,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1712,(R Z5521 u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6939,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5093 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5673 u100 100) u112 112),Z1931,Z1931⟩,⟨(R (R Z2850 u56 56) u63 63),Z7211,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1282 u90 90),Z5216,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,Z6674,Z2217,Z2217⟩,⟨Z3339,Z7547,Z3339,Z3339⟩⟩,⟨⟨Z500,(R (R Z4869 u76 76) u112 112),Z500,Z500⟩,⟨Z1490,(R (R Z5383 u90 90) u112 112),Z1490,Z1490⟩,⟨Z2336,Z6848,Z2336,Z2336⟩,Z3563⟩,⟨⟨(R Z701 u94 94),Z5013,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1758,(R Z5596 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z7012,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3739⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5113 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1973,(R Z5710 u112 112),Z1973,Z1973⟩,⟨(R u57 Z2941 57),Z7268,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,(R (R Z5138 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5769 u112 112),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u57 Z3020 57),Z7403,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1373,(R Z5261 u112 112),Z1373,Z1373⟩,⟨Z2242,Z6750,Z2242,Z2242⟩,⟨Z3417,Z7635,Z3417,Z3417⟩⟩,⟨⟨Z554,(R (R (R Z4914 u20 20) u84 84) u112 112),Z554,Z554⟩,⟨Z1612,Z5439,Z1612,Z1612⟩,⟨(R u127 Z2439 127),Z6889,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3620⟩,⟨⟨Z777,(R (R Z5060 u20 20) u84 84),Z777,Z777⟩,⟨Z1819,Z5626,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z7090,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4499 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R (R Z5159 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,(R Z5818 u112 112),Z2131,Z2131⟩,⟨Z3071,Z7450,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4794 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5325 u90 90),Z1393,Z1393⟩,⟨Z2258,Z6788,Z2258,Z2258⟩,⟨Z3456,Z7737,Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4946 u90 90),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5481 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6912,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5079 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5655 u100 100),Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z7153,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 (R u72 Z1224 72) 120),(R Z5195 u90 90),(R u120 (R u72 Z1224 72) 120),(R u120 (R u72 Z1224 72) 120)⟩,⟨Z2183,Z6154,Z2183,Z2183⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7518,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4839 u76 76) u100 100),Z459,Z459⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5353 u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6822,Z2313,Z2313⟩,⟨Z3521,Z7777,Z3521,Z3521⟩⟩,⟨⟨Z657,Z4982,Z657,Z657⟩,⟨Z1726,(R Z5527 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2602 116),Z6951,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3713⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5097 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5680 u100 100) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7240,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4739 u76 76) u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1312 u58 58),(R Z5235 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2223,Z6717,Z2223,Z2223⟩,⟨Z3353,Z7568,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4881 u76 76),Z515,Z515⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5397 u90 90) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6856,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3569⟩,⟨⟨(R u7 Z707 7),Z5019,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),(R Z5601 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,Z7044,Z2651,Z2651⟩,Z3754⟩,⟨⟨Z1038,(R (R Z5118 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5723,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7279,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4143 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4375 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5142 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5777,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7408,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z4768 u76 76) u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1378,Z5275,Z1378,Z1378⟩,⟨Z2246,Z6757,Z2246,Z2246⟩,⟨Z3428,Z7660,Z3428,Z3428⟩⟩,⟨⟨Z558,(R (R Z4919 u20 20) u84 84),Z558,Z558⟩,⟨Z1637,(R (R Z5447 u100 100) u112 112),Z1637,Z1637⟩,⟨(R u64 Z2462 64),Z6893,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3642⟩,⟨⟨(R Z783 u8 8),(R (R Z5064 u20 20) u84 84),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1825,(R Z5632 u112 112),Z1825,Z1825⟩,⟨Z2748,Z7107,Z2748,Z2748⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4523,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5838 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7469,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4806 u76 76) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R Z5338 u90 90),Z1398,Z1398⟩,⟨Z2262,Z6795,Z2262,Z2262⟩,⟨Z3471,Z7744,Z3471,Z3471⟩⟩,⟨⟨Z631,Z4953,Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z5490 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5659 u100 100),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7188,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4655 u112 112),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u57 Z1242 57),(R (R Z5201 u90 90) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z6386,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7526,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4847 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5361 u90 90) u100 100),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6832,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,Z7808,Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4987,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,(R Z5587 u100 100),Z1734,Z1734⟩,⟨Z2632,Z6976,Z2632,Z2632⟩,Z3719⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1952,(R (R Z5688 u100 100) u112 112),Z1952,Z1952⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7249,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4063⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z4749 u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1346,Z5239,Z1346,Z1346⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩,⟨⟨Z535,(R Z4890 u76 76),Z535,Z535⟩,⟨Z1574,(R Z5406 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z6862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R Z5036 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5608,Z1773,Z1773⟩,⟨Z2657,Z7060,Z2657,Z2657⟩,Z3763⟩,⟨⟨Z1049,(R (R Z5122 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5734 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7299,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4275 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5129 u20 20) u84 84) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2030,Z5748,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7322,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1359,Z5245,Z1359,Z1359⟩,⟨Z2235,Z6738,Z2235,Z2235⟩,⟨Z3380,Z7596,Z3380,Z3380⟩⟩,⟨⟨Z547,(R (R Z4906 u20 20) u84 84),Z547,Z547⟩,⟨Z1580,Z5432,Z1580,Z1580⟩,⟨Z2402,Z6874,Z2402,Z2402⟩,Z3595⟩,⟨⟨(R u7 Z725 7),Z5043,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z5613,Z1791,Z1791⟩,⟨(R u116 Z2694 116),Z7074,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4423 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5150 u20 20) u84 84) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5796 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7439,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4782 u76 76),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1386,(R Z5294 u112 112),Z1386,Z1386⟩,⟨Z2251,Z6779,Z2251,Z2251⟩,⟨Z3441,Z7693,Z3441,Z3441⟩⟩,⟨⟨Z563,Z4927,Z563,Z563⟩,⟨(R (R Z1656 u94 94) u128 128),Z5462,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2476 u46 46),Z6898,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R (R Z5069 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5639,Z1836,Z1836⟩,⟨(R Z2766 u125 125),Z7132,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1203 u8 8) u20 20),(R (R (R Z5173 u20 20) u84 84) u112 112),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2164,(R Z5848 u112 112),Z2164,Z2164⟩,⟨(R u127 Z3254 127),Z7502,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z436,(R Z4827 u76 76),Z436,Z436⟩,⟨Z1407,(R Z5344 u90 90),Z1407,Z1407⟩,⟨(R (R Z2291 u76 76) u112 112),Z6802,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3498,Z7753,Z3498,Z3498⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4964,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z5512,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6935,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3692⟩,⟨⟨Z897,(R (R (R Z5090 u20 20) u84 84) u100 100),Z897,Z897⟩,⟨Z1924,(R Z5667 u100 100),Z1924,Z1924⟩,⟨Z2837,Z7204,Z2837,Z2837⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4695,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5210 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6602,Z2212,Z2212⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4862 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1484,(R Z5376 u90 90),Z1484,Z1484⟩,⟨Z2330,Z6843,Z2330,Z2330⟩,Z3547⟩,⟨⟨Z687,Z5008,Z687,Z687⟩,⟨Z1755,(R Z5592 u100 100),Z1755,Z1755⟩,⟨(R u116 Z2642 116),Z6995,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3733⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z5108 u20 20) u84 84) u112 112),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1969,(R Z5696 u100 100),Z1969,Z1969⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7265,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4307 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5761 u112 112),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7398,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,(R (R Z5251 u100 100) u112 112),Z1369,Z1369⟩,⟨Z2239,Z6743,Z2239,Z2239⟩,⟨Z3386,Z7608,Z3386,Z3386⟩⟩,⟨⟨Z551,(R (R Z4911 u20 20) u84 84),Z551,Z551⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5436 u112 112),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R Z2425 u63 63),Z6886,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3610⟩,⟨⟨Z770,(R (R (R Z5057 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨(R (R Z1815 u67 67) u100 100),Z5621,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2719,Z7083,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4483 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z5805,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7447,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4789 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5314 u90 90),Z1390,Z1390⟩,⟨Z2255,Z6785,Z2255,Z2255⟩,⟨Z3449,Z7713,Z3449,Z3449⟩⟩,⟨⟨Z569,(R Z4939 u90 90),Z569,Z569⟩,⟨(R u1 Z1663 1),(R Z5474 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6906,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5648,Z1879,Z1879⟩,⟨(R Z2771 u125 125),Z7146,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3858⟩⟩,⟨⟨⟨Z87,Z4583,Z87,Z87⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R Z5181 u20 20) u84 84),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2175,Z6030,Z2175,Z2175⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7512,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z453,(R Z4834 u76 76),Z453,Z453⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5348 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z6814,Z2295,Z2295⟩,⟨Z3506,Z7765,Z3506,Z3506⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨Z1720,(R Z5524 u100 100),Z1720,Z1720⟩,⟨(R u116 Z2589 116),Z6941,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3708⟩,⟨⟨(R Z913 u84 84),(R (R Z5094 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5674 u100 100),Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z7217,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4734 u76 76),Z247,Z247⟩,⟨Z1296,Z5220,Z1296,Z1296⟩,⟨Z2219,Z6713,Z2219,Z2219⟩,⟨Z3341,Z7548,Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4870 u76 76),Z503,Z503⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5388 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z6849,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩,⟨⟨(R Z702 u94 94),(R Z5014 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1759 u100 100),Z5598,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2646 116),Z7018,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3741⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1974,Z5712,Z1974,Z1974⟩,⟨(R u57 Z2945 57),Z7273,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z5139 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2083,(R Z5770 u112 112),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2243,Z6754,Z2243,Z2243⟩,⟨Z3422,Z7638,Z3422,Z3422⟩⟩,⟨⟨Z555,(R (R Z4915 u20 20) u84 84),Z555,Z555⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6890,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3633⟩,⟨⟨(R Z779 u8 8),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1820,Z5627,Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),Z7091,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4505 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R Z5160 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5821 u112 112),Z2136,Z2136⟩,⟨(R (R Z3095 u52 52) u58 58),Z7461,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4797 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R Z5327 u90 90),Z1394,Z1394⟩,⟨Z2259,Z6789,Z2259,Z2259⟩,⟨Z3458,Z7741,Z3458,Z3458⟩⟩,⟨⟨Z620,(R Z4947 u90 90),Z620,Z620⟩,⟨(R u1 Z1678 1),Z5486,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2542 121),Z6913,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R (R Z5656 u100 100) u112 112),Z1902,Z1902⟩,⟨(R u126 Z2807 126),Z7154,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4623 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 (R u72 Z1228 72) 120),(R (R Z5196 u90 90) u100 100),(R u120 (R u72 Z1228 72) 120),(R u120 (R u72 Z1228 72) 120)⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7523,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z461,(R (R Z4840 u76 76) u100 100),Z461,Z461⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5355 u90 90) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6825,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,Z7798,Z3522,Z3522⟩⟩,⟨⟨Z663,(R Z4984 u112 112),Z663,Z663⟩,⟨Z1728,(R Z5530 u100 100),Z1728,Z1728⟩,⟨Z2611,Z6955,Z2611,Z2611⟩,Z3715⟩,⟨⟨Z917,(R (R Z5098 u20 20) u84 84),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5681 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),Z7241,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4049 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4744 u76 76) u112 112),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5236,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2224,Z6719,Z2224,Z2224⟩,⟨Z3355,Z7578,Z3355,Z3355⟩⟩,⟨⟨Z517,(R (R Z4883 u76 76) u112 112),Z517,Z517⟩,⟨Z1553,(R (R Z5399 u90 90) u112 112),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6857,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R u7 Z710 7),Z5021,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z5602,Z1763,Z1763⟩,⟨Z2652,Z7048,Z2652,Z2652⟩,Z3756⟩,⟨⟨Z1041,(R (R Z5119 u20 20) u84 84),Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z5725 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7283,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4149 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4383,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5143 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z5779,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z7410,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4771 u76 76),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1379,(R Z5278 u112 112),Z1379,Z1379⟩,⟨Z2247,Z6759,Z2247,Z2247⟩,⟨Z3430,Z7663,Z3430,Z3430⟩⟩,⟨⟨Z559,(R Z4921 u90 90),Z559,Z559⟩,⟨Z1638,(R Z5448 u100 100),Z1638,Z1638⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R u72 Z798 72),(R (R Z5065 u20 20) u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1827,(R Z5633 u112 112),Z1827,Z1827⟩,⟨Z2757,Z7114,Z2757,Z2757⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5839 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7470,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4811 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1400,(R (R Z5340 u90 90) u100 100),Z1400,Z1400⟩,⟨Z2264,Z6796,Z2264,Z2264⟩,⟨Z3472,Z7747,Z3472,Z3472⟩⟩,⟨⟨Z632,(R Z4954 u100 100),Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5492 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6926,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3679⟩,⟨⟨Z859,(R (R (R Z5084 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5661 u100 100),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 Z2815 126),Z7192,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4667 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 Z1248 57),(R Z5202 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3318,Z7527,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),(R Z4849 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5366 u90 90) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2322,Z6834,Z2322,Z2322⟩,⟨Z3533,Z7814,Z3533,Z3533⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4989,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1735,(R Z5588 u100 100),Z1735,Z1735⟩,⟨(R Z2634 u52 52),Z6978,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3721⟩,⟨⟨(R Z940 u20 20),(R (R Z5104 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,(R (R Z5689 u100 100) u112 112),Z1955,Z1955⟩,⟨(R u120 Z2914 120),Z7250,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4067⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1347,(R Z5240 u112 112),Z1347,Z1347⟩,⟨Z2230,Z6726,Z2230,Z2230⟩,⟨Z3373,Z7591,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4892 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1576 u63 63),(R Z5408 u90 90),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2393 126),Z6864,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z5037 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z5609,Z1787,Z1787⟩,⟨Z2658,Z7061,Z2658,Z2658⟩,Z3775⟩,⟨⟨Z1054,(R (R Z5123 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z5736 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7300,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4279 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2032,(R Z5754 u112 112),Z2032,Z2032⟩,⟨(R u121 Z2963 121),Z7347,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z293,Z293⟩,⟨Z1364,(R Z5247 u100 100),Z1364,Z1364⟩,⟨Z2236,Z6739,Z2236,Z2236⟩,⟨Z3382,Z7598,Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R Z4907 u20 20) u84 84),Z548,Z548⟩,⟨(R u127 Z1583 127),Z5433,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2405,Z6880,Z2405,Z2405⟩,Z3596⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨Z1805,Z5615,Z1805,Z1805⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7075,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4451,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1126 u94 94),(R (R Z5151 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5797 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7440,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R Z4784 u76 76) u90 90),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1387,(R Z5296 u112 112),Z1387,Z1387⟩,⟨Z2252,Z6780,Z2252,Z2252⟩,⟨Z3443,Z7705,Z3443,Z3443⟩⟩,⟨⟨Z564,(R Z4930 u112 112),Z564,Z564⟩,⟨(R Z1657 u128 128),(R Z5466 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,Z3653⟩,⟨⟨(R u1 Z823 1),(R (R Z5071 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),Z5641,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2767 u125 125),Z7133,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R (R Z5174 u20 20) u84 84) u112 112),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2166,Z5855,Z2166,Z2166⟩,⟨(R u127 Z3255 127),Z7504,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z440,(R Z4830 u76 76),Z440,Z440⟩,⟨Z1410,(R (R Z5345 u90 90) u112 112),Z1410,Z1410⟩,⟨(R (R Z2292 u76 76) u100 100),Z6808,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3501,Z7754,Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4967 u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z5515,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6936,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3694⟩,⟨⟨Z909,(R (R Z5091 u20 20) u84 84),Z909,Z909⟩,⟨Z1925,(R Z5668 u100 100),Z1925,Z1925⟩,⟨(R Z2848 u56 56),Z7205,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4703,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5213,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,Z6614,Z2214,Z2214⟩,⟨Z3326,Z7541,Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z4863 u76 76),Z493,Z493⟩,⟨Z1485,(R Z5377 u90 90),Z1485,Z1485⟩,⟨Z2332,Z6844,Z2332,Z2332⟩,Z3548⟩,⟨⟨Z693,Z5010,Z693,Z693⟩,⟨Z1756,(R Z5593 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2643 116),Z6996,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3737⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5110 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1971,(R Z5700 u100 100),Z1971,Z1971⟩,⟨(R (R u120 Z2928 120) u128 128),Z7266,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4323 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1076,Z1076⟩,⟨(R (R Z2054 u8 8) u56 56),Z5766,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7401,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,(R Z5254 u100 100),Z1370,Z1370⟩,⟨Z2240,Z6744,Z2240,Z2240⟩,⟨Z3388,Z7614,Z3388,Z3388⟩⟩,⟨⟨Z552,(R (R Z4912 u20 20) u84 84),Z552,Z552⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R Z2426 u63 63),Z6887,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3611⟩,⟨⟨Z771,(R (R Z5058 u20 20) u84 84),Z771,Z771⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5623,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2735,Z7084,Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4485 u100 100) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R (R Z5157 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5812,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7448,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5320 u90 90) u112 112),Z1391,Z1391⟩,⟨Z2256,Z6786,Z2256,Z2256⟩,⟨Z3451,Z7714,Z3451,Z3451⟩⟩,⟨⟨Z572,(R (R Z4940 u90 90) u100 100),Z572,Z572⟩,⟨(R u1 Z1666 1),Z5475,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5653 u100 100),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7147,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u72 Z1222 72),(R (R Z5185 u20 20) u84 84),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7514,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z454,(R Z4836 u76 76),Z454,Z454⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5350 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2308,Z6818,Z2308,Z2308⟩,⟨Z3517,Z7769,Z3517,Z3517⟩⟩,⟨⟨Z653,(R Z4979 u100 100),Z653,Z653⟩,⟨Z1723,(R (R Z5525 u100 100) u112 112),Z1723,Z1723⟩,⟨(R u116 Z2590 116),Z6942,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5095 u20 20) u84 84) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5676 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 Z2852 120),Z7223,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4021 u76 76) u112 112)⟩⟩,⟨⟨⟨Z265,(R Z4736 u76 76),Z265,Z265⟩,⟨(R (R Z1310 u30 30) u58 58),Z5222,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2220,Z6715,Z2220,Z2220⟩,⟨Z3351,Z7553,Z3351,Z3351⟩⟩,⟨⟨Z509,(R Z4874 u76 76),Z509,Z509⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5390 u90 90) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z6851,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3566⟩,⟨⟨(R Z703 u94 94),Z5015,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1760 u100 100),Z5599,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2647 116),Z7038,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3750⟩,⟨⟨Z1023,(R (R Z5116 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1976,Z5715,Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z7274,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4343 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R (R Z5140 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5772 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7405,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1376,(R Z5270 u112 112),Z1376,Z1376⟩,⟨Z2244,Z6755,Z2244,Z2244⟩,⟨Z3425,Z7639,Z3425,Z3425⟩⟩,⟨⟨Z556,(R (R Z4916 u20 20) u84 84),Z556,Z556⟩,⟨(R u64 Z1616 64),(R Z5443 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,Z6891,Z2459,Z2459⟩,Z3635⟩,⟨⟨(R Z780 u8 8),(R (R Z5062 u20 20) u84 84),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1822,Z5628,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),Z7097,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4507 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z5161 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,Z5826,Z2140,Z2140⟩,⟨(R u116 Z3106 116),Z7463,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4800 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1395,(R (R Z5328 u90 90) u100 100),Z1395,Z1395⟩,⟨Z2260,Z6792,Z2260,Z2260⟩,⟨Z3469,Z7742,Z3469,Z3469⟩⟩,⟨⟨Z621,(R Z4948 u90 90),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5488 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6922,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3674⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z5657 u100 100),Z1905,Z1905⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7158,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨Z1235,(R Z5197 u90 90),Z1235,Z1235⟩,⟨Z2186,Z6310,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7524,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z473,(R (R (R Z4842 u76 76) u100 100) u112 112),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5356 u90 90) u100 100) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6829,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,Z7799,Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4985,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨Z2613,Z6961,Z2613,Z2613⟩,Z3716⟩,⟨⟨Z932,(R (R Z5100 u20 20) u84 84),Z932,Z932⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5685 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7243,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4745 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5237,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2225,Z6720,Z2225,Z2225⟩,⟨Z3357,Z7588,Z3357,Z3357⟩⟩,⟨⟨Z518,(R (R Z4884 u76 76) u112 112),Z518,Z518⟩,⟨Z1554,(R (R Z5401 u90 90) u112 112),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6858,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨(R u7 Z713 7),Z5027,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u100 100),Z5604,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2655,Z7049,Z2655,Z2655⟩,Z3757⟩,⟨⟨Z1044,(R (R (R Z5120 u20 20) u84 84) u112 112),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7293,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4391,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5146 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z5781,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7413,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4772 u76 76) u100 100),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1381,Z5283,Z1381,Z1381⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,⟨Z3433,Z7669,Z3433,Z3433⟩⟩,⟨⟨Z560,Z4924,Z560,Z560⟩,⟨Z1649,(R Z5452 u100 100),Z1649,Z1649⟩,⟨(R u64 Z2471 64),Z6895,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3645⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z5066 u20 20) u84 84) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1829,(R Z5634 u112 112),Z1829,Z1829⟩,⟨Z2758,Z7124,Z2758,Z2758⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4535,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5841 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7479,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4814 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1401,(R Z5341 u90 90),Z1401,Z1401⟩,⟨Z2271,Z6798,Z2271,Z2271⟩,⟨Z3473,Z7748,Z3473,Z3473⟩⟩,⟨⟨Z635,Z4955,Z635,Z635⟩,⟨(R u65 Z1698 65),Z5497,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6927,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩,⟨⟨Z864,(R (R (R Z5086 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5663 u100 100),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u126 Z2816 126),Z7194,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4675,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u57 Z1250 57),(R Z5204 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z6478,Z2198,Z2198⟩,⟨Z3319,Z7528,Z3319,Z3319⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4857 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5369 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2323,Z6835,Z2323,Z2323⟩,⟨Z3534,Z7823,Z3534,Z3534⟩⟩,⟨⟨Z679,(R Z4991 u100 100),Z679,Z679⟩,⟨Z1743,(R Z5589 u100 100),Z1743,Z1743⟩,⟨(R Z2635 u52 52),Z6982,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3722⟩,⟨⟨(R Z942 u20 20),(R (R Z5105 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,(R (R Z5691 u100 100) u112 112),Z1957,Z1957⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7252,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4083⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨Z2232,Z6731,Z2232,Z2232⟩,⟨Z3375,Z7592,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4899 u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1577 u63 63),(R Z5413 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2394 126),Z6865,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5038 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5610 u112 112),Z1788,Z1788⟩,⟨Z2659,Z7063,Z2659,Z2659⟩,Z3776⟩,⟨⟨Z1056,(R (R Z5125 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z5738,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7302,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4239⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32486 ok32486)
