import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s33622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (node (lf 129204227498147) (lf 1008923970718318632) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632368042000) (lf 1035945568885194816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856929839) (lf 1103489671985922086) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 94568470126724) (lf 128649974415371) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 7896107278036934131756) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 9371999941716876279880) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 999900281473581064) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563860629) (lf 819740897712701468) (lf 14563860629) (lf 14563860629)) (node (lf 1613893) (lf 1035937872303685684) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 9371981937213971415130) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 94564711235624) (lf 1318945) (lf 1318945)) (node (lf 114912455598217) (lf 1053942375476887606) (lf 114912455598217) (lf 114912455598217)) (node (lf 55531981545509) (lf 1103464382010146836) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227973) (lf 8191327237512327004198) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 131948912345128) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1144037459110920256) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1103490772168654896) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 6711410699) (lf 2214731785) (lf 2214731785)) (node (lf 135801968320663) (lf 9371900847131911159852) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1144026463994675276) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161176) (lf 6493920523659648335884) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14564139145) (lf 819740900799725596) (lf 14564139145) (lf 14564139145)) (node (lf 7822338331541218279556) (lf 116554944118836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69825364451359) (lf 1144040757645852772) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162395) (lf 8191210135125922136086) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 136347495333928) (lf 15235063971) (lf 15235063971)) (node (lf 15772262603) (lf 9150539923744552026166) (lf 15772262603) (lf 15772262603)) (node (lf 1108016365720846502) (lf 1103469879702585366) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490125) (lf 999907981276201030) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 1008892084880637959) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 918828887084269612) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 8265060189303468556360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 1103496271069052996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 1144031961552699403) (lf 10403111059) (lf 10403111059)) (node (lf 532525) (lf 8855473077860397006892) (lf 532525) (lf 532525)) (node (lf 136904298930391) (lf 1035944469373681748) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310388959) (lf 7674539165976971395084) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236565) (lf 918820092602056732) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430036163) (lf 1035947767908483124) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018385) (lf 1103466580228128776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 882806692772347936) (lf 3227943) (lf 3227943))) (node (node (lf 11544076450) (lf 119852807749672) (lf 11544076450) (lf 11544076450)) (node (lf 121509793849541) (lf 954873077803057216) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584129097) (lf 134702523695130) (lf 7584129097) (lf 7584129097)) (node (lf 3178841) (lf 7674737355146901635140) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205152082650513412) (lf 981879282806915079) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16107577516) (lf 8855256905078282829868) (lf 16107577516) (lf 16107577516)) (node (lf 9002984002601856041108) (lf 981894676641169480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007219) (lf 1103512765085892696) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 85765396955164) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362477601) (lf 116553870213172) (lf 4362477601) (lf 4362477601)) (node (lf 1794139) (lf 1035945568885309526) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 936849886958714892) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 1035913683048103964) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436416069) (lf 1053968763756265524) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976714764448) (lf 1103464381473275916) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391797) (lf 7010555472807673069606) (lf 3391797) (lf 3391797))) (node (node (lf 126456052375714) (lf 1080973869248479272) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712331) (lf 1053954470104891456) (lf 1712331) (lf 1712331)) (node (lf 131407411765419) (lf 1103503965234642976) (lf 131407411765419) (lf 131407411765419)) (lf 3473761)))) (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1080981565829988392) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 1144031961552699456) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826438324327) (lf 1103503965637296166) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 918834384642424839) (lf 139275) (lf 139275)) (node (lf 11437512780695877238806) (lf 7822338316140471222316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 7896161338824648720460) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 7674737322161552801800) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376969) (lf 954848888547082268) (lf 12416376969) (lf 12416376969)) (node (lf 55531042054213) (lf 1144024264971190324) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 1035951066443448416) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884652048) (lf 100059182432296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7969930299079227113608) (lf 8265042165009354391606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6913024071) (lf 1103473178103300116) (lf 6913024071) (lf 6913024071)) (node (lf 3211591) (lf 1071957878195994672) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1080990361923141672) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 136347495727168) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 1103503966308384816) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436088337) (lf 136347495432203) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 8634040091381441675308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 9150666036628746534988) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 7305577262904345001996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972878684649324680) (lf 963856087936139292) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 954875284611965060) (lf 1117009263874179124) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 123710025195735) (lf 1144046255204073572) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 7305631313796454940698) (lf 3293467) (lf 3293467))) (node (node (lf 12013887651) (lf 918834384642424872) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 1008906378800791606) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870067985174806694) (lf 1103478675795738646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 972891881070067792) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1008900880973856812) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9371864833728054919240) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124760752) (lf 1103492972668338246) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 1080983764853276683) (lf 14161240211) (lf 14161240211)) (node (lf 368669) (lf 9372026947921477763116) (lf 368669) (lf 368669)) (node (lf 16711885015) (lf 9371981933915436531796) (lf 16711885015) (lf 16711885015)) (node (lf 140204243271902) (lf 7231844329804901122060) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 1144034160575987764) (lf 1646665) (lf 1646665)) (node (lf 1585320401457315920) (lf 1103475376321282056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 8191210140623480274976) (lf 3162411) (lf 3162411))) (node (node (lf 30239321546787) (lf 128649974513704) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301381) (lf 109957874253888) (lf 121510062301381) (lf 121510062301381)) (node (lf 6778593321) (lf 1103500666297057306) (lf 6778593321) (lf 6778593321)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 1080958476085461003) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 954857684640202796) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 8634085142770878251080) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 6493920521460625080328) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 6711410740) (lf 5033730115) (lf 5033730115)) (node (lf 1558297154224209946) (lf 1144031961552814166) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 8855473069064303984668) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899512329) (lf 1080992560946430004) (lf 4899512329) (lf 4899512329)) (node (lf 1859683) (lf 1103473177566429196) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 909828290939273254) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663433) (lf 963882476215304232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663175) (lf 963886874261880896) (lf 1663175) (lf 1663175)) (node (lf 1071986469458493610) (lf 134702523777060) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 3020251149) (lf 1035947767908483112) (lf 3020251149) (lf 3020251149)) (node (lf 15101206729) (lf 1080983764853276736) (lf 15101206729) (lf 15101206729)) (node (lf 13503584177088541573222) (lf 1103489672254357546) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 385035) (lf 1080963973643681803) (lf 385035) (lf 385035)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 9150539935839179931724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 8191291192222633558024) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458901) (lf 85768618278940) (lf 12416458901) (lf 12416458901)) (node (lf 97926681079912863791333380) (lf 112156897542196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 8855473106447699329120) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 116553870114856) (lf 1335331) (lf 1335331)) (node (lf 972891882211803272) (lf 8043699250522946633782) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61029808365639) (lf 1103486372243030036) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 1117021358502264872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 1117019159478976576) (lf 14698586323) (lf 14698586323)) (node (lf 1144046262788374758) (lf 134703731900490) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1812111379) (lf 112156897542155) (lf 1812111379) (lf 1812111379)) (node (lf 12819259547) (lf 8855419034664868462636) (lf 12819259547) (lf 12819259547)) (node (lf 12691900403601495457864) (lf 963886875201421396) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725))) (node (node (lf 10404098780955983101962) (lf 1035913683047809052) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12027736542807803314182) (lf 117654455762996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140202833862871) (lf 9372026979807314968678) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321))) (node (node (lf 29139809902627) (lf 100062269456424) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388921869) (lf 1035927976699265078) (lf 44535388921869) (lf 44535388921869)) (node (lf 6913040425) (lf 1103490770423824406) (lf 6913040425) (lf 6913040425)) (node (lf 3391829) (lf 7969876249829001691198) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 6711214091) (lf 73735) (lf 73735)) (node (lf 62125695672361) (lf 1080958476085526572) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522401300) (lf 8486457146985404858440) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 974899) (lf 1103512763877933126) (lf 974899) (lf 974899))) (node (node (lf 10182836931262867980292) (lf 1053965465221333003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823350956079) (lf 963870381587218484) (lf 69823350956079) (lf 69823350956079)) (node (lf 136903762026697) (lf 981902373222563926) (lf 136903762026697) (lf 136903762026697)) (node (lf 1148553160883421374) (lf 6272631652368769122316) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397525) (lf 9150548916650155622428) (lf 88521223397525) (lf 88521223397525)) (node (lf 40136939708425) (lf 1080987063388209204) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025179345) (lf 1103489669972656136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 828759099465662500) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120682653817520134) (lf 918844280247222312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 1117002666804314176) (lf 121509793800333) (lf 121509793800333)) (node (lf 8120770601) (lf 1103478676466827296) (lf 8120770601) (lf 8120770601)) (node (lf 3162463) (lf 8191291226307494019142) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155085) (lf 112155286732811) (lf 1155085) (lf 1155085)) (node (lf 11289650596080848748562) (lf 94564711399468) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 52232641372183) (lf 1080973869248708680) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 828753600028393480) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 85768618180636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 136347495432244) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 9150666042126304673878) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 819749693805658152) (lf 4228128799) (lf 4228128799)) (node (lf 5973286921) (lf 1144046255204073524) (lf 5973286921) (lf 5973286921)) (node (lf 7181459491) (lf 1103486371706159116) (lf 7181459491) (lf 7181459491)) (node (lf 3244351) (lf 1071957877524906022) (lf 3244351) (lf 3244351))) (node (node (lf 3288670245) (lf 1117004865827602472) (lf 3288670245) (lf 3288670245)) (node (lf 1958087) (lf 1035944469373550656) (lf 1958087) (lf 1958087)) (node (lf 15906726061) (lf 1103496268921569316) (lf 15906726061) (lf 15906726061)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1035951066443415592) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 1035951066443415616) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541540398) (lf 1103512761998884906) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1140957193) (lf 117653516058635) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 5903624713299868942348) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139157) (lf 1116978477548339228) (lf 14564139157) (lf 14564139157)) (node (lf 117111747322053) (lf 1117004865827602484) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825498701911) (lf 9372063005305799114848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 972878684648833046) (lf 3211543) (lf 3211543))) (node (node (lf 3422904355) (lf 6711312424) (lf 3422904355) (lf 3422904355)) (node (lf 12175328511995280900106) (lf 8855355989767643299894) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 135805726941351) (lf 1103496267847827476) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 999906881764573252) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 85765396856843) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 1144050653250650152) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1144042956669141056) (lf 14430134467) (lf 14430134467)) (node (lf 62129856716849) (lf 134706147819630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422773267) (lf 1053958868151468043) (lf 3422773267) (lf 3422773267)) (node (lf 12752142490) (lf 9150593961442522431532) (lf 12752142490) (lf 12752142490)) (node (lf 119311441764553) (lf 9150566961834990714964) (lf 119311441764553) (lf 119311441764553)) (node (lf 1720444884563640414) (lf 6272586616372495335436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407060603027) (lf 1144000075715313692) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007083520195) (lf 1117010363385823284) (lf 127007083520195) (lf 127007083520195)) (node (lf 17114587355) (lf 9372063014101892137072) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 936849887898239002) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 109955995140136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 9371999931821271629878) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121016393) (lf 1103469879971020826) (lf 8121016393) (lf 8121016393)) (node (lf 3359063) (lf 7969930293024530235454) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 94561490010123) (lf 1122313) (lf 1122313)) (node (lf 91882494649641645491191824) (lf 7527091331768779194412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 963880278131654728) (lf 119311307415701) (lf 119311307415701)) (node (lf 1666396739890462770) (lf 1103500669920936016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670547) (lf 139646433263627) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325175) (lf 1080963973643681844) (lf 17114325175) (lf 17114325175)) (node (lf 15101272265) (lf 1008923970986836054) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1008892085149630492) (lf 121506572230805) (lf 121506572230805)) (node (lf 5973286983) (lf 128649974808628) (lf 5973286983) (lf 5973286983)) (node (lf 123709890961569) (lf 1103500665089097736) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309873) (lf 972878685588357156) (lf 3309873) (lf 3309873))) (node (node (lf 12215181474) (lf 1008916274136809512) (lf 12215181474) (lf 12215181474)) (node (lf 8707800064226900869260) (lf 981896874993221696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1630363545429098570) (lf 1103490771094913056) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342687) (lf 8191327257303536304202) (lf 3342687) (lf 3342687)))) (node (node (node (lf 81000834017446539126980612) (lf 123151745187851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 1116987273641459756) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 8855473093253559795784) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 882806691161735176) (lf 8121147495) (lf 8121147495))) (node (node (lf 117659959222418) (lf 774704901304713244) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235342531) (lf 963880277192015924) (lf 15235342531) (lf 15235342531)) (node (lf 999920078253801626) (lf 8855446081551400173658) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 7969714097152671875092) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 954857684640038952) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013063) (lf 954863182198341686) (lf 119311039013063) (lf 119311039013063)) (node (lf 15772442819) (lf 1103496267310956556) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 7453376409769309945894) (lf 3522881) (lf 3522881))) (node (node (lf 10994466657705893576714) (lf 116554944118824) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395977) (lf 1144030862041055296) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218401956012) (lf 1103475378334548006) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3457387))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 117654455762984) (lf 15772000427) (lf 15772000427)) (node (lf 12396716465226405969936) (lf 1053959967663112256) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574823) (lf 1103490771497566246) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112160656171140) (lf 131948911951883) (lf 112160656171140) (lf 112160656171140)) (node (lf 34638307581975) (lf 900814490185564204) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 9150666034429723279432) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 7305793433487435923464) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805764233) (lf 85766202359836) (lf 10805764233) (lf 10805764233)) (node (lf 55531042021443) (lf 1053952271081603124) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 9150666044325327929434) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 936849887495585812) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 1035922479140667432) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502109321) (lf 1080963973643763766) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 1103466581033435156) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 8781650069469870669862) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 136347495727144) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 126450683117632) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 1103492971191943216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 126450682822667) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 8043744281021662281772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 8855473095452583051340) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437720) (lf 828743704692031500) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 828750302433935496) (lf 900805692213428252) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 918844288368394372) (lf 1035944469373550644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12913153249393756520478) (lf 1117021358502264932) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3195163) (lf 8781541974282720559126) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 139646432870440) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 963870382527004726) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071983720075411622) (lf 1103472078725873686) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178833) (lf 1071965575314260038) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 1080949679992307723) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 954857684640104492) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 918844281857867848) (lf 1744981) (lf 1744981)) (node (lf 132507124990160) (lf 1103500669115629636) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013723795) (lf 1008926169741606923) (lf 12013723795) (lf 12013723795)) (node (lf 532509) (lf 8855491092258906521644) (lf 532509) (lf 532509)) (node (lf 15101272279) (lf 1080980466318475348) (lf 15101272279) (lf 15101272279)) (node (lf 140204310388927) (lf 7969687071156861091852) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 1053962166686400564) (lf 15503777987) (lf 15503777987)) (node (lf 53332690018337) (lf 1103469878763061256) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 936849888300892192) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 123151745286184) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 963880277192015936) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584129065) (lf 1103486372645683226) (lf 7584129065) (lf 7584129065)) (node (lf 3227993) (lf 7969885260326791331908) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9740205152083120300038) (lf 981879282806915083) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1966257) (lf 9371765739143089799212) (lf 1966257) (lf 1966257)) (node (lf 9003002017000365523092) (lf 9371927884122838220872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023651) (lf 5460866824533992112136) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 819740897712603164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047604256) (lf 117653516058676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909840411) (lf 1053959967663226966) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 1116978477548732444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120437257) (lf 1080990361923141684) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013431976714698912) (lf 1103466580496564236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 855785095410728998) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663461) (lf 1117002666804314152) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712327) (lf 1080976068271767616) (lf 1712327) (lf 1712327)) (node (lf 129207851638955) (lf 1103473179177041956) (lf 129207851638955) (lf 129207851638955)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 1117010363385823272) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432137) (lf 1008926169741606976) (lf 14027432137) (lf 14027432137)) (node (lf 61030076833839) (lf 1103512761730449446) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 918834384642424843) (lf 253969) (lf 253969)) (node (lf 11437512784544503480342) (lf 8043699245025388494892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653068439) (lf 8265096220299510841420) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114800375) (lf 7969885227341442498568) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563860617) (lf 963856087936040988) (lf 14563860617) (lf 14563860617)) (node (lf 55531042086981) (lf 954875276826345524) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 1080987063388242016) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 8191327227616722354196) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225552) (lf 4295393320) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 936859236700815496) (lf 900819987743703094) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927751) (lf 1103475377126588436) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 882809992917844030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 792728653582860428) (lf 1117019159478976552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 139646433263680) (lf 6107619411) (lf 6107619411)) (node (lf 16040943847) (lf 1103512762401538096) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 139646432968715) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 9372026965513663807564) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905573990584) (lf 7453151215494289850380) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 972878685320429704) (lf 981870486714056732) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630279) (lf 1144030862041055284) (lf 1630279) (lf 1630279)) (node (lf 15101321435) (lf 1144050653250650212) (lf 15101321435) (lf 15101321435)) (node (lf 3326235) (lf 7453205266386399789082) (lf 3326235) (lf 3326235))) (node (node (lf 15235113123) (lf 954863182198259752) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995074) (lf 8486511180285328752694) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584145509) (lf 134702523662358) (lf 7584145509) (lf 7584145509)) (node (lf 3293521) (lf 999913478834339920) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074183301) (lf 112155286634507) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622121) (lf 94564711301164) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531272257522516036) (lf 7896161336625625464904) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132506990543024) (lf 1103496271203270726) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7748434236364146507923) (lf 1144034160575987723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 100059853537332) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 9150639019429028773972) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204243271870) (lf 7305631306099873546252) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214830101) (lf 8043744272225569259548) (lf 2214830101) (lf 2214830101)) (node (lf 44535120453701) (lf 123152013983796) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315872) (lf 1103478674856214536) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195179) (lf 7453367399271520305184) (lf 3195179) (lf 3195179))) (node (node (lf 56628540153895) (lf 131948912050216) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 1035937872303685696) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121098313) (lf 1103472079396962336) (lf 8121098313) (lf 8121098313)) (node (lf 3440987) (lf 8781623064364780814404) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 4295393287) (lf 221195) (lf 221195)) (node (lf 3557187619) (lf 963864884029161516) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 9150593976835685220424) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7305586267904576503816) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 954848888546983964) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 126450682822708) (lf 5033746499) (lf 5033746499)) (node (lf 1558295504352788506) (lf 9150621006130030886998) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 8781559983183671934988) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 9150620974244193681436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5973352521) (lf 1117021358502264884) (lf 5973352521) (lf 5973352521)) (node (lf 6913040483) (lf 1103475376589717516) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 936849888703545382) (lf 3408183) (lf 3408183))) (node (node (lf 3288670247) (lf 1008918473160097832) (lf 3288670247) (lf 3288670247)) (node (lf 1827019) (lf 981901273039798336) (lf 1827019) (lf 1827019)) (node (lf 1062978719843958954) (lf 1103489671851704356) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1080983764853276712) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948553) (lf 1117012562409111616) (lf 16174948553) (lf 16174948553)) (node (lf 110621361578709332567834670) (lf 1103490771766001706) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 385031) (lf 109955995140107) (lf 385031) (lf 385031)) (node (lf 101717107859607) (lf 9371864818334892130348) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 8265105227498765598796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8191327221019652587528) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942549) (lf 1035913683047710748) (lf 14563942549) (lf 14563942549)) (node (lf 112713432342723) (lf 1035940071326974004) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 9371981940512506298464) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 882806692101259286) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 117653515960360) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8265060179407863906358) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 1103489670777962516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 909834889216999492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 1144042956669141032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1144040757645852736) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 134704134553680) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 1053954470104891403) (lf 3422724115) (lf 3422724115)) (node (lf 12819194011) (lf 9371927868729675431980) (lf 12819194011) (lf 12819194011)) (node (lf 12691900407449987498056) (lf 8486466160781729382484) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16376496348) (lf 8781316788803793485836) (lf 16376496348) (lf 16376496348))) (node (node (lf 85232590831888008332066826) (lf 1053928081825726492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504451858438) (lf 1035945568885194804) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 17114603743) (lf 9372063008604333998182) (lf 17114603743) (lf 17114603743)) (node (lf 3277089) (lf 7453277323980437848090) (lf 3277089) (lf 3277089))) (node (node (lf 29140078370853) (lf 1035927976698888232) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 1053942375477182518) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098343) (lf 1103496267982045206) (lf 8121098343) (lf 8121098343)) (node (lf 3424597) (lf 7969885257028256448574) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 131948911853579) (lf 188423) (lf 188423)) (node (lf 62126769446953) (lf 1116987273641361452) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 9150539933640156676168) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 1103496271471706186) (lf 811091) (lf 811091))) (node (node (lf 10182981046450943836164) (lf 1080987063388209163) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956063) (lf 100062269456436) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 8486484176279750525014) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 9371909845535072895004) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852103) (lf 1117015860944044084) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025179297) (lf 1103490769484300296) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 882806693040783396) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120685952419553286) (lf 954873077803057192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 1144024264971190336) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160192310947151912) (lf 134702523744288) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3244383) (lf 8191327255104513048646) (lf 3244383) (lf 3244383)))) (node (node (node (lf 42334217805837) (lf 116553870114827) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499315) (lf 1035922479140831276) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 1117002666804543560) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007253) (lf 7010510420318724866056) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 1035913683047612444) (lf 12282159251) (lf 12282159251)) (node (lf 15235326147) (lf 139646432968756) (lf 15235326147) (lf 15235326147)) (node (lf 120410684874907) (lf 9372026971011221946454) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 7969687075554907602964) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 94562295316520) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614661) (lf 1144050653250650164) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772475619) (lf 1103489670241091596) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935))) (node (node (lf 2751766537) (lf 1144026463994478632) (lf 2751766537) (lf 2751766537)) (node (lf 1958111) (lf 1053958868151468096) (lf 1958111) (lf 1958111)) (node (lf 16175177933) (lf 1103500666968145956) (lf 16175177933) (lf 16175177933)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 1117015860944044072) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 1053965465221333056) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584176538450182190) (lf 134702523875376) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2214731789) (lf 119852807749643) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 8634031084182186917932) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 9150593979034708475980) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458889) (lf 1144000075715215388) (lf 12416458889) (lf 12416458889)) (node (lf 117111478853765) (lf 1144026463994478644) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690001951) (lf 1053968763756265572) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 999900282413105174) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 126450682724392) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519691929477130) (lf 9150503894947532996662) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 131407143297191) (lf 1103500665894404116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 909835988728627270) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630814725) (lf 85766202163211) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 819749693805723692) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1117024657037197376) (lf 14430134419) (lf 14430134419)) (node (lf 7583965233) (lf 1103489673596534846) (lf 7583965233) (lf 7583965233))) (node (node (lf 10134659219) (lf 1080980466318344203) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 1035922479141126188) (lf 12752076954) (lf 12752076954)) (node (lf 136903762043093) (lf 1008922871475208276) (lf 136903762043093) (lf 136903762043093)) (node (lf 1720444884563640382) (lf 7231817308207136849932) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698127515) (lf 8265042150715703230492) (lf 14698127515) (lf 14698127515)) (node (lf 14430052551) (lf 1144031961552699444) (lf 14430052551) (lf 14430052551)) (node (lf 17114587351) (lf 1103458883646619656) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 999900282681540634) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 112155286831144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495237412451287052) (lf 9150666024534118629430) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121016361) (lf 1103472078994309146) (lf 8121016361) (lf 8121016361)) (node (lf 3408215) (lf 8191291221909447508030) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740061023700435124228) (lf 94562295316491) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494649641645491159056) (lf 7822239236948668891180) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330671253) (lf 8486466154184659615816) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023669) (lf 1103503968455868496) (lf 2023669) (lf 2023669))) (node (node (lf 10537312389) (lf 1080992560946429963) (lf 10537312389) (lf 10537312389)) (node (lf 17047216310) (lf 1116992771199516724) (lf 17047216310) (lf 17047216310)) (node (lf 16711950553) (lf 8486511197877514797142) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 7674638245168773726220) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 8486511165991677591580) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964745) (lf 131948912345140) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709890896033) (lf 1103503963624030216) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326257) (lf 999900283352629284) (lf 3326257) (lf 3326257))) (node (node (lf 15436406946) (lf 109957874253864) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 1008918473160097856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630363545429098538) (lf 1103492970118201376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375457) (lf 8191327260602071187536) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293049477) (lf 6711312395) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 1144008871808335916) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 9150620998433449492552) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 891813890416492552) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 774704902110019612) (lf 10805764245) (lf 10805764245)) (node (lf 14161633475) (lf 981894675969933364) (lf 14161633475) (lf 14161633475)) (node (lf 990912328639266970) (lf 9150593986731289870426) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 963864884028997672) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614601) (lf 963870381587300406) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772442787) (lf 1103500665357533196) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 7969885243834116915238) (lf 3547567) (lf 3547567))) (node (node (lf 90068884478223274941366282) (lf 1035944469373550632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 981902372551442496) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1103478676869480486) (lf 1957999) (lf 1957999)) (lf 3506539))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 15771984035) (lf 1035945568885194792) (lf 15771984035) (lf 15771984035)) (node (lf 12396716473473078755344) (lf 1080981565829988416) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856897071) (lf 1103496269055787046) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112161729912964) (lf 136347495333899) (lf 112161729912964) (lf 112161729912964)) (node (lf 11437260579116744491030) (lf 8633977040986658373676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631495) (lf 9372026963314640552008) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 7674728314962298044424) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458903) (lf 900805692213329948) (lf 12416458903) (lf 12416458903)) (node (lf 46734412161093) (lf 1080973869248479284) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853149) (lf 9372026973210245202010) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7453367392674450538516) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293649) (lf 1116987273641295912) (lf 53330676293649) (lf 53330676293649)) (node (lf 119311039013001) (lf 1116992771199598646) (lf 119311039013001) (lf 119311039013001)) (node (lf 1603336999258325028) (lf 1103469879568367636) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342661) (lf 936849888971980842) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106663500726404) (lf 3219847) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577765) (lf 139646433263656) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 128649974808640) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 1103496269726875696) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 128649974513675) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 9150621000632472748108) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437688) (lf 7010429357724455305228) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 972865490509791368) (lf 918820090991345692) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 954873085387358340) (lf 1053958868151468084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 12913288357932669026334) (lf 1144042956669141092) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3244315) (lf 8191327228716233981974) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 100059853537320) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 9150548930943806783542) (lf 14698504387) (lf 14698504387)) (node (lf 1108012517094375590) (lf 1103473178237517846) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211601) (lf 936859785516154954) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 963864884029063212) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 8486421118188385828936) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507124990128) (lf 1103503967650562116) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 119853479051275) (lf 14161207443) (lf 14161207443)) (node (lf 434221) (lf 9150638997438796218412) (lf 434221) (lf 434221)) (node (lf 136903762043081) (lf 1117009263874310228) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310257855) (lf 8191048000041778364428) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 8265096193911231774748) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909063) (lf 1080983764853276724) (lf 15503909063) (lf 15503909063)) (node (lf 53332689952801) (lf 1103472077786349576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 7674701306558673305632) (lf 3309863) (lf 3309863))) (node (node (lf 11074289796) (lf 6711410728) (lf 11074289796) (lf 11074289796)) (node (lf 121509793849485) (lf 981894675969933376) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121000009) (lf 1103489671180615706) (lf 8121000009) (lf 8121000009)) (node (lf 3277145) (lf 8781541999571487998020) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004101) (lf 94564711235595) (lf 13490004101) (lf 13490004101)) (node (lf 16107577516) (lf 900814488306450476) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834291348) (lf 1008916274405441608) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023635) (lf 7674476113383164837896) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 85766202261532) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 119852807749684) (lf 1597507) (lf 1597507)) (node (lf 1558297154224275530) (lf 1080981565830103126) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 1144000075715608604) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5973286981) (lf 1117019159478976564) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976446263456) (lf 1103469879031496716) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473717) (lf 882806693175001126) (lf 3473717) (lf 3473717))) (node (node (lf 22542605918217) (lf 1144024264971190312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827025) (lf 1117004865827602496) (lf 1827025) (lf 1827025)) (node (lf 1071986469458690250) (lf 1103475378200330276) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1144031961552699432) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 119853479051328) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 1103478677137915946) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385041) (lf 954863182198259723) (lf 385041) (lf 385041)) (node (lf 101717107957927) (lf 918828888695078956) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 8486457149184428113996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 8191246156226359771144) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139159) (lf 981870486713958428) (lf 14564139159) (lf 14564139159)) (node (lf 55531042021381) (lf 981896874993221684) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832804045) (lf 1117015860944076896) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 828747003898052630) (lf 3326223) (lf 3326223))) (node (node (lf 15100813469) (lf 109955995041832) (lf 15100813469) (lf 15100813469)) (node (lf 972888033719779464) (lf 9150485880549023481910) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449927719) (lf 1103478675661520916) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 891817192172601406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 1144040757645852712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151123) (lf 1053968763756265536) (lf 5839151123) (lf 5839151123)) (node (lf 17114718443) (lf 134703329247300) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 981896874993221643) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 9150548925446248644652) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769417) (lf 9372062994310682837068) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007277) (lf 7674512144379207122956) (lf 2007277) (lf 2007277))) (node (node (lf 972878685320413320) (lf 1008892084880932892) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 56630687899719) (lf 981902372551442484) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202833862875) (lf 9150639029324633423974) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 7969714100451206758426) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 963870381587218472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 8121016421) (lf 1103486372377247766) (lf 8121016421) (lf 8121016421)) (node (lf 3342673) (lf 1071971072872398928) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 119852807553035) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688745) (lf 1035922479140732972) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522515988) (lf 8265096218100487585864) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974947) (lf 1103500669249847366) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 123152013983751) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 900819985864507444) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930389) (lf 9150666041026793046100) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 7453205258689818394636) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214830093) (lf 8265105201110486532124) (lf 2214830093) (lf 2214830093)) (node (lf 48933166964805) (lf 1035951066443415604) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025212113) (lf 134702523547656) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 88858040197222780681601030) (lf 136347495432232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1053952271081603136) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121098281) (lf 1103473178908606496) (lf 8121098281) (lf 8121098281)) (node (lf 3473755) (lf 8781560015069509140550) (lf 3473755) (lf 3473755)))) (node (node (node (lf 352267) (lf 4295393291) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 981879282807078956) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 9371954905720602493000) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 963856087935942684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13356277955) (lf 128649974513716) (lf 13356277955) (lf 13356277955)) (node (lf 122610379350171) (lf 9371981935014948159574) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 6051207677487115059220) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 9150666010240467468316) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 1144042956669141044) (lf 48933703852041) (lf 48933703852041)) (node (lf 7181475939) (lf 1103478675124649996) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 972878685722574886) (lf 3424567) (lf 3424567))) (node (node (lf 2751782921) (lf 112156897542184) (lf 2751782921) (lf 2751782921)) (node (lf 1958091) (lf 1008922871206674496) (lf 1958091) (lf 1958091)) (node (lf 16175177963) (lf 1103490771363348516) (lf 16175177963) (lf 16175177963)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 3020201997) (lf 1117012562409111592) (lf 3020201997) (lf 3020201997)) (node (lf 16175079633) (lf 1144034160575987776) (lf 16175079633) (lf 16175079633)) (node (lf 13503521126143666995246) (lf 1103500667370799146) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 385055) (lf 112155286831115) (lf 385055) (lf 385055)) (node (lf 135802102669479) (lf 7896161321232462676012) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 9150548943038434689100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 5534689831825006821388) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416360585) (lf 1053928081825628188) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853827) (lf 1053954470104891444) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034775) (lf 9150666047623862812768) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 909828289865531414) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 119852807651368) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 918834386253217846) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 1103490770289606676) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 936856486981271620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1117024657037197352) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1080992560946430016) (lf 14295916691) (lf 14295916691)) (node (lf 7584211025) (lf 134704671424600) (lf 7584211025) (lf 7584211025))) (node (node (lf 5570207763) (lf 1080976068271767563) (lf 5570207763) (lf 5570207763)) (node (lf 12013887643) (lf 1008900881242652716) (lf 12013887643) (lf 12013887643)) (node (lf 12691900407449987481672) (lf 8855401042256591503444) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2089087) (lf 5682272791614206427148) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 1080949679992602652) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736550504384708614) (lf 1053959967663112244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 14967070935) (lf 9150666053121420951658) (lf 14967070935) (lf 14967070935)) (node (lf 3326241) (lf 882806692369694746) (lf 3326241) (lf 3326241))) (node (node (lf 55528357437477) (lf 1053942375476805672) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 9371981917422762115126) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584145481) (lf 1103500666028621846) (lf 7584145481) (lf 7584145481)) (node (lf 3473749) (lf 8191246185913173721150) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 139646432772107) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 1144008871808237612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 8043744296414825070664) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 1103500669518282826) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 1144037459110920203) (lf 10537312403) (lf 10537312403)) (node (lf 69823216672815) (lf 1035927976698888244) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711885013) (lf 8855419057754612645974) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 8265123215508996046876) (lf 121506840682651) (lf 121506840682651)) (node (lf 5436416071) (lf 1144037459110920244) (lf 5436416071) (lf 5436416071)) (node (lf 123710025113761) (lf 1103492968507588616) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 891813892295540772) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 963880277192015912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 954875276826345536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 1103486373048336416) (lf 1925227) (lf 1925227)) (node (lf 3277151) (lf 8781623065464292442182) (lf 3277151) (lf 3277151)))) (node (node (node (lf 80999653353768227677749252) (lf 117653515960331) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 1053936877918748716) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1144024264971419720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 1080949679992406044) (lf 14429642899) (lf 14429642899)) (node (lf 13624729795) (lf 918844280247222324) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867210) (lf 9372062999808240975958) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 7231844334202947633172) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 900814488306286632) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 900819985864589366) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007363) (lf 1103490769752735756) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7969849215037097885734) (lf 3408193) (lf 3408193))) (node (node (lf 3288670217) (lf 963886874261880872) (lf 3288670217) (lf 3288670217)) (node (lf 1071978771065159878) (lf 1080980466318344256) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177901) (lf 1103503965503078436) (lf 16175177901) (lf 16175177901)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 126450683117608) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 1080987063388209216) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090855) (lf 1103486374122078256) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473613) (lf 123151745286155) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 8855392013067104190508) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1035940071327170636) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 6124985642184786214924) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942537) (lf 819740898383806492) (lf 14563942537) (lf 14563942537)) (node (lf 117111747289221) (lf 963886874261880884) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825498701855) (lf 1080990361923141732) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 7305766419586253045782) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 128649974415400) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519691862294538) (lf 8265096208204882935862) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 135805189808295) (lf 1103503964429336596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 936857586492899398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 918820090991050763) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 94562295382060) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1144046255204073536) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792661942320) (lf 1103500668712976446) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403094675) (lf 1144030862041055243) (lf 10403094675) (lf 10403094675)) (node (lf 11946770586) (lf 1080958476085919788) (lf 11946770586) (lf 11946770586)) (node (lf 14564384981) (lf 8855446078252865290324) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563509310) (lf 7305604284502109274124) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119857237680274) (lf 900805694092541980) (lf 119857237680274) (lf 119857237680274)) (node (lf 15503794375) (lf 1008926169741606964) (lf 15503794375) (lf 15503794375)) (node (lf 1144037465621479638) (lf 1103463281693196296) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162407) (lf 828753601639006240) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 116553870213160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082885) (lf 9372062982216054931510) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912811049) (lf 1103473178505953306) (lf 6912811049) (lf 6912811049)) (node (lf 3424599) (lf 8191327250706466537534) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 918828887084204043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450156) (lf 7896026213243641315372) (lf 1450156) (lf 1450156)) (node (lf 9003002018649834406084) (lf 9150548940839411433544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007267) (lf 1103512764549021776) (lf 2007267) (lf 2007267))) (node (node (lf 14295474325) (lf 1144046255204073483) (lf 14295474325) (lf 14295474325)) (node (lf 4362592289) (lf 109955995140148) (lf 4362592289) (lf 4362592289)) (node (lf 16711885001) (lf 8855446079352376918102) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 882806691430170636) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 9150593952646429409308) (lf 88521223348365) (lf 88521223348365)) (node (lf 4899528713) (lf 136347495727156) (lf 4899528713) (lf 4899528713)) (node (lf 123709622460577) (lf 1103512759717183496) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277107) (lf 828755801064947750) (lf 3277107) (lf 3277107))) (node (node (lf 126456052375714) (lf 1035937872303685672) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 112156897542208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630363545428901930) (lf 1103496268653133856) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408225) (lf 8781650096957661364312) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479093893) (lf 126450682724363) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 7527172396562072010796) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 9371981927318366765128) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 774704904525938716) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 1008916274136809524) (lf 15235375299) (lf 15235375299)) (node (lf 999919527894007962) (lf 1035947767908565082) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7969732111551181389844) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 981879282806915112) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125705) (lf 100062269538358) (lf 119310502125705) (lf 119310502125705)) (node (lf 1053968771877191842) (lf 1103503963892465676) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3178821) (lf 8191246172719034187814) (lf 3178821) (lf 3178821))) (node (node (lf 10994736874783047434250) (lf 1080980466318344232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192781) (lf 1008923970718318656) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 134702523793446) (lf 62129856929895) (lf 62129856929895)) (lf 3539307))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 128654404575394) (lf 1053959967663112232) (lf 128654404575394) (lf 128654404575394)) (node (lf 12396716473473078722576) (lf 1117010363385823296) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574767) (lf 1103500667102363686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112161730035853) (lf 139646432870411) (lf 112161730035853) (lf 112161730035853)) (node (lf 11437512784544503578662) (lf 9371846803936382615596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 9372062992111659581512) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 7969876220142187741192) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942551) (lf 918820090991247388) (lf 14563942551) (lf 14563942551)) (node (lf 55530505183301) (lf 1117002666804314164) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 9372063002007264231514) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808796176) (lf 1144008871808172072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972891882211819716) (lf 7822320307239519846454) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1892455) (lf 1103472078591655956) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 936849889374634032) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 1053968763756265512) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933443) (lf 131948912345152) (lf 5704933443) (lf 5704933443)) (node (lf 17114734831) (lf 1103500667773452336) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 131948912050187) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 963864884968865836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 9371981929517390020684) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 7231790286609372577804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972878685320429716) (lf 954848888547180572) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 954875284410613892) (lf 1080980466318344244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12913288357932668993566) (lf 1117024657037197412) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3277083) (lf 7231844337501482516506) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 900819985864507432) (lf 15235080355) (lf 15235080355)) (node (lf 15772377291) (lf 9371909859828724056118) (lf 15772377291) (lf 15772377291)) (node (lf 1108016365720617126) (lf 1103475377260806166) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244369) (lf 999910180299456586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 3489988619) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 981879282806980652) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 9150503904843137646664) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 1103512763743715396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1053962166686400523) (lf 12013756563) (lf 12013756563)) (node (lf 434205) (lf 9371999926323713490988) (lf 434205) (lf 434205)) (node (lf 14564384969) (lf 9150621005030519259220) (lf 14564384969) (lf 14564384969)) (node (lf 140203773386943) (lf 8781343810401557757964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946378261) (lf 954848889621086236) (lf 1946378261) (lf 1946378261)) (node (lf 1035945575462789314) (lf 1117012562409111604) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332287299617) (lf 1103473177297993736) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 7969849211738563002400) (lf 3326247) (lf 3326247))) (node (node (lf 11544076420) (lf 126450682822696) (lf 11544076420) (lf 11544076420)) (node (lf 130305886871693) (lf 1008916274136809536) (lf 130305886871693) (lf 130305886871693)) (node (lf 8120999977) (lf 1103496268250480666) (lf 8120999977) (lf 8120999977)) (node (lf 3359067) (lf 7969930296323065118788) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13422895236) (lf 1053936877918584843) (lf 13422895236) (lf 13422895236)) (node (lf 1466419) (lf 918828887084367916) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8486511190180933402696) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 6124985639985762959368) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 900805692213231644) (lf 47832447049751) (lf 47832447049751)) (node (lf 4765294659) (lf 123151745286196) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224275482) (lf 1117010363385938006) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 7674755338759085572108) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 8634112140179386712092) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166948361) (lf 1144040757645852724) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013430876934635680) (lf 1103472078054785036) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506485) (lf 891813892429758502) (lf 3506485) (lf 3506485))) (node (node (lf 2751782949) (lf 954875276826345512) (lf 2751782949) (lf 2751782949)) (node (lf 1958097) (lf 1144026463994478656) (lf 1958097) (lf 1958097)) (node (lf 1071986469458690218) (lf 1103478676735262756) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 3020251173) (lf 119853479051304) (lf 3020251173) (lf 3020251173)) (node (lf 16174948557) (lf 1035947767908483136) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 134702523826218) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253963) (lf 1008906378532012043) (lf 253963) (lf 253963)) (node (lf 105015777091751) (lf 8633995055385167888428) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 8855392030659290234956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 7969930263337716285448) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805747849) (lf 1008892084880834588) (lf 10805747849) (lf 10805747849)) (node (lf 97926090784102505085681668) (lf 1008918473160097844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 1144037459110953056) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 828753600967917590) (lf 3178773) (lf 3178773))) (node (node (lf 15033704604) (lf 112155286732840) (lf 15033704604) (lf 15033704604)) (node (lf 972891882211819656) (lf 7896125297933001785398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 6912794663) (lf 134702523645972) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 936853188446388286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 1080992560946429992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 1080990361923141696) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 134703463465030) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1008918473160097803) (lf 1543675923) (lf 1543675923)) (node (lf 12819259563) (lf 8634058105779951190060) (lf 12819259563) (lf 12819259563)) (node (lf 12691792317210438565960) (lf 8265105231896812109908) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007261) (lf 7969660049559096819724) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 85768618377244) (lf 1269787) (lf 1269787)) (node (lf 12027664485213765386246) (lf 1008923970718318644) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321431) (lf 9150666050922397696102) (lf 15101321431) (lf 15101321431)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 1008906378532012072) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 9150593966940080570422) (lf 44535388921925) (lf 44535388921925)) (node (lf 6913040457) (lf 1103489670912180246) (lf 6913040457) (lf 6913040457)) (node (lf 3375445) (lf 999917876880851032) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 123151745089547) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 1053936877918650412) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531270608053633044) (lf 954873078876897352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974931) (lf 1103503967784779846) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 123152013983755) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 954863182198259764) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 9372062998708729348180) (lf 15101272277) (lf 15101272277)) (node (lf 140203706269886) (lf 7969714092754625363980) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1946329101) (lf 963856088875843612) (lf 1946329101) (lf 1946329101)) (node (lf 4899528773) (lf 1053965465221333044) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212065) (lf 1103486371437723656) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867))) (node (node (lf 88859811084653856798556166) (lf 139646432968744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1080973869248479296) (lf 130306155323533) (lf 130306155323533)) (node (lf 7583899689) (lf 1103475377931894816) (lf 7583899689) (lf 7583899689)) (node (lf 3490139) (lf 7969930297422576746566) (lf 3490139) (lf 3490139)))) (node (node (node (lf 614411) (lf 109955995041803) (lf 614411) (lf 614411)) (node (lf 3691405331) (lf 1008900880973955116) (lf 3691405331) (lf 3691405331)) (node (lf 47834326425623) (lf 1035937872303915080) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019663920054450) (lf 828752500516749320) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777044239291965446) (lf 1008892084880736284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 131948912050228) (lf 13624713411) (lf 13624713411)) (node (lf 121510733373595) (lf 9150639020528540401750) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 7231817312605183361044) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 94561490010152) (lf 2214846487) (lf 2214846487)) (node (lf 5436416009) (lf 1117024657037197364) (lf 5436416009) (lf 5436416009)) (node (lf 7181492323) (lf 134702523580428) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 999900283486847014) (lf 3522871) (lf 3522871))) (node (node (lf 26940786647049) (lf 1035940071326973992) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827015) (lf 116554944118848) (lf 1827015) (lf 1827015)) (node (lf 15906726093) (lf 1103492970386636836) (lf 15906726093) (lf 15906726093)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 123152013983784) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085556937) (lf 123152013983808) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541573166) (lf 1103503965905731626) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9961448981879765155846) (lf 116553870213131) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 105015642841255) (lf 8043735273822407524396) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 9371909871923351961676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 5682263784414951669772) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563844233) (lf 1080949679992504348) (lf 14563844233) (lf 14563844233)) (node (lf 117111747289283) (lf 1080976068271767604) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 9372026976508780085344) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 936849887629803542) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 123151745187880) (lf 2886000675) (lf 2886000675)) (node (lf 12175256454401242972170) (lf 8486421108292781178934) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 127008828350631) (lf 1103492969312894996) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 972885284000301124) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 1144046255204073512) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1117021358502264896) (lf 14698602707) (lf 14698602707)) (node (lf 7584210993) (lf 134705074077790) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 1144026463994478603) (lf 1812127763) (lf 1812127763)) (node (lf 12752142506) (lf 8486511174787770613804) (lf 12752142506) (lf 12752142506)) (node (lf 123709622509781) (lf 9150548947436481200212) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826438225983) (lf 6125012663782550487052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537361555) (lf 1116978477548437532) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497987) (lf 1080981565829988404) (lf 118210990497987) (lf 118210990497987)) (node (lf 140202699612375) (lf 9372063010803357253738) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 891813891624452122) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 1116992771199516712) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495239061920104516) (lf 9150639002936354357302) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584145449) (lf 1103503964563554326) (lf 7584145449) (lf 7584145449)) (node (lf 3490133) (lf 8781541996272953114686) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 94561490010119) (lf 581639) (lf 581639)) (node (lf 91882494582086001678942224) (lf 819749694476828716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237829) (lf 8265105225299742343240) (lf 121510599237829) (lf 121510599237829)) (node (lf 679987) (lf 1103512764146368586) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 131948912345099) (lf 14295408787) (lf 14295408787)) (node (lf 11732417495893667069982) (lf 1053942375476805684) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904298930377) (lf 9150566962934502342742) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 9371927859933582409756) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 126450683117620) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709890961617) (lf 1103496267042521096) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 936849888569327652) (lf 3244337) (lf 3244337))) (node (node (lf 127005875298467) (lf 981894675969933352) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 963882476215304256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 1103489671583268896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 8781650087062056714310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000833945388945089052676) (lf 119852807651339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 1080958476085624876) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 8634112164368642523208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 7010555456314998652936) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429905047) (lf 1116978477548240924) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 954873077803057204) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253867162) (lf 8486511200076538052698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 7305631310497920057364) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 918828887084204072) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 918834384642506806) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504007331) (lf 1103492968776024076) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 8781505954281794551846) (lf 3506497) (lf 3506497))) (node (node (lf 1400875) (lf 1008922871206674472) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1117009263874179136) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 1103512761596231716) (lf 15906480301) (lf 15906480301)) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 128649974808616) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898653896) (lf 1117015860944044096) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735787) (lf 1103489672657010736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957261) (lf 6711410695) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 9150539918246993887276) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1117004865827799116) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 14564139169) (lf 8264961085922410414108) (lf 14564139169) (lf 14564139169)) (node (lf 954875284611965122) (lf 1008922871206674484) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 69825364451415) (lf 1117019159478976612) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 7969849206241004863510) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 131948911951912) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 954863183272247350) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365720846534) (lf 1103512760522489876) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457357) (lf 972886383511928902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 954848888546885643) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 900814488306352172) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1144050653250650176) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 1103490773510832196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 1053959967663112203) (lf 14161191059) (lf 14161191059)) (node (lf 532533) (lf 1116987273641754668) (lf 532533) (lf 532533)) (node (lf 123709622509769) (lf 9150593983432754987092) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884026638398) (lf 7453178237092054122508) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 119853479051316) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 1103464381204840456) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7674593220167616217120) (lf 3211559) (lf 3211559))) (node (node (lf 94569074278532) (lf 117653516058664) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 918844280247222336) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121098341) (lf 1103475377529241626) (lf 8121098341) (lf 8121098341)) (node (lf 3490135) (lf 8781623061066245931070) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16107577516) (lf 8043600165833586163756) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834406036) (lf 8265123239698251857992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007251) (lf 1103503968992739416) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 774704900767809564) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 112155286831156) (lf 35738356162593) (lf 35738356162593)) (node (lf 9150593986187843240136) (lf 9150593984532266614870) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3285391) (lf 909828289194442764) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 9371954881531346681884) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852101) (lf 139646433263668) (lf 48933703852101) (lf 48933703852101)) (node (lf 1013431976714764496) (lf 1103463281961631756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309875) (lf 828759099599880230) (lf 3309875) (lf 3309875))) (node (node (lf 15436529831) (lf 1053952271081603112) (lf 15436529831) (lf 15436529831)) (node (lf 8707854109071898083468) (lf 1035940071326974016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1630361895557480490) (lf 1103500666699710496) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 128649974415367) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 7822320301741961707564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 8855491107652069310536) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 936849886690279432) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376981) (lf 9150359765465805717532) (lf 12416376981) (lf 12416376981)) (node (lf 8338874188302428700867) (lf 109957874253876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305051) (lf 1117012562409193562) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013061) (lf 1035927976698970166) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778806341) (lf 1103512759985618956) (lf 6778806341) (lf 6778806341)) (node (lf 3195205) (lf 8781559997477323096102) (lf 3195205) (lf 3195205))) (node (node (lf 11611234467) (lf 1117009263874179112) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192777) (lf 117654455763008) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 1103486373450989606) (lf 69826572574827) (lf 69826572574827)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p33622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205439c4713902a1c4a3f2c82321691b4e41186d28f27208c3ff477b90461e4a3bcc77b0ef11d463bd87508fc71f943f147cf8fca1f3a3dfc7e50f7d1ede3f287b68f431f943d047f390161fe23cfc80b0f3d1fb640587ec8ebb20ac3ae47f190561fca3b9c773100d1f663b987f08faf1dcc3ec47ad8ee61eb23c2c7730f091b763eb86dc8fab1f5c402473b8fae1cea138c80304e11f1640187d48eff200c3e2473390061cca36bc8250dad1d7e412877e8e6f209439b4659902619623aec80d0cb109c63ae82708dbb1d7c13840178dba005a36cc6d9002d1b5e36b80168da71b4c00b46a381420144351505980aa4162836c0b700a641b287cc68d20911aa633886a888bf19cc22f44658ce61192230c67308c11176339845c88c719cc23146a58ce21a92353c6710d4d43de3469026a14b1cc40c346a3a14a016a2bcc57900491316262868f0d4543d62fb83d48ee341e43b850f3886e13ea878c5f1045d1e663b98798a1df10641ea472190461c823a2c069013a084c01980748dc3005c3708744a1db02bc07450eb8b063362874c021064d439e0118326a1cb066c0e250e381e6032a870c4930b1611b45028ce10b8e33aa86fc33f0925437602080668e130fbc2d440978e12025a86dc4d90acd420e84180788e37034438ac8030e291c1e028809700a21c1c40a871b217603a286cc2df030d435e20e864aa1ab1e1c37650d38e461e2282cc23d20b143463c48795904a1e52381c051012e1c0c41186ed00be001c0e34a3780a228da83bc09720ee03aa51bc05d00120cba517ca29145e182451b50cf86c61002866c53f080d432e0148078a1931bc43a646db81461b6a862c05105d64312863c051218b0d5c19850c1a182025a861c7a30805430638386f100bd1c363868096a17f014407550bd8bae0e7285dc28103b142e62a28494a16f1bc43d346db83ea0d7402886daa16b1c0c04b41c7838e073a407c827101e1962859c05103ca00b402d50b18de21d5a857c051005e0da402e50ad85be096a855c545080d1d3e3eb874e8f0320543c050a9833a08ba3c8c7730f21420e8418096a14f011c10e81bf833a06fa382c705012d125604b8407092a1c0a852d089030d41c60cd9070a147014404c807500ba428637886fca13f10ac28a84e6a13b109422541f980da07e284dd0790e6142663d687730e01425e111825ca0fb088c83e46e38dc61eb2370c7d70dc11b9e37387b6a03f407c2a55095905a1f2641387c8a127152c80f86a09037207440d470b8e16025a848c7bf0fca20ca3d8c8270f61423e34085190d7920a6415882920891d264118748a11b295415f8a7aa117065c2c981d48e8320543a050898e621bc640a86f08eab014c04b907701e11d2e3a5875504ad1bee41286faa0af415c12b50618cb241843f3507d808e020239fc06d00aa065c83e81fb0e7e421e412874aa10b015483e50838e06208c37c5075807a0202560c03d007e05a239ec5ff15811b963c886e3812e1b9438646d58e7a1d1436a86e30dda1e3c83a478b8e0e025a36dc0970e061c1c36a86db0dda1e2c83ad07500bd420640a878aa0ff1d143eb878ea0fb065c0e7507b85d611c419a4755904a1d5236fc6df012d41e640a871aa0ef1c6c40a87068dbf1b7c38447598dc61d6283ac009066141ce0ae90528e2f208c38b505580b6025c82a86eca0e30a3c0ec472790061c9a837c1b719b11c763c3872c8dbf1b7c38e80e8a0cb419439e506d82ea03a2835c8230e791c8e41287228f0f208c3c350698e5a06223a1c71d10061d0a833c71720cb208c37650638e5e1c464128710a0c320ac406505f8dc61d1282ec82d0feb209c3fa505b8152061a0e3c745012e1b8c38541c18382006c0e35059832e073282bc0970ea641564118702a0a70114040505183360762827c19b03b53fe60218ff8a09b0fdc1ea504b8cee1264350476f8c461b2a374c6730632143422e41a78dd21dba0d2c1a5034e19ba824c67109a21a8a823c7b70d421b9e373881e8dd71bac41450458cee1af23b0c8270ec11bae37588170d41410e33b86a08387011c0e150418d061af23b4c82b0ed140fe2a487b1104e1f7281ec18101ba059281dc42b09cd40e6339842f097a143c06e845ea06f29c481ac2bf149540ce1fb8642a0631094226502f8d1e13248134811902219623d9c81d0f6540b634586caa057012c0e150298f5e1f1e41587c6a04f19c4351502588ea1ebc3dcc82b0f71408e15c82bb04f2081a3b1c81d0ec515f600f80210af940862a4901f903620743ef501d8d060b3c143501b893a4066211844aa02f00640108320833f067c0ce82bca02b0af4809c19d040d40468088e8f06aa3a2a808c36b06b23a22000c009000a00041a9846d065e03ac807c78d201b200c38e500b833e0684337500987e6190a803c0bf08811aa634686a88fa3208c3e850058a120f7a355c4d70d55400e2fb86b2a00319c43554fff8ce21a2c3534ffd8f0e125641187a2891f1254332848e8ab7156c3594ffb8a9a1aca7fcc38100cd3fde28886b28fd3209c3f44ff58bee14243594ff3872a13aa7f8c6bb1fdf205c7f6c82b10513fae332865f0556136c3534fe9819204f265ecfe9197a127c66e4fe9894612a465a4fe78cfa1a827f2cbf505822a727f1c433086a00927f0c1a303c13f7e28a842b09c9) (ReplayFast.packedGroup 6 0x4a063db844aa4ff1edc32c527d8a220f6a93dc4c7092149e6265845ca4ef1ac411752758d32437a939c507096e470a938c6190faa1c2a937c39509c949b625d926b8d1e409a934c3950bbd499e21884faa4cb071411852638f6e207c7f352618a62158292fc51709cd4976014805d2142200a92dc50b24b306340b352578d1e1a9a92ac7f9105d494e30f8646a4a31a3c26486a69d9f0514767524f8346076a926c36903e6160c4ed524ba15e419c0745249809202124f3c9f913ce0c1c4e95247835206ac33752458cde06ac15e524380da08d4385524180aa064c369523f8b260cca91ec0b720ed149e2a08526a477086c04252398cfe1aea414c829102d48de21284e6a35310dc8d452358ada1612919c3b1075e3a9a791d163065d194684a84e685173c8c2c68f10850b0a14328828a8e97175c3a55231805248be1d88076a45b138c1cb522b82ea04c605b8130a453428403a5227814a41da87fc03921fd48962eb8616a447112425752218dae1bba83bc05320ed432686481f8a43f013c012521d8aea1a6c337521b8b160cc290cc1db0036019a90bc63904b5485606080f8a4270b2c0fb82b68c9b1f3c41987cd0fe617fc2ec864d0d7148461589128a41f144403f816aa41b4824905d20b1342170c5ae520b8b9a16fc4cc520996de267c2e38b5aa40f00f404252059fda1ae2901c4db20014806211849b089947ee21191faa3ff126c8fec519211e152c3f18832a3f7126c847844d23f31ecc41751f789b6142c2b051f58a0e1aca8f9c50708b947c634886a4a3df17fc35d46e988621ba28f6c43108b947ae2f686b2a3d3199481351e78ace0f942b051b98be21aca194d1b907750c7e18f801d0651479602483c305de0c828f1c3e10abd47863cf83baa3bf145c2a551dd9032410a8edc30b0775476621187b10895475e2188462a3ab04ec0b451d38f3a1f728e8c0f70d3a125a8e7c69d054947368dc85dca39710bc23051c9a012157a8e3c41d0acd47163d9844aa38710bc22f51c184060af22eec5ff0bb946fe33086b2a37b0b2c15c51bb8a060e8c27a51b98fe21e6a8dbc7b10a3246d63ee8548a3671a7407b84bd092146c60228082a35f145c27451ad90321a828d5c505235304ec27b51a787ee15228d2c43109e9468e06e845ea3430fb4364519f8406179a8cec11902c9228e10182b690fb21f415f88a2a3371e7c3e6519980de01a48ca519780de01b48c5519587fa0ee28c9c6c50571464684f918f8f96463640d86a0a31715b42ef5189884a13aa8c3c0550f1e420482f878b001a073a8c2c06f0fc9460e28184faa237061c88d8074a3030124041517f809607128bec6fb0f113b6e052809901463b6a8bdc1f522f30bac1ae91778662435402f517580a611c483d900f01e145ce0188053013645bc40391718e2e1be28b7c14900e90b5e11c82df05ad45b601780a303ea0da402f516b8ae617928b4c09d076600d403c51678a1605aa8b2c02f06a20cc48b1d0d500b9458627f8509027a0064041515f807a020a8aec5f707b9456e31a858b0c29456603a911b0311455e21b84ff0a5213d28aac09f006a0ed403c474b841606543a551538dda017a2abc5570d654546016805ea29f00a40a18076a29b15ec2bc514b8a1a452633986b2a28f143c35942f985f20bdc33750cf844e433a8a2c46b01d5450e3fc87cb09c93c560818f14a283189c364513f884a1392859c193216641940e6513d858a034289dc02906c60ed489cc05d226f428403b51358bde17aa899c3b5080544c62f6861f0bd144be120878aa25b15540c7512b8be61aca894c2db04e60af2893c2630bea08c2112c2250bd606840e25125897210bc37451238a8e1002890c2e7065d447e05d80f8a23b062403b911b8df61cba88cc1cf002a0cc288bc7130df944561b6854700c642240c4510f8e261bec8875113876a01da888c02900b5443e06882c500e944362a381888e8703ac3a181d4a21703ac8068016a2130bb4190510780460c8a882c6710d65426e2a1846b0312426c075510388e203c2834c7e520d1430e3f290c2a203160c0de50ff8892034a38ac715002d43f611486b2a1f71bc402f50ed85ce0cc2867c3cf01091d2e11a874b03f51b1e36382daa1971efc32c482780ea209c37e50bf8de2018a85ec3cd010942d61768324a15b057c35950a385e60bc4337508b808e08a41e98084a107016c83fd06720d920ae34a85310d91209e378805a904b1f8c2a44823a0fe0cc240ec0692105071e02a81c68db701bc36d46d580ae1b5240ac0a5219d204e11c90ac902301bc85e480d80ae422a405c0692145201e0b790ec900b05bc85f480380d2432a39fc23d0e7d1aae33886aa80bf014402f405b80a2016a030c05100c10176028805c80c70144031413180d604c20e6c055039901e6034807883f701b40fd413380d604ca09ac06b02690cc602b833080eb01a403a439980de0e62197c057065d0cd602b83348667015c19941d180aa07420eac05503a9073e02a81ce83a701540e940f180a603c2075c05301d503b602980ec81df014c07740e980a603a21cbc06f072d0e6e037839a80ef01a403b47ff87fa0eda0fec06d03f90e76037839c898b19c426247f9903a20423dec81d0f791db640e876c8fd720743f5479d904e1e7236cc8150db11f0e40a87c28e73)) (q (ReplayFast.packedGroup 6 0x235c7a788c5a32e1fec3d08583077522fe10b83b909d21d441d68893010e021400d801d0756081c45dc6b1113304ec27b866d0579211642281b703662192449c5f5057e229a433c2c510cd21e6358886e89d30ee410b851309d1211642881b91089210e2c985a910f913a616382c510ce13a442185f5106d13a63a886b100d601bc034889310ca465c3fd87a10f9e0eec27483010616218c43c885e91271d44358806b00de01a42fa88d7232e1fec3d087cf077613a4180830b119222ec43cc43101ba118a433c8db0bea219a434c3fd0a910ee610b83b90be2213615f82c510b50ee61dc82bf1149211e03788bf1fbe231a3f8c2c7058a20da1dcc75100de01a415f87f1108e1fec3d0919907760ee41fb886907f62132437c4cb0abd21a63a887f1057e211c3fd87a123321fcc41887cf00d601bc28988ab09d217fc35c889d11361a042948898908f01bc03691970bba23623f8c2bf0ea201bc034806d108e177c3fd87a10f9e46641dd83b907ee0fec3f8884d9142213444e484f82764cea426c30b0d62157c44984cb112d1fc6035806f0a2613a43f885c3109e14b442648478ada22823f8c7f1119d1d463a888b10bee0b1443247f18a5a23123a8c7510fe2211c2f9884b858a21a2423c7f1058a21723f8c5f50bee22d23a8c2c50ea217dc2e1884a8ea3170c422425184e60a8a10bc7511106085c3f888710bee09423f8c84710f61d44441821700de01a41dc879b0fe2465c44085f104a1211e10b87510c76220a128c85904a2211a3fed18f1fbd1d46358806b00de01a42f685f3110221c443d91970ff61e843e783bb06020c1c185886f10e64d5c43c875110ee13ac7ef842110ea12e422e47518d6217b4440887b232e1fec3d0806f00d217cc43883bb060e21bc185887306021fdc40d843108ba126426884b9110a4bfc43a421780d201b49aa88830bea17b442c888110f6465c3fe8751042e06d4423535780d601bc180830b10e6132c22e8421086213ac43b5355908e170c43d5353898e123a9a8c01f003207128bbd11f02591b568bb86d4a55b065c956534f8096038a796c30b24693b3e16382c914a53b0e7618ecf1e594d36283845ea67f170499f534b8b8216d42e58d1e98fb31dc63e85fd190131de30185ff18ed4bae97585b30b9a2772975c9e30b6e31ea808d2eb20214d2615e821920294d1e57f8c4f019e24f2975c35d25d54d1606791faa6874cfc63993418b9a276a99fc5cf0b96288a99ec30b06122742413c029104d4cee21884f6903b027c40e53398aee009299bc2e9075e0e5a413c099104d4cd699a933711f206dc47e5337836606d4488533591be23c40dc88e0a66709742fa8262a663142c97942a18b46167c150869901f14cbe101822c892b08e4055863b09294cb610d932b8092020295ec59325794ca6288816aa64f197c32d8496a64b054c041532382a604f2990c6eb0d714476018911ca58f064c963531f83160b0c0c444f189e204f298ec1f90e9e490a88dc0310292026c88d4ec38292050476143c187821aca98dc17d08e203aa98cc2c104ad4c5e1b4836f1f814c562218320a6270b0c12a5311857e061a987c149013601da986c69d05514c2e28791c2a6131424895511d82924472983c3b300ed3ca6018809b1e514c1688b8e8306c23a2288bc355222d4c0e1098078a6030f441e946e38dc6101297fc67b0d414bf6373844aa5f71bb402d52f986b20d9474152f786d20dc47e152f5832e071a842c23d210942ce0f290b2a5e717d435952eda5da3a2a963c1e3258d4bc609d92c2a5df07947ab52ed869e3a1a975c36f06e23f3a260c68f0982409a974c75d102d4b9e3c69081201a1e2c00580eaa22f0d3c74245a78cd2198c24945a38b4e198c2d14e7b86de39ea794c149222d0f4e1e986b29d974b9c79481451d954b9e0a481411d794b961e886b2a5c719dc35c52e18746179296fc5f700fe0f7a96ec2eb072d48f60ba923ca22f01dc88b80d29f233e4473d5177802a001c8bb52db8d161a9296cc3ad064d4b5e188875f0ddd3e461ab83631f2145f68be8076a5ab0aac353516585ce4592858d0b104ad3f5e3af830e9f071a2c8134f7d9fae3df42c58f829faf163c2c68fd6a40b48143ed52d38d7a20964128832a5a3141409d8164a59f086412e52cd8a0a1aca734ce6903da3bfa965c1e903ca3d42964c01b03b128de379878d06ae28da2f1c5e10bc6167a16bc17105ad4b1e11b81c68dab1b540e752c58cd219b40d652c384e60ae2960c2e7069a0cba95fc193257b09140e752bb8a1e117295cc40121f743ec3d352b78c5615cc2cf46cb8d2e1b2a95ac1a503b14ace2718134a563014c0be870aa55f0bf433752ad847a0752955c1a3040d4aa615f8ad8a51712fc208855ea4c312dc939926101f64a2a77ec5330d993bee3f987cc9ddb3bec77e846d1dd94a9e31186930d914a961c683e307214a8e3489026a543142c2b1464f8a2e4a84329864f0bb2417435c52a18a2e193494d44478ca6111c2c2529f8d62059c0b2804501094a763d087eea537145c27252998bee01fc11750e9803243a294bce711eca0d447b352959eba3da42eb8f70a5271374800529189aa1a9a3b7c6930edd4a3e2828166a51b1a3435251c586024712945c42f0a621a542485289882e159a943cfed0d754a1618592838cb2) (ReplayFast.packedGroup 6 0x108c66b421791f6085a9fcc1b9036e25ca47cc2fb27f1085e10b88f891f70afc16388fa91fb0b1c47e547586164e12a39c15b046151c62fa8642a8df0afc5334abb858a2aeaa36caeb28d70b04526546996c216ec4ce540d8d7250342a45467955e0b145a14ac796da0b145634a79857e29e2a32c18d2541518e0278324a8b3516457354618c1219fc35c51ad84d2203c8d6545f884a15b433b93910a2e1f2c3e687cf0ff21fcc41982672316484c8224a79858a29e2a2ec2bf058a29b2a2dc2c114a551661608a48a8af2b94a2ac2c1148d514ea298a7b857e0b1453d545394aa0b045795451857e307aa27c5c7138151362e38996a8970afc61054498b8e268aa23c68f0cdd511632d865d0b3d4f0e28493c2a7cb099c15e48cf827a4f9415d48bb91760fb4467540185822ba2830c1f723151116185856d04fa5004796844520c108561858214a87f0b0456f540ba87e502aa21c5190d7151061648910a87f0fb42fa83e104ba19229c7c4991f051efe3f187bf0f6e1a042118519271d50f6139869b054d13ce279866ea87729e4a1cc2c515e150de5629435858a2daaa19c2bf122150c61628a70a85f0b04576542da5560942a15c4190c8550a634586c891f70b1447d48f991f20b04481529d87764a742c2542789ae409aa12d01916692a6e54d82c51649508e16288fea84317ec9de48998a0a2262957c2fb255d507e24f84a919b150462b786090bb1503e20e8642a67717ec3214217858650420d4d40f2676085c955813b02ce0e9401284f702d2408c0d4866501f6044415382daa83b0afca0dc2c514d108563fb87fb0fd61e847968215077523f616288fca8330b245275417858a29d2a0ac2c1149d504e27f9104a8230b2451e540f803e081a9bdcaf115d216b4575490f857e243a9bcd40f26f64de2a07c2c3058e49e4574540d8bf640ca9bdc2bf26f5502e1f6940987c2190aa03c2bf126150161778024a807241c1618adea8031a8440c87e90f624ffe223844aa7fb0f8432546cd85b21a5c36653fb9a1a126c67353f9899212329fbc667204d4fd61859018a7e71a642cf53f184e648729d5d3ab16d94fbe5ac93ed8b8e26729f5c66d05714fa61c38043071d4f9e282936d82764db29f2c13d22514f8e212842319a14f8624f894ca7bf03ec24745a98d1a16a29eec5d10b7228729edc51f09c94f662df85c516094ea649b93a8a7af1464668518d8cee46329eac7c923694f4e15f85bf18194f4615f8c0ca79f0afc60853cd981a4f2e2e189c0a7930afc61453c784d209fa9e2c2bf17dd4f0e20d855ea7830afc60953bf819a483a9dec683059e1aea9ddd3910a2e4ee63e788330d714ede34c848ca76b1edc3f753b38d2616a29d8c91305862baa9d7c6690cc612329d6c0c102794eae1678ad6926f0b1c15f8936a75324641618af0926b24d49b353a785b60ae29d2c5bf167d4e8e5ac85bf16d14e662df891092374e6448d53a1859604bc15c539f84ce0ae29cec67f0c061ae29cdc2c315c94d5661a860318594b7e96f935492570b1c4954935858e0afc49a492b857e24aa9ccc2c7057e24e29cbcadd059e2b329cac5ff0c1231e28d0c68b23414e4e25184ad18954e46212929aa71f112c23a834b0a914e36012827b271710ec33753898d1645029c3c0f5092d4e162129189270740a422553818a3e336a9bfc04f03894df626e9026a6f724bc2e388e4a6f324449bbc5c711c14dd600e81c4a6e71f1c8c45371a08e11428bbc4a908a131fe8bb812a905320a43504c7798ee31fa9b7c41709ae157a9b6c4f726d7197c35953698dd6423a9b3c91705862bba9b2c7f310621aea9b1c5bf15dd246e48d82c315e54d864b680cf19994d7e48782c315cd4d7625384a918e54d6e093838302454d66574935785862442493c909058e0afc493490992120b0c5705355922a4cbe1618aeca61f1a2c3665303817a038a97bc4a70952126c62e52b3a56615042a38de0a5bf0afc1638932a57312a424d8b38a567377c2a28e5ea4f3171c4c55265855a38d290bc4a709522c1a8fbc0a52571456604d9158a13705cc84d5115814a445288ec09b223946a63569264946f029451b51758156485a8b7c0a1031145860be9174a27717c4997511780664c0a889c35d222d42ae1ae92f68c9f17fc327507b82f24aca7a7c18d23ed3b4e04f91129da3142c8b04ec7806245ba75bc09f2275231611f81f8912702a48554813814e204a406c2411019219e02b907a901700a4405484f8a0e49e2422c5051e9d210e280884e900f00c498748038a224b7a3f8c2cf20811d4628291a889d3014c40343b98132200a10fc03d00cd085e99d8084810f085c1dc80870bda17c442540878772085c433808709d21fc4425806900da01bc76c8751043e235c4628ed28fe3021c274806900de17d410b87f103823b4a3f8c5f5108913a610b83b909d2224c0438751075a1ac4034806d0fe23b44035806925560fb41f48207004606ac1d5813b09ee3adc7638ebd0cca210a3f8c2170772224c3f84ed183822114768533b8036081a467c6b10d921b3c33282b309ed22fe2c986d4810f085c1dc84e9117e219c4678751075a0214022808724921ac4035806f058a21947a7919710c61fec3e784eb23121084231885e9e9f04ec27c48cf8ea21ac4356806f00d201b42fa90fd0442))) (q (q (ReplayFast.packedGroup 6 0x527296ac50502761f84ab286650cda0af495593a705564b54153810702020592abac5350ea106a6282813b035213e2ab9c5050276537c8d552d58cda199496a956aaae329548fd8a44aad704ec9d3556582760e7c8c147e18fc219c47fb85f32a6e55acab2956caadf0afc613556d857e55a2ab2c6710fc23fdca9b956b057e0b14ab2556b8be6536ca0085c10b862632ab4c2c514ed559e6138bcf0b92272aab2ca650b8229c2816d02d07e64c3aab1c319299d55862888539073e13e2aafd18928633bec2ec444180461102a0ec2c51505474ea9492368fc31f8481a519d857e50c2421caff057e2f223f0d551233a54dc3f0955f283a552415f830707f20b04a2b8a430276141429b84311086474ca70541da83a5582933c50f0276499aa0ed41d058a143c5368a67027614dc218884307f20c1c53591d389f6144c8e9556195c22b9456f850f0862210c09d853707f20c1c27d851315c6474e1c984a123a5557ea9b955b947e556a3f0c7e12abe55241fc8307072a0edc3cd87c705823f7c15f8a45148612ec7c1555f947e1f86aad87e12abb50741629039297653a45338a6b025e0fe425094e4aa370e541db47e18ce22b8456f850f07f20c1c1ca86b30b5e0edc2fc8aeb0f3e43dc95387e12a354676a9b919ca06b40d4a188ae8a33b5574a3b82bf233a515aaaed4772aba0b148ce8a6caabb4674572555ba92e2b72aacc2bf148d51dea9c954928ee543451fc2bf147d555e1848af4aa7354e4a0b8aecaa7354e4aab950d292d555e1628a66aaab2f342e489c8a70b0e54185909d270a1ed409787f320c20af2aa9d45d28ad5546a0b942eaa9f0afca2b554d85822abaaa5d41b15c140d61609034aa930afca1f554794ce0b1456f554594da06d44e05541a93a0af400f9540aa871f1c3f3554180461104923553f952e0b045f5553d89220fbc249553b87f60eda8f0d1e10f9954e656e950d15bd54de26e8f829fe33fc435051918cf64642826c3012099546e24c951aaa6b17ec2899428951f2a3c1608be0a81b1f74416940ca7ab4f542725533887219baa98c30107a954be3888788aa5b147c3e384e6a037129c8db901aa9c72fec1608aa2a36b53bc8da94e2947f0b0451f51b5894e46d2a95c30507f2129c81fd03f213954a63e587b32139503634085192819549e28c939ca33b141409d92db233a3e0aa92c04902d1542e24c82c5057e5074a0b8a6d14ce10941ca950b09ba2992a91c5ff2779467608f919caa430b64a55551f8bfe1a0c35c502385b6408aa8ec3052035546e2898548a96f04bca5b47158e2a0342a8cc6270826190aa75c69929d5545e3128642aa2b03dca6b5513a7e654461f9848caa1f0cfc9f953e583ee4f92a75c33f0b4946d6212830507f2542c84e83950f6253ac8da550d884a0e54253950b860a0fe422583b70f3e1ed2a84c67d208e4272810d0210d41541e8cd83b6aa0b0e549c85503810a05a2986c0f7261954062128ff2a9ff03dc62654fd85b2189c365525f884a497a29bc5370ea153ee53c94a4a9f317444fd54f7a83a53baa40d481165153d613c82b6975f2ebc2538b8ca9e709a433e8286a5ef4bdc5f654ef94864e4e1608ae0a42f485c5838b53094e2ca290bd393242e12b457b539395fa12ac58f52f7895a2f025cecb9d09562e22626cc4d25ee4e4ca774c6ba9b20ada626cc4d29e631aa626ccaf197e129462654f3893e12ac62b4c6b98d6127466f54f1a81643baa77ccb70942314a5dac6770cfa19e45da54ed89aa3e0aa65c517299553ae5b68517168553a628780dd249205a2a73c4a315f1539684f851527a946861f591a0a87f50fc5204ad18cfa19ec56854e3947e0b0456e54e1948a0b0457154df87d613ea596cb2d1692145459d4b2d8a32145c596464d872a1932a6ec98b058225baa6dca5105822bbaa16d4d905713eee09b949c9f730b6434b94d7056e0414a164f49a49205aa7a2cf451f76151c7a44f458a8615047a24f479e8e3ee42a28fbca9b309e413d8024a44f02bc037922696f71a8433e867b16f5535e13982d90d2e527c15454d581a6418c0c454d38862143c09d84fb07d6210aa68c3950c9d2ae61628ab8a977143ca5d51d3876e474c2a454cf8a1e03742698464a99b011c04254cb872a5182a64c66508a6409aa63c12f1fe553162d283f10b41530e15f8a768c9b10ac28f864d09c9530628f86b8a97f0b1415f8a6ea97b04bc27553db88564f6aa55c69104e60adc95594aaa9771354a5754b9819a52de0c08164a96b09cc16c82b8a967137435451bda37a423aa58c2ef0755505e15f9416a95f037423254ad8be644129ebc51727ad52ae1558250a9530b3c84754a7837206dc4bf54a5a8b62bc2a51c1b9036e2612a50c51f0a2e337aa4fd2ab056d5006a008a4aa93b081c15e549b8d62190aa4cc5c51371525e1628a64a92b0b14539549386d60d941ac8fc0a9234d44467548f8cd60adaa46c4a519b13b3e7678918a8470b1ca1149718b8e25c243cc41d10f1522e0d98a16a91306d44cb548789a6117aa08c04f0096118a9d0d3a1208948e6304941120ba48e2a42c67104e61a4433754838be6190aa40c2c5153d51fe2158a94a8fb190c9998648a8f7171c4de47fd89461ff2a3cc5c713215186a08905d28c151de15f942fa85e293a940c26925091fbe94087ee91f7) (ReplayFast.packedGroup 6 0x9cc13384bb027e29eca7794530b7e536c13794fd2afa50fc2888ad129fa0b042128ae30cb24a0c3df86dc92ff4dec05cc97f212202e425d8ab8a67315d499c50ef8be60c64877497fa12202e42e382c512fd4e861f9859e90d7147c4355091a12202e4a265091817212ec5a95045a12211da05cc0b92872171c531c2bf058a25ca52bc987085646b415f8a56930f0afc535497d884a21ae40c88170f923fb49d084e68e5307dc3fa9502842b1ec4a0640b9a87202e425184a9042a291481c8a42842b50e405c82152072128ca704215a87202e42549392817350bc05c903912fa50e44c386770a2e1ca41608a4310520b2c15c812f042920a633b88288e53145c2df867715c221ac4368aef270a2b7c28886eb0fba20b42a4854b208a1ae40b880a90b8a183486146eb95c210943d885c508961b765318adc817325f4a1c86eb28760a042b684e1165a514c33b94e128be10ac09f950b211e04bc416882f293a203c3de8191017211dc36e8729245550ee25d943a8dd725f4a1c86eb0ffa4132a2fc2cb057246f60979190a09b143c5228a3b0a2a3f9c8c8881f025e1f8c81e854a8ffb19cc56882c115c61ff41ca943f2b0e2bbc2e5956315b91bae4be84e1287204fc4c394ef28be4e142df943f29b614442f9826f07262b441608ae3209a1bac09791bc888b1a8440c87b1061611142285369952e297c551842323594636847918d105d29ee25192b9163925f64be95752aa525f6a1c8a7b29a652e44be4a7ba9e229eca2e943902760ae416582c526d255c625184a915294da633b82bf26d229aaa78d58b14f525f62e3897ca9730b1453dd4f12b12515c35a94390276141415c82cb14f6291452184a323fa52e4ab84a7b82760ae416585050582538453d8ae0ab17261ca69945cab13261ca78d4d328ad4f069e08b46a323128c8c84987a87214dc4c34a559566109452a4a63860253c252aca55235a298a4c3c5c713460b144c354f18be653c25fccbf905822a82ab0c2690d061fe29bdc66d2ae5417628b925f212a410281bc5ff2a3e41742ed501585822fda29bc537206e14dc1609014a5030afc5695015858a2ba229bc53728b1215e84c84008a6f405429b813f29ee50e4940885726f554562df8ab0a8ef16fc528537ba6f60afc25495150e294dee2d68a4d0b7e1dbc528485789520b6413782bf0e2b29d45368a570ada10948d6426f8952291c527885910ae28ec212856d0cfa3f9c40c87b1101e4274226826d04de0c0c1868714a5030b0416294f7202a14dca1c84a929fa12ec2df94db25022bb49bd8adf28ee188c19f93850cd64fcaa7ec2c1211950e625d94fd058212eca1c54fd94f2294aa72c623254e538e1f28642a96f29e45a3518f8ef61be22efd38514cd08568c792368423170c4e6420f8ada304c61d958717ca0e5418582150bbe083c10854b58582552aa2dc5c713554c7611a931ca82b16b42e38a18a35b19f48d652e9a5aa1f2a80ad01528b149e69748fe6a02b405415f94f7202a49e425d9415287753f49065415a82a2b44a1d84a90582291c51d8a451fce1ff428a94e31032207c1ca80cd0f921f8caa4909f0a961444a5b543b857e12a409d94b5058228ec5228fe7084620643d8844b2ac20c2ca1f5279a02a12ec53c945aa02b49e4a7b943b095212ecac494fd202a505c2b682c514d6295c33d842304d2203c8e9c81916f540562548a3d15da2b445718ae50ffa0e4c1ca8adf0a22561c2f98661209a04bc80a82ad131606d46f4504d8a2a539482691d2a50317cc2e285ad15ba51b4311942aa4f304eca5a94f7287612a4ab09279058a29ac53a8a5714ce19ec211856d250156269b182c50b7e29daa1dc4bb2875558609d9560a5fb0c2c97e55878be63fdaa71c4a90d4220643d89201089a1094a714fa7872a3e9a91ad5432469561634482690cb1560e9da8f2cab030c2c1848c40aaf74ed491a5545937617245df47ef97b22fecaa2830b08461fbc796529d8596542a108c211253952260dc9488aaf309cca4f8250aa171a04215851f0ca21af2a5fc39527b53eee00f8fba80fb01f49945459a97e516225dc4bb297e542aaaec2bf17d954e62ff9364aa1712eca2c52d584d21a243fc51b589364fd2579c511295929ee8ff94b923f51f86a81905d0d7d12ee81a95790fc24b54abd950b14f6552415f82c115e650bc28b84c5072a46d4a3084bb21ee293253dc7e12af255ec96a950b14f6560416284c52a7255745325581aa8e145c57684c5072a46d4a3084bb21ee51b2a85d50b2b022bcc28b82bf058250bca70839528c23f7c52687cf0f9243dc41987dd0932423c16e854aab035524a85557f85561a92a85ca7b0a2e551cabe8a6b14ea28f41ca94611fbe29cc3e490f70fba1264a85854921f20fe4532557d858a50bca70856d072a1a042158fdf0f961f343e787f90fe620cc13385df2426423a9cfc12f273d55ee96a9552aaf340d428894ad2af255a428894ad2aed2b2656482c1187955e6abd82bf2af155eeabd85c312e555ee16295798b865372abbc2bf29b555a6ab48aeea11b0b145724af38582423253dca7b15e54816902854a99ab145c28c8cd4aacb037426a845ea6cb4d94a81c56d0bb51cf6304873ca5ab1f8496a8505027655cc332866d293a0af400d92ab2a064e9c1558085054e03ec0b35245a48a)) (q (ReplayFast.packedGroup 6 0x177e0d485378cda14dc05c4445a9ee06a4139866d002e02e4222853794ba29ca222ca7f058a4d8a0d4d5510a6e2a1c00b84450352177c3759559270a1ca415f8a408e5302e40d495590a16106ca2986770d4217cc40c87b1213a502ca9846eb8582177e5438537002e11140d480b90a161bac2ef818d12f2171453246eb802e2a1c29b8445035242349c295470172142ca2986770d420b1437588188bbf177c5364445802e552c160844483531ca40d44537950e005c4bb9551117614dc05c856d14262a3c9c282c112fe14c452b497f92fe02e2547c56d01720b04523853126d1284e45d8537142629fe38a8a3c942714dca27938501720b144bfca13287d25de54d8537150e22ec00b80b90ada52d454b8a4312fe14c44bb48bb8172142ca6b869705b21b34abc818d1175284eac3865b149925fe5448a5b072a3f9c40c87c90fea17148c58a7f03ee284c15e897f298d14c62988695228125de4bf91ad14b61a5c4bb4a87802e16fc542d5772ad12a0615f8b7094fb171c4e54a7b884a108c5fd4a558616295253cc4d9238d005e00b94fb0172136c9fb4a7384e604ec8114a6189b643da52ec52d2355294641793bc9427142c298928a835717e43594017802e06aca7d47ef8b86278a107d57b213906ae26080b8802f083c00b81ab290206a4a5b87ef270a50da3f7ca9105822f920d4c0b902760af429581a889cf10542b341ab835604bc09d87ef28ce2a6c56384e718060b0455444e7884a147c27387cb0f6642741858a8e8fdf06ac09d87ef142629449c2954917ad29465f482c11529284e2b681ab025e02e42158a130a3e29449c284e70f961ecc84e83092a922efc52e8a5f8d22509a52ecb7725aa2b7a528ca51253a52aa528c51f0856294427387cf10661fc41608a5a94a329445704a1397f24e145f382c115251fbea9f954f0fdd06ae05c949d057a4e9c0d58feb2909005e107801729f5218626c83908e5317cc39480b88e7b1a043418ba48e53142c295936c8ca31724509430d8d1a509a181c50b09b610342b3419989b6159a00bc017060602e428594ad15360c3433a868d0d2206645638651158617045424651884a1ca439e8309025e112c15c82c10f5e0b2c9aa9286861b2a6c21284e10ce255040978ac70ca21cf4542830d15511cf621287290612112c16087af2a5a300a394c2c117991946a1380b8861b147c184938309cd0c0e05c850b295a005c181830d10c219d43468691159206643948aab0e7a1942394c729058216bc6174199884a142c20b936f0332144c9d3812f02a60fac27383d7238a1f2a430c0b90a1652b400b830d09c219c4aa0812f284e2b244308aab14ee542c16582cf29562982430c2c12acd1ca61608bce861b02e428594ad0b820c3433a868d0d2218c439485ff0ca221845358a8114ba135c16782db1f7d21862d582c118011ca62858729150e06340cc47298b561ca2186c5c109c219c405c9541025e509c18685ff04e22f0c1608a80861b170454385c1284e0c32394c2c118650c361608bd2860702e428594ad1fca0c0c33a868d061a17fc32885ab1965194628f82710d7204bc416872905790c362d58cc88607138405c86712a8204bc5fc85ff04e2170481384d7189509c6340851f0856194435c419989ae4a2200bc0b90a1652b45398a7b050252ac1658a5f14f255342b682c110c2218c5598aa3156217fc34084230d7620b43d887f5101e112c2269503057e0c3418180b3033209c400b4a7b8172142ca56956b14f20afc05c850b295a515453cd3cb182129cea9f8a5f81720e7c295884491770f9445d4a558612311a528cbd517e62de45f48ff30ada4ba2526c533228125de05c850b29ae0b647dc9579081a22ee08685668ffb06342b3420f8ffa14dc05c850b1176196c34586b30bf225dc52886330a6e1a2c32d9435202a0b0410749778d1652da45dc7fd117625dc5268a51953e2b149c28a90949b22ec3fe8977286a29e445d87fd12ee2ca49c28b1892ef25dc1629417149a4e14a374a4d857e29a24bbc0b9284e29345278a43270a29f42e48976949b293405c942705825552526c0b9284e4e4c9c282c12a8922ee3fe8537296e14dca9088bb058a2abc52f8a9715462a2c2b682690d12261e2119284917714dca2b47fd91761ff43458a788ffb22ec3fe8a7892f3105c86d47fd8172142ca5682c529861ff44bc497f884a51fa4bcc2bf0b5629ca45dc8bb0cb61a2c349958712e32d942d58b6e9177529405c850b295a22ec52887fd0b56293245dc0b90a1652b4a6d87fd058216ac57547fd817218be299862f0d911b76212842b196d14de05c850b0a5a211445d936c89773bec7f9426f894632c205cd03528b202e4a0b80b927de50e205cc26f20721b74a1c80b909520b14222c5c712f102e629b86dd0ffa50e42b680b904e6198413382c5097625c42b686770b8e46b42df8979084a2a5c55884452b0e2a2a36ec26f207250e436e85370ffa50e405c82670ada512433b85c7132a2644212880f23b91ff6aba826e8dbb12a4a3c46598b8a2b7225dca55154109be4bf94390ada02e4139826f28ba0b1452b84a3130d09be137897f287202e413984bb148e2914251904c897709bc4bf9439017209cc3fe94fc84df09bc4bf94390ada02e4139945d058a55c452b426f8a6e25fca1c856d0172) (q (ReplayFast.packedGroup 6 0x513aa37c1f500c5519e016805c834b077c0ed82950349517e05b80eaa8bb141c8a4545789c204f2a2ac2f30645513e0f7805aa89b11b4257544b85d60cc2a24c02900b94a26944818aa86f0064a1b543b899e159aa1cc06d00d63ae2a1bc021064550d67fc8566a21b1e143804f47815244327a2d35101f1247e7a28f4691df247c47781cb12b550be0d181d8a85b342466084a91a3d1f661bd80668ba7163495f87470fb2174aa0bd18706624ff60078015038d448e1a99122a7ef014c02a8288a7df0e8c8c151e38a56478c27a53eb8a2a152a373d0190dce4bfa9ecc81725fd4f2e311859e948351bc520518d89464632430c41d10c14e4e334938ba9be13da92ad2550d794e162829104a7074ff431085e4a6f71364562536f809e501293ec49f24f94db61f283e30919430602890c0a17b04cc85e805ca6d311b4960536385d60cba89cc367076644e29aac54302e645ba9a6c0c109e1440e0be9102a6430b9c1a692f788920c3a976c61f0bcd4bae051805ea2a707948a952e98ae6467a973c13b27d5464e33386650276464c8d550c3830a430a216c0af085a11da965c3930bc9468e28791a2a5474bcc05c529d8a1e0374a43528b884611d20c3c0a1030e4a26844805ca12712a484952879ece11c47b75153805a49048a95221a442017a942c273114549f682191d9103149e68cf8203291d467e2f8919ea4c31bc402e52458b36076a8bac23b22e93b4e2f68ed2955301fc55446eb8a0a1baa91ec50f2ac943be28690eea22f027488b4ec781363b1a09cc505027147b628091ec8dbf014c36f4225843208921ecc05325cd0f5e1ec86b107ad208e2c98823257948d60b78fe4a40f0d8c017805c9e4728dc1ab900d100a004c0028f22a3a313fc8e84321809a0c828eec4cf269947462968562a38b060c2a5515d8a2e4102871d0ab25d931e627192dc84eb09d463c4cb98cca199c065443ba9b2009406a8137087632e285ec7230ddd42462cc866e99f710942274b878d36169206cd4d901b12b265c38ac881b3143c7f180d900492ebea508baf19f54236082848ea09b0afc5945023804a04dca1650158d3a54ca7f8c0d521c53f2e58f909d16793f2615981629f6354a49c8445588aa127c2558bc29da718742f34cef9f623f2435b8fca950f0fa42d1413982722a1a66bc0351da506a666b81a919dd3fae3e391ae990f333c6438d189fcb02bc0754c879a6e321c656950d1a0d2e762eb81fa970f2e742568b869f7f2f4415f8b0685470a8c08682a89f7711c491e4cb981ea032a5c6c505087e04e4a6f850509ee04e401248fb8dba23ec65c40d99692036409b80cb020e05925c3cb87171212a45c64fb99896192a7d6c69b04ea19ba7a4c9b91dfb0afc4c64e7b8056017273acb09057e2f4a561cac31cde4b2c7a64b7996f23eaa664c3551cf531e634e938a84eb09d463c4cab809242f25bbc2ad01e60492561cb77158531e613b802496770afc59d4c4b87ce1912623c6771fe1305615f8b08982719dc9904bf9a8962d525d7c51919ad2e065c0860916fd2de67d686b71f1d2dde0f781e31ce12d262878fe3004a036422f4a919522307a58dc9a115cb0afc4e64ac7958e0afc90b4adf857e2c6a568c07f24f92b2e8e884de95932ebc5d04ac7958e2f445fb84a7183d2b1e97b84ab09522f1a562c18d0ac92a4655c8a9095873d7c9658e749573304c28b8c1e956732141fc8caa8edb1db44174ab18a164412557c5f122091cf633b873c9557143c22f811f02d52a065408f5f03da39d2554c51122b92a8e97589e118f216ec6414a9b8d2255fa54bc50509e92a465f28c1317ee54ac5e84a8f8a2e54aa543c43f09ed272e15f89ca950307ac0fa8e7094ff0b3c82e4a73950230f2532cc15057e2d2252ec5eb07da179a52bc5f1148f142c3594303802e126405c850b0606106c3fe4a3b8b7e2aaa4fec5c713f922ee1f7838e86070c0c45d8a13a8ee16fca6148bb860616fc16294da88ab2f042528be8860753ec05c818d060506ae0c68560802f22ec00b81ab0ce6561c22a46e3857e525a22ac0b9031a1b8a0d5c455035616fcab6497f8b5a16fc5b141ab802e19cc05c850b035622ec22a801701724f642858319082e119428585670abe05741f583d69177005c26780b88dd704ec27d445581721bac22a818d117525e61098826917702e428584e688ab1154a7d46e38172142c06e8f4908c917e631c86e288ab005c05c850b08aa19b4ab244558dd64a8c05c80170a16441437585f908aa4e9c206856702a24d34a6484648d8b48d47f94455802e1bac45d80b90a161154362866523451b1677e80b888ab19cc05c95870a16115433682b129d2117222ac0b90a1619cc22a845f0d8a05448f346c58172142c92286c512ef10542af445592ee02e4285926105b23eec07c86732b0e11540c68125240e05aa4bbc0b90a1652ba45dc0b90a16005c33986b30bf21bac05c850b081a14cc2af472985da0d1a38ac56d0bb11bae05c8017099a53ea2efc5af1a5d14de2e284458b8e16fc4f041a9872a325200bd55129ee15b40d482730cc2099c00b84452b0e14dc2ef82bf0ada177ca1f830b0582291c51d84250cfa4a0a2efc5df058a1c522efcae515962b7c212867d25091116a7b81a904e6099c00b84450bbe0afc2b682c1148e28ec212867d24f1) (ReplayFast.packedGroup 6 0x8c48d49462ab7f493c8278230959719c4339865f07ca2b2aadec671055a38bc7168e3306ba3fe46a655bb87c617d4adcc3f10c8556de1b48671069e56e41568e2f2b6e3532adcc365069e56cc1a4865d0cb619842fa95b91c96354c72686410242437410f810b0b3e0a9c9278230ab7356ccadb83e31aad46a6011801d235156dead9834900ce010cadb83e31c8156dead9836507c639640908e32ab670d841a495b3043e56dca89836f1aa1544e0249512ab6f0d541b78d52ab6717d41fb864306921abc33995b3063e56d61f683daab670dbc1b58d511c86048471655b1814a519c9038deaa44b090491255afa0ee0f6477fc013065d39be77f81ed03ce39ba77fcf4d03e639c2734c4db204d399e7348eff03d6399aad6c98b27f22712ad5cbcb057e2c02ad4d1f92139569e0218066ab4b0d847e755a389b6132429e55a18bda1884321559f8036008c192559d8a16063453c53cb8cd219949e54ef38846127c2264ec39d863bcaa18c39528621392a15c5f328553bfe0f681f51dfd566e346937ca62f199c335859e9de30d7498b4ecb9d963bc2accce9b0b063a9aacbc143031156568408330a1a7219c869907aab270c9c1c555918bea4412ac7c42b072a4b543fb85d8ab1b17dc7fb558b83fe31aa1cfc39f0a5613d2ac4c2031fab020c1184fc59f8a0d947ea557fa936157aabec21b20e955ee0d58db5246a377a1dcd0a1077155d6aba8b28aaf325fc5ab85b316b5555eaab8b10aaef02bc0be80eaaaeb0c2c58c548b8ce219cca458b1caadb02940518e2483a3064c0f281d0a94f33140db89fea9174ae45974a49932e2d2c0da8a48956b529ca458ab4a0df41bc500556b81420172ab4c7870f81559e3398cbb13ee06dc58f50d5a1aa4d8aab2c1932ab308dc0e755558df6201aaa7d0d500c1552e24c92b32a963772aa6c7870ef9552e2a185471cb555261e18326aa8f0e341c79545879a4602660c6711982258a8bec09f26c60ec48be55418ce22d740678962aa7f05ec7f25533965e0afc5fe5531814a481aa96c3ad21d125de357852f12ed24fe338867318a62c1c067893e8a7714ec8a0536d8cb6197c9b6535d98ca4d746275529808642d2a89c673216947261f29008998319cc4a384a912b131761f2838e9413190c3fec3f1071d06ae24c86710ce606ac2248cc10ff906ae24c86af0ce21ab40d5950918ba282c50184ab095216fc4ea8a012392282262ec6710d5a339467385b10b92170c6758c5d19e2104ca8b55118d5e1ab48e44ce589321abc35684ab095217342e38cd918b233948e4c41d2391542633886730ffb542465b41ab893233040d59513095612a43fe8cc12a4254a406789992a2216b44cd552991e216b4a8888f2aa43263406788e68ffb1abca9087fd13b2285ca889414aa435484338951128f21074a0a8a16aa43276c29b85ad2a522772a89c1ab093219c4511951328f228ac2d789e30cb61ab432f833b0826402424655138ce21264a8889e3267e54a451a41ab8932544c0d555118cb6197419f859f0cbe5442a89c5b10b8e17242e1952d0cb61ab432f95132a42190c19d9510aa43197432d86710cbe5484a3c55138b62171c2e485c32a5a196c338865f082651e419f9512aa5b19c463d8c832a531ab4a8b83450cb6197ca89c3e5091906ae24c8cc1019a1abc338867303560d2425584a706e24cfc5ae8d0d1a4e033c4b1818d22ce159c10f841b063e35420d5c1ab0ce254369e48b5c998f0dec80441ab8932330406686af0ce612a42dd85cd198e06ac244950d18ca4d1c0c6816b043e0492a86c5bb0ce21ab419f94792a1a40220d5c4990d5e19c433981ab067e50b4a86855e83571abc3398c6503564d1a663c4990cb6197c2468cc70a5e3192663c65f0cb61264246849307ca331aa86c6710ce650b420e9478998f1abc356838f0206159c8048d0a9983197432d86710ce6197ca948cc7198a16ec2e88cc12a1a544a663c65d0cb619c4339865f0b62171c2e48cc72a42314aa94c65d0cb619c4339865f13f227fc2e285ad13a627eca90c33f2a2554363398c4f067e3302a84c6731962171c4fa532180724c82a7ec46d08d6393aa78c345091d53be2f6861f2972190aa74c5730c52179a8a3c673228d491e9238206a04b0cac81254df83fe0af2883c01b220d536e14792b484eb09d40124e6b80a2014c02b8e6aa9af01440518235012d53560cd917ea98f16fc4b054c3885e1a7407b8492a9730f94a1452e38a2e4b8a822c4230d02423c28c849b208952d6057816f29a946ce21791b2a4e712a4a8444b7a4e6141c25b94af809a1172812d01908464092a55c42b24dd52962ff85da89e713cc15e4ed38ae63b4aa50c50f08c54b5e30e916a9f9b1abc0b24f7f8b1e505a7bcc02f05d20ecc96b8f518132017a793c17101521c3277ccef903e2079c7af4ef99ea207ac7a64ef78a1a119277acef51ef2162c7bf4ef58b1e16347e64ec99dea05140a08ec89deb3aec0a48f269de33bc47544ef39d5e3bcc0a18ef89ddf3bbc0a18ef49de33bdc0a18ef0a92f3a9c74e8ea903260b9c1a68822a8f351fca3c8a23146a16ac5155487944626840dc8984a90306cc0da8b5ca8ff51fca408a210b662872a40c5ad0b7e28a2a3fc5bb0b8e173468e5479a8f2349c2db8d1ea8f316c42e18d2ea8ef1724693544f805a))))) (q (q (q (ReplayFast.packedGroup 6 0x518c10c925d1acd03b693086fc812b19c43198019015a4d444778095017602f440282ad0222046406a828101da37cc6d18dbb1b9605d483680a10e3e40343d686f3081237c4adb94492496359c6f583cd01051026050867306da151cad8952d081103b604a8805022223bc01080190ce62ddc8748325083203b405280a11bb903b63398b7721d20064010832508321abc04a8671100a046408891c706920eb41568281017623bc056863320fe519c67586ed0dee1c5c3d680ed1b4236cc2a3840896ef23bc0168671100a0ab4140809501aa044405e80bb26a200645bb924d03e6564a5bbc0a5014202646ee8d65010610645bb524d8ce2201404a8119022223bc357867320fe49348e381f30b0627e451184a9142d41fe3388805055a0a0404a8119017a02ec4778dc92b6e36d483f946693b3274c25489d8ab2737148418dae96ef372c9268dd6900b02544778019100a029405080991c66374c6b7840f02ba020a402c095017636ac47793511bd200b4ae28dd300b202b401080190ce219cc319812b16ee38ccac983251c5a56f41b186ed0dee1c5c3d68805080e119c29f84deab8b18cc06a81132b87063c71a853f082a529c71952458142433680686f31f9b56dc02e4e5ba48a190a04ac09511de4d4400f8e5b01e6041c08680c103b2374c7e68dc11bd2363c6fe814103ca09f44704e5b815a4d44477809516ee4e1c01080190ce617d43198e5b1be2361c6d1802b219a0d24adc805d1bda1bb437b87170f5a4c6c2018df5075a0fac1938def075e37aa866c65b0ce219cc32f83251bd60d8c90386f70f5a100c20383af0a7e37bc26f83eb07d2125a72dc65f11de02545bb93870cb619c433985f50c6600b472d95932b6e4024321805d07e21bdc24b87ad219a137aac9c8ef005a016401080190ce617d431983492b72017437b87ad08060eb4ac94e5b91de02b404a8b77270e17d46d995c30dda1c5cadc8e4b2636402472d55c391de56f6adb9466a70f02940508ddd023e38ca5bbc65b0ce219cc32f83e307ca104c20a938709bd02565bb88ef00b24d440568df3005a499414080f3025236d404a957b81d2403437995b703e6018204ac281012a022c0bd90b31c7a0a3c70352658ce249925bbc65b0cbe12645bb80f52a792dde477863316ee454e3388673082610546264b7789324d44357820916ee14fc2b3855f07de0fac8a981052af6361c6cc802d294d55ee01581ab294e392c2368db2a94f02941b68407216e01728a9c49900b24d44056801f025203cc06081d91b8238cc6f48e2f1c6237f403580a506da0bac8a94b7780b219c43398c4d06922ddc9a886610cbe529c06581052acf37a46728d8ea94f063c09f81531016357c6b38ce599d606aa5bbc49926a219c46728ceb16ee37a26dbcce519d634366d1846d1bd933ae338867319d6343424d84a31651343667586712b86559a675c67119d6559c24f8d0d036e286a675c6710ce6126c25194a699cb06aca458d871b3236142a3906e91df55ec2fa95c50c8618944774cafaa9632bc23684691b6d32be3388673195e28046728cde91df56f400f81db2af6571432d86610bea56e4ae488ef01e6048415348ef803e076cade85f5003255ecae295b92b92190c033865b0cc219cca88838721d223bc15383f3022a53f42c78da51c0e362467581aaa9fb36c47268d9529fa06aaae4c671055a38bc2c78dfcab7b17d4abd95c50c860fc4abd93512b7a57240908de8ab934d44ade8ded003e076c00c957b2b8a019c32d86710ce6197ca8883871be643a4a1688ef0926368c2368a04ab7b0064abd95c500ce17d4ae495112b79572600c80670706048408584c7201238b471b8dab1c5e160c2388ce0ab7b007c0ed80192af6571403386710ce617d41c390e911de56f472695c91c0523be07e80f30212040c060920f1b82374c6fe8e331c6a363c0a0854711dd56f6ade865b0ce219cc32f8493140a33ac6d28db52b93079c4fd8a19095228aa675c47108da402472f4a0599d6171c50255c58032394620980669c17382c2c6858f1ca1382e705858b1c0556f63388673143a50b40f38e06aaf755ec6ab95b726a2351400c80210ce6104c1928d510b06210aad9c2bf15fd55ee33995c521d20eb400c8021064a56ccabd83f72b8e03cc69f8281015a17d4319864307e6356c0be80e90e3e1eb4201809f1a7601fcade55c587ee571c0798d3f00a60a049a88d45015a007c2fa82091aa200ec321858307e6356c0be80e90e321bec39b91551a76086c6a4806d032a1b5c0de82e703ce354c9228d46aaf756cc6a195c7050202b4319957b017602f469f8d4102ea03a438f87ad2b89571e33882ad1a99571606a95c5015210242a38d5902323532ae2c021003219cc1d68327010635441da8d3aaaf70fdc2fa8633201234f46a180a907ee1abc2b18d5b112615143d387a920f21ccc0b980ad003206240a0957b1b82353406080671b56049c98d837d1c5d55ee9a88671055a0a0407984e91b4634fcab38121019e55ec6da95c3893e2d4aae0d0990805376e1d881491bb556f60c784d92a215486a9089d2ab6f0d24ad995b72b7656f47208e4b06ba569c6ab55bdab6656dcadd95bd0692197432d86610bea19042cf95c11c7e0d641ae8e431aa2048410f810b2b7e0a9aae0c3490ce6103c18f54638ce6) (ReplayFast.packedGroup 6 0x5b415f86a296ef09f46c748058c660eb42c18e2d079a38cc201834906ae544c7174749a302160c7164521ab6e0182204cdbf1b4e373c050908283f703b401680952b6e10241fb80a500ba1bb438b85211ade19c415687490502357c0fd811f021a35942748d6083f71d246af86af1af606ac6758567031a19c41568281020a07ec6b0906d1ac51d2633882ad05021abc08c80ff022235ec6b0856716ee3592290c409014a56dc104925d07621484adb8209101604fc20480a501da00b402e86ef0df6455492e86ed0e2e0fdc04a86af0ce219cc15682810e922014071811901fe044402685671bae390c6d78b7799d605bc0774805ab6e082420480a524ba0ec4a058d968e9304fc1d681450e92502c6ed47498ce6047c0fd8dc51b920c7c0d5951119d507ee0c781fb02791486a058e30881356dc2fa80ed035e08c404a8673041210244028b7701c601346b9809924ba202ca2486ed0a420acc3a481431b06375a3a4cd831b891486290940b0e91148604c80510c8214846c1c1f30b0635fe4e28d7d857e2662290c0691c76391c2908dd69ae735cc0f985831ad72714478c2c311e12dde01686af0ce204fc0b3880b1aca028402e86ed0de61c5c39982b31ae205c40c48d6f0a7e0ab408c80ff050235ec6b08ceb01dd20160898805027e202c6bc8d7b26da454a402c67301c60134357818f082a35e42af809924ba0fac3a44409ab6e17d407681af0462014410484091b32357c3208099101651246cf813f0dda20146c28415031d201603481431b060acc6c8852182e2091c3f24409ab6e025410484090c8256dc32e865b0bea0f8c2cf95bf0a41146e23681aa881335e4405813f029205146ee8dc7027a063c71981fb8d5e197c08f91e281db56dc0fd80a5100a102410c91a90c6603b428d8b771ae6564c9034b778bea07ec1fb8643100a102402785f503f60fdc3578673043246a4ada83268a3719cc1d6851b10c3013c193451b814a01443198d73075e481c6bb86ed0dee1eb41f687871ad601b46bf924d07d209046be8d75080e1f94173851b065d03b60fd8805081208648d480ed00b20254339820916ee36ec1da880b027e4d3c6c9818f10c224fa6ddc0a524b92dde0528673009e4b620fdc805081208648d486730bea08240fd9463009e0d2419383ad083235e4408c09924b907eeadb81fa8e9339041d98e5283f7201420481fb1af2190432e865b07c6167c82785218826382a0fdc2090132497440281fb1af235cc320802f1afe0f846bb82e900ba1bb43c3921b07c635d20fdc409043203b404a82090c66502c5bb83b31c8238443208e470bae0904014806900a2017440586ed027e1d243bd87930fca44b40fd92251c8a0054290881096ef19cc729880b027e4d3c6cb818f083a24fa204c8050412359c04c95b724ba2ddc6f884091bd60ecc1f08dee96ef20146b380292b6e026402e86f70f5a0824405813f01da18cc203853f031d20164028b770bea0fdcadc480596ee0fdc402822301da016404a86730c6637b41ab8df71b760e2c9bf893f1b0e548602280e2927f19cc49f93470b8e54829bfc0ed217b086c330907f82a60af26ddc357044601244778def20fe460409f815302ba0fcc6dd8d871bea02c401584e302f242f283fc673075a01fc20180e30f4e361c3788e7a9bef2ddc1fb947091df012433988ee9bcb1e943ca839896ef2014111821b1bca08246f88641081256dc6fb824116ed2016111821b1bca082404680a51be256dc4028b7787c637ac3208df70cba196c6f6859f05ce486c5bb878903b6421c0c881f8900b19cc1e68413063d03b607680a10132372c84b8d6481db56dc076907f0ce608244028df11c82425c10c804f1af246a496cd2d924b9201607680950ce60824402937f2a5a375c6b9880b027e05249a78d92aa5b013c0e2819b0ce608648d48327075a025410486332a5a4d3c92e8d5f00560174ac9c6f70f5a100aa96c67323520c9c1d68209027e202c6b4952d0f4e1bc4aa4c1ed00c554b63198402a6ff19cc6e58deb1ace202c09f81491b0e492e02680e2900b03b433982231bd6012440288ef85de5522402c0ed044637ac024821b1bca01b46e58051012a19cc3198def24960174002802b1b0e038c0ab813f00fe36ec402832702da0bb4477872b0e1a04cc12084e31bee0fcc6fa48ef9bda1e443d690c51126161c6fa81db07e623ba925c6ed0dee1e1c3d68893080637d41d683ef100a37b486285870b1e076c6f140eda0fe0824319802f249603b41118df106c6017437886f70f4e4dfc9308deea6ff088c6f886330f5a224c1f58df481db082483f924b005e18cc0768d7906c6017437b87ad112649346be5261875e100a926c3eb08060ebc6bb40ed812a0824adb802f249a03b46f8524d805e19cc02e880b0dde04fc0a486fb269e45546cc524b805e372c6ee909706c63594076c0ed22a941fe320865d0cb641fc8e3c3e30b3d312635b8c48a1cf36047638d60a0ff56dc320867121ce413c6fb841307c637b42c5907ea1cf56dc320841307c6382e3388e0b20ff31ec4ee85c718dd2dde3398df71bc637ac2c681ed143a27744fd8419061627ba204d5b70c82197432d867308120c7c1b9859f100a076c9bf88ef9bee37b46f1824503da22fa402c6730036439a204d5b70bea08241d68419079a)) (q (ReplayFast.packedGroup 6 0x11c487542a1808243920fdc1ad00b6042c20441bb835a03b402d865d0cb619040dd83e30b3e077c08582931a9906ee1f195b70c8206b4076818100b61abc32e865b0cc2197c2fa859f209e56fc92781db03be006c0c881fb054a0f940dd849714f2019c6ae8d3f1aa6356c2c5847118b507ee09081191a7e354c7358d451a9234f401b806d015e13a438c86d705ce0bac6a888ef1aa906ee1478acb070a35320d6c0ed0302025432e865b0ce617d40d681bb03f619041508127007e038c3ec859f2b7e055c1f083e51b56370471c8e2f1c6238dc05b858b22c10a8632080950cba0f8c20982a1243107ee0c086af0ace06b40dd80ed03f603f471a84e700ca4394ab344e78ce219cca7f8ac883f706040d681bb01da02543308673024e00fc07181fb0436055c15e41fba1ca1abc32d86610bea08c40b3942f05660a920ddc18103f604aa0d6c0ed0302016c04a86af0cb619c432f85f5055a0a4c14781ad1a7e35640928d4f29aa351427395bf03ae06ec2b38d571cb633ac2a3849320de522a273c6730412086ca908d4902ae06543a48d408377190432e865b0bea174a0d6c0ed0302197432d85f5037606b432084e70ba7471cadf44e7822a3fe46c98d9b0ce20ab414986af0cb6197c111803d043e361c3ec8a7919d6160c2499509283e339a0d6c11501da19c415682930376366c0c0865b0cbe17d4a9e81ac8377045433880ed055a0a3c14981810412139c6da81bb1c7a13a410d82230e3238546f990870a43065446244e7822a19c415682930d5e197432d85f50356119c0d6864107c6167c82795bf043e29e46728d0c835b1abc33886730ace313403290e52b7236da076c05b0bea08240768d47035a381c6fe8115021236246d281ab22e611b42358d691c063824663821e835b04846fe40ed80b603b40d681fb081304346a641fb80b6571c07b81810ce219cc10486331ab207ec62691530692355c0548547080e35343d280ff0df634f47638ce51a76088c6a241ad81da03f40848d8f030203b407e810b03f604240d68e3483f71abc27341ad83021abc1048ce51bd2425c10c816b1ade383c0a48ec719821bf43a090590b624ab2076c20901da07ec0d68409024236ac8b981170242363a204c1211add06b60fd95bb01da025410486330a4210242e981ad0e9a35d46d891731b291d3605481d10f4e1e9483c86fb21ce1cfe0b7846d01dd174e3398115007e038c09f8d6f1b5638bc719816f0a8e00048ac45218cb6198493281bb022a0a9a204c65b2b76197c249915283f756ec076805b0cb6198410486332b8e34fc6a98d3b054e05bc04d91731a7a04646ac846d01de1c7c3c887ad03a2355c32095b7247e35720e8c54706a6101a0ddcd7b1b6a45cc6cd41ad9af236648b98db281db56ec076418587e20f8c32140edab6e198432e8223043606b40c0805b012a1abc32d865f041216940768641030a06ec0f38d451bda087c09083f314f2124c6578df2837719040c081bb1a7e35246ab8d5302de08f40548f7e83771904357865b0cbe00f410f811502420fcc0128a79070e124ca7e831305de36dc2c789ef1caa13d470a873f072a28420c2c65b0cba169433082a72b9237a40f389b281db56dc111821b00b617d432181bb01da196c32e85a50ce218cc6a28d3f1a9235746a9819303ce05bc03685931c16174c4e38a2b038e10740c294148377104c10f40ed847a091470c405b8376028402d8671055a1024148828f050207ec10d80ed012a56dca3386ed0e2e41ac29090b303a209140f290590b1e38641f88e128a4319cc6d284e920da36246de81572a4106ee02d8671055a102414781bb050207ec10d80ed005a373c6e681e520b241ac3768520881306ec338805b055a0a04076802d0812043408c874d1baa36146d0817b015e55ea3a6c80500b610240868b771b5a02843a64b77814203b4402819500b6102408c820916ee364411f95b72192519a5bbc0a101da19c402d82ad050200b486684e8900b19c402d82ad0812043408c81bb050207ec10d80ed005a369c6c58dcf248a13a2204c1bb0ce2016c156828103f6086c076802d00b20254339880516ee0494a9081571ac207cc2044d6183f60164338805b037603b410d82ad100a2ddc0928673012a54840ab8281041206546b180a11ac1358e6ea8da10e9236e26b0c1fb00b219c402d81bb01da086c156880516ee049433980952a42055c140802d0e9a36b46e181f321051d263a4906c8e9b03b40ca802d041223143a686f11f992dde14080ff052636146c58d911b12028411f90b2900b06ec338805b055a0a040fd821b01da016435780cd024a0a4c07b880519ca454c2b348059bbe385470380a1047a42ca0ddc05b03f6086c04a8661023e06ec0c682bd0d5e197c8f1813c8e931c6484388c4837707ec85e818e80b707ec02d821b0cc241fc02d80ed005a18cc0dd81072b8506ee339809503f6016c351821b1c1e03b402c8633025206ec2ae818e8e6f006c04141bb9b1e36ac02c81291c664e1c0c780510a7e154c39b86ed0f4606ec1d684048e6f38dc0be80af00da1c5c3f2931b048238bc1f88e388d470574a90405b81da07cc02d41bb8ce6519c9038349063e38b202dcdd3014203b40fd821b1c1e0654016820900b61bbc37b87370f5a06f40dd88050e9204fc5bb81571b82) (q (ReplayFast.packedGroup 6 0xf641974dc983ce437474d4dc78f5a10026dfc0a5015236fa6e2c34b22411d363a68e629b87419c0314dc1814e028c6dfce990e06398a6dec0a3289d36ee4628ea49b731c7c3c883329b6f097c7504db3a01e03ba6d8c471066536b60078e9f066a161c9274da5838e001e3f2800725f5147612281ed07de0f8c1f486191d623ab4755836f014a122c28e84069b471e4c7314c65834650bc56480648e7f11b40748eaf02de047c74c40659d2a1c0c74c8d910502076c2c3869b00ca019c1a4873f024e4d6c1be8ea71d520b9c198878d201a03bc0748471015a3ac4012857527411cfe03383490e063a64140812104c64ccc7578c651ff21f643208ea71d523acc173873f201e486a632c6330e063a647568c651cb63aa2632c0a90e7e07443d6871e80cb1c0c74c8041008656647538ea3051e368c75683610242019413193331d5e151c63290090ac9368e0218ea702423abc1b28ea500825664032826326661904a728eb318ea1adc49f4da185d20e626ccc17b00a60a0c3a1878b0eaa1d0400881d48e87002c00687429b2305bc0b88d839d2a0a747524cc188ce11c46604cc782fa05cc74a8e990206331c7314d7b8f1a1e3c806905f01d600440e74d738c6609926b2c17104721f9211fc06d047e1e2a6b1c1051d45074e83281d29ac3428c90f4d5d9d4635261498e949a830d4c4114d0d82163aba672c58f0661331e56580571d4202ac0f7802d00be1bb43c3906b198e3a7411b81930eb60734759828107e60fb47588eab230a4d8c0be817908ce3a5490a8e96998f2b2c75080ab03de00b402f86f50eb21bb43c38cc70b0e339475983f307da3ac4755936308e211a474a81071d5d339675081ef015608ec31c924f04ae082c74f4cc7a18a3aac1f682591d65330607c8e948457068c0cd9127045532be74f8e9b1d4208ac10581f11301316e052805e96ef02ac31d840695970d5c1a98e63023a3aba564c2931d4529e6964806693df01840f681f31d3a414474d48c5851e3a8a309c3772b4d098615786b504324d2413085d50c5a18cc3098eb28eaf01b497a425b84b60d2486e425b84b6029c74c870382363a8a12dc637048a164c0f588c5100218643ab941704b60b4c7528703127f0f9475848c58b2642043a08331002a4af2411ceaf0f270484751475b815609140f48357117d1c0e24a817d02e63a540818e98892b18dc2c681eb092a01b40358e9f05663a5a24ac23700aa071c38590570322065c3ea82091d3e185415985d5055e5272245c06f0e05096602b83550eb61e4c8ba81f503d607c47318ea31d3a3a6c08d90711d323a940b882592436003c17584951d56151424542598eb61e4c8ba81f11d3607d47318ea302363a640f58e9d20e23a940b88639015608ec12c820900ae1e3c84087d50f16456c03685d525563a7a3c9c79303ea07ac0f88e631d463a7474d811b20e23a6416f8ea48f271d6c11d863901564c623adc58b06aa08ec31c80ab0eae1d4c3ad90810f261eb490d83330c32101c1758519100b3aac245c3eb1d61121e7518109021a398c1ad8eae856320140b6817302e23a5c7588ea5242a121c2458d5f05624ad474e42b1a42a12241598e9f1d520424731810d1d5e0d6c23382b1101b0fcc75942b1856248fc00491628563164c0cb806d048a01546af8823066207943c790810f223a6c82f86f7101a0a04462878b020a459402e8e991d4e009c0b6817302e23a5c7588ea501824854245848720160ac48518024918b0284402c1051d311d360848ea28e93088c65545d38be64a7a290c6272282146e1f2864689d313a474383571f8d13a61a583511d1d139e2159430881314441ea41bba4663c1a076c0ed1e120ecc75640ed876a0ebc7554095814a43ec930405b80b602540768d430376044408f81051a7a356469f81ab08da11ac6a983ef1ab506ee02d8d4d01db03b404a81bb023604840848d851bbe36840d5846d08d637641f78de0837702546e981bb023a38d20ddc0ed1b1e02546e981ab020636ac236846b1c5e0fbc71b41ad9be6368c6f6851b1b0d03b604a8115021e374a04ac05b012a19c4339863301da0a0415695c7035a00fc07e806701c6045c6d58349027e49940b781bb1c6602a42a38f470e6a1eb420341bba4ca19c41568dab0cba196c32f864106f638e4717859f21c106b602d80ed0502571c33882ad03021abc1048d8f035a05ac6b78ec70dfa42040dd86411ff256dc71c8e2d127e0dec71781fb85ce486a0ddc67101da0a041568d8f041206b46b7805b2b8e060435786331c6606ec6d5810b24ca159c0d5956708ce3d120ddcec70e021eb437f87330dfa41e40a48031013619c4156867302de48d48ac8f4708ce14fc93284df07060d248998e2c835b19c40768281055a363c02d95c703021abc2fa8223043e00f46f48a7919ca49940858385081103b60c0805b041203b40fd81ad2b8e34fc0dd81231a7a0a3c8b984e91a9e34ec38c821b0446421c6a485211a8906ee0fd805b035a34fc0dd8d57012a139c07685f52b7e06eca8b44e782de02a4339821b2a42055c6a4813f1a8201b405b906d0dbe41e412087311aba06241f985451ab506b607682a1035a07ec0dd85f50812006ca8b81da881304840c086af00ce29e41be8383098e190c6f483f3081238cc2a28e36881336ac7178e2d1c6e) (ReplayFast.packedGroup 6 0x3a540328e9d0506031e00a8e95012602b419a86de80cb08fc0448eb105ae001c74b80c9018e005474a8093015a007c6af817b1cc61c0c74c816f00ca3acc11e870b03c20a0436f4065838e3aa400a801f03b2019412c8ea082f7005474a80891d620b5c04980ad003e0cd4383817b1d4a007c393433581123ac403783eb1d5508fe044823f1d610b5e6df823f87ca3ab2044c01f01123a7485d80891d3a08fc00a8e9502fa071c7548471000e3a5c04980ad05ae1d54036872a85af007c19a423f81123a7400f82d7047e0cd63a6858703b508fe752823f038e3aa405680151d2a0b5c881871f0f22022474e817d08e2001c74b80c70126007c3aa800f066a161c38581e11d660a948e786970d6e230211fc1c71d5202b400a8e9505ae440c38f879120f2022474e817d08e2014c04984870eaa08fc6d64487800e3a5c0648d5f034a161c3a642d78112121c74e4089802a3a5416b828301123a9216bc1c71d521dc47598593002a3a540be8471012602b43a687430ea902260448e9905ae3a840e38ea9000e3a5c00a8e95012602b400c82b31d3e01b427e8dbf01423ab47318e5104c513f60be847120ed02260e38ea90ee23acc2c980151d2a11c40038e97012613f403680891d3e36641598ea489fb1c0c73181c71d521dc47598593002a3a540be8471012613f46df8ead07c23aac0f68d7b10cd1dc600a8e9502fa071c7548471012602b46fb870b20ed0b5e00a8e9502fa071c7548471012602b46e087991cc61c0c74c907700da3a7c0038e97038e3aa400a8e95015a0acc752828322061dc416b47999b82005474a817d038e3aa4238809303d212542c98eb309fa1c2e03783ed1d5513f600a8e95012605f40e38ea908e202b483b4495a30e4ff419a42078242398a003c0071d6637dc0038eb3002a3a540ba806b038e3aa402980930e1a1e441f683f307ce3aac7588ead05d611c43cc832e800f071c75484951d3a164c00a8e95015a001c6df8ead07ca0f8475890d31d55001e0e38ea9092a3a7400a8e9502ea01ac02980930e16417c27e8ea103d6081c95e80071cc513f600a8e95092a3a7427e82831d4a071c7548175012601ac029870b0faa22fc2c982db0d6a0f0430c48bf838e3aa424a8e9d0b26005474a817500d6024c05682810dbe1d360e38ea9002a3a540568dbf1d5a0f941f08eb122c23aaa24ac01f092a076a393c8c503b113f600a8e9500d605d405680930dbd125600a81c7025e12546fb8e9502ea01ac7548053012602b404b900d090e440c1f98eb0892b32e498b859f0cd2032a130c3e31d59071e00a8e951bba22fc74e874d1cc607b400a8e9509fa0a0c75280930e4e161c14084951d420f8c7568dbf05b6014c3ab8e9f05663a5c03581c70e16064c3ea82611d3512561f88dc1002a3a5427e82831d4a125475948bf890e13f23a6c74d067a1c9a3a6c01900cd1cae1598e9e8e4f005474a8093015a0fbc1f483e31d623aac756817d00de36fc83b83e31d5a36fc00a8e9500a60fbc758817d01260fa4755806f0fca1bb4010846708d60d1c757837506fa3a9c9038e6289fb0fbc75880151d2a05f41f18ead1b7e02b404983e91d5601bc36f4487803e42ea158c3ef07d23ac42718eaa840f37042c992c71d36096412d8eac80ab2b2c45f8e62802b03040618055002a0af202acac91d3a03040628dbf1bee3ab41f283e109fa015474b8dbf1d5a0f8475583e51d62138c1f18eb30b463a746df8ead07c63aa42c98a1080ab07b43a640159b763a9400a8ea305220ac200acac91d3a01540608e9700d6024c6af80970e161e2c393905f0faa42043958eb3090e0fa41f08ea91d5a164c686801505ce4af475381eb1d42081c2ea8615078318cc1314207815a008400f8207026a13841d585f70781343619890c706a63434731448781823a5c035809315923a7402a80970e4e1cac759878b210202b4755907b1d620fbc754859305d6121c198472b815a0fcc1f6872b1d6137de6df8deb87ce3ab26ddc0c10596030c15c4ac9959216522cec5970b3a19ba672c3f11d65165600f81d88127024c00f859503b11cae83d8eaa8b2b024c2ca8eb3048e36ea078cce501e1165604980ad003e0f9c1f883f307da3ab47548eb11d5616540f082810f321cac74a84712206339680793628e57007c04985950e5607823ccc3571a82398a395c27701820a7415c459587e23aa41f68eab05d60fcc75883e71d5a024c05680210032357c2c3835506621e2439194d920f608f40648e968487458474a423d8b2a4242049ce9d048a3acc1f68eab07e23aa417583f31d6237ac756823d1d3e08dc75082431d4a024c04880ad00420064a6c82b31d2e138c83d87250e5642043cc839d0baa4d2474d81930db200b47318d4119c937ae12283e71d65379636486630bc937560bf82b105223a926b1cd631d311d1e1fb8eab01da37542eb82e91bc914762c6824503da073c3a387ad0ee61472132c5d71d3d075600f81d51d2a0d1407c41d59b7e161c0298ddd03aa3a740d18e9f00da090431a870b0faa18542eb826483ab37740ea8de180de09961f48eaa83ab09140298dbf03221e2c38587410e9e1f540ea82831d4a0b6c35a86190c66099410481ff03f23a7a6eec17d07de3ac26edc2470f15375e0f492ea9bab36fc1fb80ed08012e761208b9c87b3)))) (q (q (ReplayFast.packedGroup 6 0x8d40fc4007800e3a82063cdd502fa3a5204ad42f20a208c2044c35718b501960f28193005a316c0de873b0de9001e0bd8e63000e01942c38207012a3a7482780891d3600b40638ea90b160d74759805f07da0fcc3768eab1d621e1c9b18ea308e2352466040c782f6031c731409580ca16342c78eb307e23aa2032c17b1cc6001c6af81c9012a07b40f982071d3a3a6c751905103360a541499071051a01946b08ea706d207548b28ea883ab3a9c7528eb307de0fa41f1833d1d621b441eb80ed189102560e48eb3012a090c74e4095848a0724759817b1cc60254754931706ba075475683e107ca3aac75882eb00aa1e4437b820b20a23a6c0168060841705ec73182eb00aa1e4437b835d0d36082c03041d582f6398c1ae80071abe36fc12d8e9b20a2066c34d8d611d4e068c01787910dee316a04ac00707c60fbc1f48343067a3ab47588eab012a009c01281d703a90256037817b1cc60f8c756836f0c6a36fc0288d5f18b6025437b86f11d4e1eb4449840708063a642a083ad063e3abc229859d020e3a540be90c11bb6090475282af1d3d09160bd8e63048a3a748278e9b0112096c75480c787c6031c756425b82f6398c1ae802d000e45e402f8eab0dda0fac3c38eb1066636c46ae8cc0848b07247598243848a05ec731808904563aa41f183ef07d23ab47588eab0c6a0dbc245851d02f205fc0cb8e970e563a92115c35d0da902260bd8e63011201920e4c17b1cc60f9c7568dbf06de0fc41f68ea91d5643143c886f70456081c8bc802d1d36413c0e48e9c840f05ec73181ed03e6081c74e422b87ce3ab40bd8e6307da3aac1f88ea9218a1e4437b83f31d620dbc6df81c91d3a166402e820b82f6398c0038d5f000a00bc0168ea71d3641440cd8d6105020a6c12141c982f65524731417b83923acc115817b1d421894131417b83923acc6f5822b0b0e082c75481c91d660d541f6817b1d561e9c17595948457082c754822b1d3a163c0e48eb30e063a6412d83e707da3ab4755835507e60bac75883311ffa224a12dc1c91d6618cc1318ea10c7637aa115c1c91d661c0c74c81df249e076c6c88e9f0036019c1f383491d5a08ac12d86330c7636da12dc7031d32072475983e71d5a0fcc7588dbf00da082c7548057217208d412e8ea0847b01040df420b83923392103d04f1d3507260e485870b163aa41f18ead0b1a3a749278e9f0e063a6490c834906ee0df47538eaf0a8e0fa43a341f98416095a0e4c1c903f23ab47fc87931d5e08f474e82071d36079ca4b420783f23ab40e48ea9040e08f474e825b1d42104c131423d84ca493c827823c84cb07242fd80070b460994020819b004a15d42cf869b20a109962fd81c90b46081c75481f91d5a3fe4753834f05ce0cc484080570e063a6474d823d18ca50bc75084131b8218dc0f888531b2208fe11d878a847b07e47568ff92b323a6c10381c91d523a9c1a782e706621e248438e9f195e06541f084131d56097c1048b9c840f07e475681c91d523fe4753834f0f263abc86e959907ca3ac42348ea30212123c62c41f99046072475483550c6a36fc3818e9903a21e9c840833106660bac234880483930f8c1f48ead1d56072419e90dd2b4e3a9c1eb92332b320d8462141c98bf60f8c756863503921c0c74c83ef1d6215140fc8d110aca0df46e492191d3907e62fd83e31d5a1c0c74c83ef1d6215140fc933b0d6217d40b58ab70592256a0e4c7031d320fbc75883e31d5a15140e48a29143207e6a4d856283930fa475583e31d5a0cf486e95a72b320f5c91989ec838f08dc1aa858f16ee1e9c84087412231003e0b7835308da071c00795ae838f0d4c0b7846d07b1068e1a590ec82f71c0c74c83f31d6235042a28b7681df092475983f31d62064402b8dbf0336068c74d8e9f0416331c98e40e79d4218ec6e083f107d23acc75581db0336068c74d8e9f03e21d2a064c17d02fe360a063c3ef1d6236fc6af904f1d3600b41f883e91d663aac1b781f30c6a017c04a86f71d4e1eb417684070a823abc1ba834708f60694751409383d2370485f40898142358a032cdbf1d5a0f8c75480a11d323a54032846d1d5e047c75140659b7e3ab449f8e951b7e3ab41f18ea9011601941ae878d0f22403437b80ef26360a0400289ee80cb36fc75683e71d660f8c75483e100aa0bac755405586ba486a00ac1732309001e0448eb1101a022475882d7000e005474a8093015a015474c816f07d63aac037907680ab01540448eb1018e3a841f28ead000e019474e8093038e3aa42c987031596398c1f5825d04c648fc0f28eab0c661e3c74d87d50432099430a405581123ac41f28ead038e3aa40328e9d0b260b5c00380151d2a024c24a816f1d321c0c02a40c7838e3aa40328e9d0b26022475882d7000e005474a809303d612540b78e990e060f94731875b1d59001e0448eb105ae071c75480151d2a019474e80891d6202b4003816f01ce3a6438183f31cc60fac7598eab0b260bac1f28ead218e1e34806873f1d45001e19a80151d2a019474e80c71d460a040648ea5038e3aa42368eaf01123ac40038e9700a6024c3c5870d0e0a1bc43b9908702f608f40e482071d421b1c75982b305b63a7c35a81f90c3208246b9420783d2081a11ec0651d3a001c74b80930eae1caa0bdc1cb065a018c6d140c9802a) (ReplayFast.packedGroup 6 0x1d34592471b89321c345a7849b164a12845818aed209219948d187268c0f407c97f45cb8a72450223bc4230cf612a435090931032205c40f87b10f721f8c779901908ee10b42a4803902de034405487132149152e386875b08ce14f45a78b6d10fe220438d8b690b962c0c2a58b6b0946463497f8c13102e207c30186070f721f8c39f84d3164a108c93e90930e76152239fc70d169e128c97f881f0fc615243868b4f09464bfc40b87b91826181c301918d10fe22041fe8b150dd22c94211927d21261cee23a8f270f22068a2a5caed0b962c0c38d8b690e1a1d6c233853d169e1cec41688330f621f8c39f83fd0a962c5239dcb6d0e1a2d3ca93908f16c24eac15594b28a971c345a7873b164a126c900854b238a03340c08915241e554239fc70d08ce14f45a7873b164a126c2a4473b8f1e4b7a2e5c71b16d21c343ad84670a7a2d3c5b683ff0942172c5b58aed0e7620cc3f187bf238a2c9448a843124791cee5768b6916da1c345a7908f27560aac4ce83e504a6098c7c3471b8e1a1d6c233853d169e2db443f88810ee21dcc5b584a3231a4bfc609873b1032205c40f8247122a1ec43dc87e30e7e2c0c3c78b25084649f48498ef30a9211dc0b880af007202a438d80968f1f10c494e473f8e7e2daa3b9c70d169e4df454d902716062b5c24c84d515da2c94a5487bf10651dc6386875b08ce14f4332932f2ae6245239dc70d169e4bfc609881f0bf61f8c39d90330a911d6e59a899d205e2dac2e38b588eaf037c18d84608eab0adc927930c8e9b40e496f470d933a1d345b5875516c20c34581870d0b9e2da20ccc18d0a1606623aac70d16d216dc4ce4753862a11723a7c4cf23451d3638693a28e970fa487a4743867e1a64217848c8e57173c4ce470d8e1a1cac5b5470d8e1a3d3c96f472b8e562c0c39fc5c516b11cae386874316d61cac95394688e571074386872b0d6217cc43c873f0abe2d6458a8b251032126425f830b0f625092395cb6d083a1c343958643093212fc2fd8b350e962d0c28f8c128e9713fc1f6936b09e91cae20e872b16da1d1e31386428e571d0c20e870d0abe141c592864316d615941f88387071e0c04081848f0e551d0e20e870d09ae157c28592de8e7f17d43858b590d622db438685c516061074825855e8e7717d4a0c472ba4fa2cd2386c4150e1a4022393c2c312291c362fa9550847f08fc7e7470b949e0b2405c891488a3033c22847078e0e34bc3048d348e0f17fc3018d2c8e0734cc69c85fd1a6d1b9634c84928dbf143422e45d98a16159a25dc3950976176236dc5ef1fed1b5601a830f221a01da0fdc05703f51b4625192fe8c7f143c0b5462fa05e0ab230cc383063d185e0b781888bd718fc35945d78d2618ba2e9c5d30bae27b22f1caff0bbf2bd41858af68baf279c2e9830513b5174e99e89e6847b17fca814219843208f22ccc54308d20cbcab484ae8b271e24197452786ce14769aa90892ad513f67a3906321fd13b60b3804502c9125605e813c891727942e38c74890f131c86f44818a2e481223dcbaf1a31114e15f8afa866b2a8c9a583350b8a16e468e4335a6960cd469343d98bde4b8219ad34b0bbd07ee37281fa85fb17d42e942d78be2080c11842b185fa0eaa14dc5ed25ae3b4c1f485e2852b1a44353428d8c3a4ba2132c5f7046509862fa864a84b7105c80242598a2a33ca122ccd30a3233da121ccf919aa341211fc4e906c63a2a115c3952a0e52aa105c5ed28aa1792103c4bd238507f618c8ef683f310ac43541e18932468a0e6c49f27e907262b691ac832f17c410185ea82f70e8c89a41358bee2b42078c0a7047d03be05487e481cf18c4063c3ed0bd5024e2f7916a8113128c2548be8800f001c6e080ef1d5202241f780c71d6102260e48ead01de3aa400380891d3a08dc0bd8e6303d237040498ea7005e0d8c6f090c0812703bc754800701123a7411b817b1cc6370402882ed012637843c5409381261d040778ea907d23aac03780e7068e161c07840e782f6398c02880071b82022474e823701de3aa41f48eab00de1c1439181e9032e3a7c23380e71d4a078435a82db05020acc0e68e9700220ac409a41e188ce001c0448e9d046e37040bd8e6300a203bc75483e91d5601bc38687730fae07a40e48ead07e23acc31c905704120fbc75881971d3e357c29386171d5e175423d8481248d039e00380891d3a08dc6e0817b1cc601440778ea907d23aac037870d0fae07a41f78eb1230a1d4c0e48ead07e23acc31c86b71026149c75180e71d31065e0778ea9000e022474e823702f6398c6e08051032e490c3a783e907e23aac75985d703f9024e0bd8e63000e022474e834901250756017836318b5072607783e31d5103c600380891d3a08dc0bd8e6303d237040288da481df022474e858f02f6398c00381e9046e370411540e7823e3aba064c4ed027902260448ead07c23aac07380c91d51039e044826081930224756893f01123ab40038dc102f6398c1f38eb30b1608ec36d80c7818e3a8a044c007049205ec73181f506de07240738ea904b23acc07783f307da07847588eab050203246ae847101e24d8c00287910dee02220e4c17b1cc60dbc003863b03ea0fdc12481c91d52166c19e864913c107262c3817b1cc60dbc0038dc104b23acc1f68eab218a1e4437b946e837b)) (q (ReplayFast.packedGroup 6 0x1b6c3388531271e2f3a298c67126620b04541451b960a146c5e48dad17a214c422a85ad179e2f2c35694e48a37146c36d4d999b321b226dbc5ed29c9146e28d8b04979f142c99891eb002d146e15f8a3f160217d4998805b0c46146c9534b05960a2f3c5e485c3137136ce163892298e7136c7c14b05960a56cc2e18efc98e345348cf46078a2a181a222cc71088a3efa638cc73268231c26d8c6db1b5b248c482c2c715b91b6e15f82c312090c0e80186db060536962fb91049b4701fc5548169072652f26d0cbc1057e2bda6ccc3eb226127762e385ad13b92c1e2f6861f0c860f946f244e5872a0c2c2128f83093242743da87af0fe61f1c38a953509c9110600f844096032c1c58085ad15fd31562718c549b23080ca4781969b074b9c3754d7b8cda1baa629cc5305664fba629c5ef07460fcc2f4417ba37619a428183a302f60acc27c4a5598a629546394d738c524ba26b1c52d0d91226644c91ab03fe317a6b0c5f32009357e147942e9abb54840128fe3062f0c5c36f4d4985ce0c3a0f1c1e31a8d35068f580b89a6f18249b24d2f8a02475a696cf770b1e3eda65cccb91e41099603f82649a570b3c8ff408b8116017268fd0670e193466254926322ed34360b9818890df141c4374c838a0e157a63dccb91e3d2d560269524965b17c48df91c091fb23f4a208a4a962310c47f449e393c62c4468f85c918f52c462de85b118e5278e4f18a230b5e28aa55ac3931fbd2a962878464953355c4552849f1531292601f80668ac704742b147ef8fde0f8c2cd947c92ab2ad4524494d92aa253428f895e94f3457c83a850921e9178e2f18b21060a2c4251acb2d16aa2cf23f7ca79153614de3f78537268631c42e88a208fdf1fbc641947714691fbe99f87ef2685341e1bb80669a0b0d3cad24cf9979e2c1615f8b0499ef05f42388db31b6133ce034806f1d7d33966dc80ea8b4f1a7424985a704eb19b413a4cc793e232a42e18c9e949f19ec52740798762100484c80789983132c283846484eb405413a4cbd80d63eea65cccb908e211ac7d94cb99f6a11b47de4caf8bfa28ca64ec9e508c131962158bea98c719bc62fc43f087a009212dc5f704b531265fa82bf164d29f624f84a91401233e6138a7d187505160188145245d219e1f3855e89e70aac348929087a30f448c043a1842e080c1d084f30ae631249b391312342233a279c3a1042e080c8cf88670c5213ca1d0c217074213ba279cc4926cd0e861d08217040619ac1d3c2db056d0e8610b82030be20e9c277857318924d9c31083a10bd113be0cb83ed233d0e9e10b84ef09e64ea41d3939926cd0e9e10b828d074e244a277c217040617c42b98c4926ce13bc31085e898b7011c0e244ef8ae6085c1018273238217c4467910509de5242467c91327520e9e2d689108743080c2f883a1074e562400c88ce9893244c2db88e089e719c40cb8203290a1a4413984f31fd2470255bd403057e2ada622ccbd1a2a33c424d8ccc988717c42bd82010bcd2e9e6e180ea973b017c43f802b000d2e3610190f096db11ac3864b6b988a32341848c9c96d3028c0fa90b122d92d565aa851f165d25ae7f38fef2779214ea05885291e725ac47b85ad11e525ae2d885c712d510de21b849096c334cc69c85ab1a552d66a6c93a6969f11b49b14b43a01e1c32383c35116851c0e383870296874484017954e966b4b748689362964b11a42358f1c962b0f6c99583d49607134c0fe46e989a61ba257cc67f0a2e1af243cc87907de46ca093c2ad024d2bb657685c70ba22f22576d49913892b5e39890790e192b4680b924a959702648884ac9885e47ca55bc2c712492aae61382bf16b52a8e06180f8949f19f433b8ba694531cf43448bbc94330afc2a449ef857e2be24f3cbaf1a0d279606b80df00491c6e0b6871a8e4f1b6c39344878d32121a293c02f0a4d071e0f581c6801f02a400741d1815207424f0c6812885267603694d692b7028ca37493f89fe478a48ac5ed27051efe00f87be91f30ebc6d045e186de1782462c4d30ead22fe10d825e873f13fc1cf48818132512243fc0291ea121e625e94c290d711a496048678bda4bb2429c5012349208e0ae91b09027054424a480d8bda4b5a402c069287112de21784b68ca3170432842f585ea23e23dfc01917191e6606e8aaa8f27028c8bd47738b8a4f723b8cc5518c6146462f472b838207140ce92768e37026cacb470d82ea517a385c04905de0f0c19145e1805a07cc62d40c9817a056406444e98bc2404a0bfc17f0d6e49c211fc23f09d20d6c1a9834d1d0908fe11f870b06ce0d7c744470b9f820db4741423f847e3f0a2a5cf911f3915265ac854b27da2daa204c54909ca0fdc1c984088a771a5429d454b8e562d842a58b030e1616d45b4470b8a962c0c96f870d0e162d3c57985f5270a2c548a38b43164a54ac289851727122db22a5d5370a96131459a454b8e562d845b6867f0e361c345a785190a961dc45b486310c0613747ee47718e1a2d3c96f870b0e362bcc2fa940d162a451c3d88b25236a2d62395d2df0e1a1c2c5a7868d0e562da457985f5270a2c54a72914716862db459285172a564df4581472b8e56566c581475b8a0a4a8a3a6c51925a51cfe26a91e924791cee2fa91468e4f563405c471b8e362cd4262871b166a1c345a78b03094e) (q (ReplayFast.packedGroup 6 0x23ce62f84f491e30b144ba485387d20e1a422c9cb133d0b4653e82d08f7327948ee47998952127c649477393860afc4cb4755872a3f62044c08917fa127c5f646e5a7c22512366c2c715f9133e283867301ba06342678aa50ace4bcc655816a83f30afca3641d783ae1b942ce8dd503f20b4cace87b88d970a942bac05b04b910de2ba859d0f3223c20fcc1f905b21b341f986ca83f309cc0eb84630dca0fd43b985bb108a10dc670918d0da20b2c97881f919f910de42281d70dca1dcc2dd83f508c609cc169869f0d3a03dc2639039086e50b441482cb0ea921160eb86e50b3a1ee63b987998b76368a3b9c1d70dca35f42ce46e583ae16b42e386db938e19be15f899a886f144c28b8437141e16ec67e44b7895212dca16463f8b5a171ca0a84a913f5167661185bb138912de2dd89f888c7118c25b43f587ea285a2bac69f0b5a171c47982c71335130e50185bb19c112de51285bb1a4112162e385bb15762d5a231c5ad0b8e28b220ac69f0b5a28121fac5bb1a110b4e3b989dd0ee61b6c4ed41d79baa18946ea81d705a6104c324933320110f562f6861d0c850d168ec882c868713d4357866e85f349f449342d385a637540eb940b0c4a0cf41fa42d39baa104c0eb42a7823e041c153426f84de32ea168c9f5094627da152c6ad0c950a8e4d182bf139d0a5e8b3821683af09cc6ea81d70c46122c2fd8415052e19cc1a2869b054a144c29e8c130862140424c82a30cdd0a966ea81d70c4617ec20a8297068a2bb42458dd510a60be425b8c12854715dc15141d784e6105414b83451baa075c1f283eb0c924ccca72853d15da499c70c42a38cd215d424241d7868a37549538415052e1a6c42982f909160b4424c882905960a8c15c81d705a60a9448293ac85a74a9c14d885305f2122c24c882905960ae4576811f02320b4c2cf86690aea118a169c67307c616743248fe3162218fc03d825c85a33754a058345052e10543398aed0986075c16885f30a1a103c1ea83f5063a36fa168c1d71baa4a9c34d885305f2502c2458677096e410c4148faf1fb2205c16582d305a20a4c3dc82b91e4a0d0c2cf86690aea468c64e943702790d0e339832b07c616741a18fdb08421fbc4f284751d26489c78544b79bca1e62242c9e508bd118e70c84630171105614b84cf052e375470784150c4a1a6c25b859e882b141c33485751c620c8c8f942f989161dc42e885c527ae285a14bc2970c4a375214bc3450a5e375434f841509be0a5c289829d05f20a3c16588290916539422285f30ba20c7c2e98f9685f31a6c1a28297082a37543b7853d07de167c3348aed2ae6386214ec3ef0b450a5e34f8345082a137c297869b0b0e375414092a709161214165882909860a5c14e828f1e3238d417c8f9f08e233dc2e885c514050be61f482f90b3a1fbc094812b200e21140c744859baa4a9c2458345082a2bb4242840f2905165e1168c5b045d121634f84df0a5e0c7c6fb8cee882b0d14297869b1baa10542898485059620a4526848a8a97444c2a544859baa12dc20a8dd50d36130c2cf93170cba15cc24292f3293d14be708852f0b8e316424f8c4e8a5f275424f89d2882b37545768e19082a5192261c5a3096f0f8ca3e44858d62538a1a2c5970a2612dc6ea83450bf6188c609848a868b2bb470c85970d36121407b84c3068a11f49f985731baa02e42fa91c8890b19a4242859e868b0d14372448b8a5e122a2cbcdd50c4a165a297c5d10a5d165e34d80f71c76165c1a2859e9c770d142d14e1985860afc6d885d111c114be2e28a248987130c29745978cd2165c24b452f8a5e03dca784df78ba62b262e385d12b6512de70c84b71bee12b456444b7893237547078e3b0ce610bc9f884b69c7738647088ac9931a171c57f44b7896e2b22718d4af08bd276634f8e1126ba171c4ec4e19857e2bb2709c6b10acd38462e885c5095627e2707c5f3083640249e14e0b8cee145c8104ac986462b2232cc65915d13826a0584f49c07189419e85a29bef2bf42e28b4a9bd72ffc2e28bc29bcb12b42e2948c88ef146423b4dd59baa37862df8ddd8d3e233e46782bf24192e1e0eb8b869bab2aac2e6869f1b9348346e1c2bf1389370616182c715d136fe7f1859c9b67308c6d1c2c312c12b3615f8acc9b4325d416488e69a8318ac9744c6f902e3fb409d87f10a2646ac33693a698af111473a47718ee2145c28f8c5697a301fc2888166950f50bc54349238a22368a482c73b0ce6143c6a046078946181a36dc5bb18dd111622289050586111228dc61f0c85111636d851b088a1cecaad46db8db6248a5e5cfe308bd219e43386c8960b133c0c74a3f947e2c141d883af1db92c167c983b51dbd28fe7708fa507663e52222c51b29da11123ccc2bf29ce2bf2231d1a3023e03742878463241e1e6402483228eb7507457f451b9b422f2c28d8a3f17922c1456e8db30ce21c9c3ad8bbf178a1394a778bcc97972c1451f851b17922f442d68bcb29ca17b46ddc5f5160302e410b4a3f960219c428d8a3f0e4e1b6a51fc6db160219c428d8b05147e1d6e9c285ed0eb528fe5828b012b6628fc6cc82bf15ea2bec27285489b33187c8cf82030cc63662580cb05057e28fc5808db98bea5392298c3af2041146e2988bc90a36136c87b89b9150716c45e549d1836e2742298cb050a36) (ReplayFast.packedGroup 6 0x33323bcc0470ef132262f69252990b4fec662428988d60a22168c2d11436282c24d89fe990313fc29691d1023e157a4aec0f9024925464ae89490936254263bccbf0616326a63acbf705862522297c52f088931be340867f19c1295624b8a54975f2ebc654453389b214ca632ca9f192201cc4a44c619d923bbc00346c586161b1262fc31b1a5d31661bd8492982718742b9950e819303249d345b9893a2522245c497182616e42454c4f98be13da1d4c13b0a0a10f41d484fa887310e4a2349e78b1a162c7b942ff8cca198c17f4245848a279a609c5b929f12ee6a498d051f8e0d547e14b61999a17fc667449796c22ee46624337866e125a5dcc3050612327a5b0c30706123242429c85316c12e3e64b8b8f059e2f5a141c2831771214e42985b30b7e34825f6c17d1e752ebe1858ccc848b0914680851519d9279e1228d1288f72ebc23d89e70a2a33d2543c4250eb9125e24b810109190d96543837106ca0dac74241bba1c642ac97c40ed81da06ec7824b8b80420c92576c30920352a1e5c5836106d23a3a406c61d101a2a1c76945e78bce39c255dcaed15752f265e4858d0b1e3e8a5e4cf670b163dc22f3cf6706ae3daa073c0e70bcd15e65cf857901cd2e7e8a685e697173f1c1b78e86962301341924aff805600a40034aed98fa2bb212cc0a10315090e12c824295db4e54642424399ba345c28f824284b3335412c824295933e8c2c78f70957731dc6404aa5a43a4ce47d64aa3843e08ca329c653089d29f6282813b2725248e818909d019a248a53dc21f1ce1298e64584a31911293e052805c8d9b1b3458e84a3163d28f606e8a0513c928a61ca83ba927b29ec49e475b89a61d6a502c27903fe125415e44098a2a10224fecae3058a29aa487c2c3121d27de15f898893eb0afc47049e3857e244a132c26304c9277e16188e093bb4fe4ad681b51479240616182bf120127661638b1285ef0d1c17b845c92ef02644bb49d78d3e14da181c51106050b4e16989e2828b027c0a249d58cf628a24e7c0a92245272e0508f229353106c6b049a78a0a47523dfc0210f7d268e0358cf285330a64551499f80a241524c6c051244125de01a913892df029c6b240ef82e603ba4a1c5f12b110bd634782f48dcb1b9425484a3128525a6851804d064d24f66328be89277298ca6e41f983f25254a36492796620afc5ff4921a78a2c8200bc921002e3772491c3011245248600b869f0b7e17346e448f59fc64a7246dcc17057e2d2a46bc5ff13c1214e69485ad1a61208646d919711ad1de611180848e8712e43a1475393fa330a33ec67d0b66531a39bc10f0acd1b36254849f165d19f647a85bb12d119be34f920c8b3b0cf460244b7a7620b1ca0344378b7e24d220acdc1286624ba19ec2bf166d005e00b86cd0bea451c19e43f5883a241219ec33d086d0be625c91ca84c3134c22f84d30ea6279200bc33d0d3e075c3668415055a0be42fa80170b3a0984124805b2a320b6c5da8463148e075c25b83f50d4220843bc866f059e0afc4c485c715a519be7c782e30a8a20a2261c2cf1311098613086cc88a3012c0b144158826005a17cc6cd002e104c2fa9519067a1b2c0eb8bb505f2118c98484c2867b075c36685f5002e546416d8625067a380c98b942f056d0be60eb86cd0bea005ca8c866f0826118c2288499096e503c80483f10aca0e3c1c381030602123c17c841488a31b342fa80172a32075c3378463176a1a8440c87b10b3a1b342fa80170986503c2fd896b08a119be2fa8e0303b21cdc04a44518cfa1144429463fa81613e2261c59d03ae12dc35088171fda1da426185bb0b5a18fc4d844c38b3a36cc2e3866e882b1054261426fa83e09ba122c2450a2e4e02471c42524dd16762ce88df8b5a171c4e3463f859e4ef4304858d29e6152225bc63f0d3e12dc1fad41507e91b3600b86cd2b3a02e4366485383ae238c2e389208ee3134c8f646cd8d9a23f42e388df058e25ba3adc4190632214c877445183ae11442e382c715a511464c489b113520c2c22846cd858a23f416493768cfb075ca2d8b9e802f005c169448b860a2daa00bc0170916268c28786730d3e4bcc29b448b891636c232cc5070bea45222e8cef1260914be6648e7f06ba3e72103c9e5040d122e2e2848a894b0b1c47241c98d9a24ea00bc69f0a6e249c00b94e50be61ab422281c90b8a17440eb89cf13f219f495386930c460a742898a030ba64ad481293ca802f1a7c29b89270a5e005a0e4c5c5094a12ac658401783ae249c00b85f50392196463a8c5917162f2416788290a26147c63082c327ce24f232cc1c9091717444bb41c98b8e17144e9848b124e005c0eb85c50b8e269c2fa8a4f0d42205c7f6875b039225ac3f88c6f0bf61dc4998805b0c8907262e28deb0cb22f3421181c88eb717146d84017802e267c3ad49779afa2bb200bc5c50b8e005c6d049278d3e14dc29d848b13461a7c4938537131a126470889d915fe0b1c4bb893c931b1a7c2e285370b8e12644ec898d058e239c4bbc9772661249e4e5892715d9273e0eb89b10ba22e2a4e5c1d70b8a171c4c689a713a6277c821856d102e0b1c8d68fed11ce10944eb87510a261fc457649a3933e23c647885c70eb523c6478898c933f17442e2897593020b144cc4927959235f2433c047009605aa299c53310cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206e0808f0e8ffb0acc7ae47df8ce21c9a3edc13b16591e3e1f885a48ca70db48fb44a38b0a1edc32943a3ab524572049cd6b0d6a285c50180930946126c2508a2313f2276c6df878e8127288450b8a0301261f743ef87db0f92206c7f688d713c2549c50f85fb143a17c48b583931fbe283c2828aaf25fe288a049ca21142e280c28c87fd10d227b447388d713c2549c50f85fb143a024c1c983a3141e10ac31a93d491cf288c5018a17105e206c36847fd9442285c50185190d6a36fc4f68869093612844fc89db0f1f1e3c6b28e5a89cf1a042ff94c081cf3f8407341e78d0e19fc5de40ed8abe142c9bc80ec830b142c6d840ed81da06142af86b10c96409c7c186670d224b3c1d341858abe142c9d440ed8abe142c9d481e72786320c18f855f0a161ac42b290f70c96409c8008f830982199c348810504ba046c0c2836513de044416d83ed044a0e9c10d87fd09ce2e2c9a380ec89cf27bc27389d111ce033c4e949d1857e2a0a3fed3971611139e0768eed13a22bd2112cb2518f5079e2af86b121ae1ff474185650abe142c9e18e87230208949bc84ff0d6217ec12e8e850c42189c1958625071e56fc08d81032406123c2738f6f03ce3d6a3fec5650abe142c9e18e87230208949bc84ff0d6217ec3fe832b21ae09741c7811b0206188431386252406123cadf84e71eb2079c7b647fd8abe1ac43fe4e838abe0fb42b2850b26f21ac474187fd8ffa3a162b2855f0a164f0c7439181044a4de427f86b10bf6188431383f10c4a0e3cadf811b0206480c24784e71ece079c7aa4e83869214fc195846909661f043c38cb926c60e3c08d8f148ffb097486b46ab88d23a0a112c3ed0aca0894355811b0ff908967438e850abe142c027825d044a005c9d44e8787e20e1a742c55f0d62435a412c519104a2782741c34d10d61e343bf84b29d031bfc1628ec69cfb0ba41d9922d231e01da4b8c97116b939de036912e9ceb18d42014e7389c214f2652cca519524e746564b158bde2c5247fc8ff14a539b6a438e6d2902528c5294e6d9446520455f4e6ba8463b3a5e1c42b0a3e450a3b6c683050e1db482049ef93de2f0a731c35712a1396e51289ed143e288450b94d1141d2bfe26a90f692a32bfc02e46e58dca2542728cf7b08d63c42723c0a100c5391672281f503da3d82722ce7703d639ca71dc0a9263d386602b806f0f1527764ee95ad15d206cc5384e1184c608ca267c6730a1e384426792a29c2319cc28791ea9c1f17b45234e039cfa3a042718e6c85370a6c34d880c9bef104cad041bb86ca0f8c0dd4deba38219ac0cb4de58ada3fcc25d87cd0f3e18d4a8d4ddd82764b3433082bc83fb132c0fe4229a99a08a47fd4cbb9032205c3e48fed197537561d788149b930d2c2014dc18ef64cda65cc7170f0e11c477f931a994300bc02e953101423cfa5cac44120152e2e6508b95059e2f72592cb25197128c632094b8938b00645c549b993722712515c50527151c261f9870889cf28ac518856f09cd31866308ec3069a3b2a4a5c517129536fe338958c9473141ca1d44e7941628e44f88a1509ce28c21edc40f07b525b64b688f69a6728e42d88d329983141409d82bd198243ca6d9c0cf13fd23fe54f80cf11fd200e401813506020e4c7d849b9937a0c244dc4c5fa55e0eaa070c0e1063652825a4c0e118bd2c2e1848b0a863b0c5c5a4831d01c211922e8c31f0ba10d161a289e09b47108c3429282986351445a94b6598620afc5b24c3ba09a2fda5b7cc3b057e2dba6d0cb5325722ca2628ccad0616333a128c69704a12dae5b5830b18a1298e8dd83f307b11e663cc8a62973f09cc55240c7818e2e7a6bec1ff29e9359694e866909dd094616c82508833142c0c690da87ab005c21b85111bc20f5403f8b8d00b64bca1eacde1002e1a7c1ea8419101a0b4a1eac3d51bc1358690682c512e9357609b82bc90ff428443f4d2f823e04649074cfd8bde14449b58cfc9a2f0c2c9ff917681ab04dc06a816497db40e421b417982f22fb4786417982ea05e478d4d058156028c73f4d01833a45fa03ec0db00f933f61d186ea99ef008c9ba49839306408a635c20325e619841d34983840a31aa1eac0170b8e0f544c14cc187264182437c4170a120c6443784cb1982159c1f5907307ad18a62b9862929d20cfca1793b299e719742774cbba5c632ec94d417b8746065c6c8866902f533be10183a6929714644a543a185860e82676c31b08c933860e58b569057187c41544e78a3e139a227c30b089d10de00b82170b5a12dc146843692b325641638b4a98a30c1c62844398ce210e2627c505189d275623389d4862f10cc18b41e183c23132629c0451ab905fe123817e83f70d3c0fd417b98a605ea3a6c6810e993356583861f0bda5022664c56d2861330e6a09478930319cc4c04abd9b22284e1f69278930317c48fa448583ae12144c08017101a1a7c162920c9303005c4068975942626042e68abc8bf308ec2fc4485890a25d44c1c5ad130532fe00d81dc9307260c162899a91e750144794079813e01e265dc5fb2595036610280d899635364a6f4acb963e2c3c57e83051f950a263b5828887730ee456549439286012416b4c9f8bda1874a074c9d821e0e3a4b6c5c312d9325e08d9434930b23dc4f880731309324e4f885c31951322e4ff8cc50b86) (ReplayFast.packedGroup 6 0x37c7b28e8b252e0bce1f18f6a852b3db40078ac701be3d947ff829524ae0f947b58a490a7a138473895310dda1dec99b8a20852b3dbc92b869f1eda037c7b282951e7a150c35590f71ece0d1c353801d0d22019c63f4295821e03ec7388f0f06ce11ac4f740df809a16647b380df05e63db414a8f6f08d21a7214ac2f3001e037c7b68c4d0b323d9c1f28f6b06a627bc584846d1e1e03ec14a8c7e85e72aec17983cb079231ea179cabb075a003c06f81131e7a040478781171ce2028426f85991ece3dac2f389cb08e23dbc588844505e20bcc17795a31ed2138453192dd0ef61e8c1f984031ee216a463e4abb801e0c7a552c6350d470fcc7b840df801e037c08b831f08ce16647b38e710d46280c7b54a3782263cf2501ce71079a3b541de8f6910370d7474c476da6063cba351c0df08ce16647b386a31e7a272c40d46a38226037e233876d0b323d9c0078f6d01be39c41ad8a37075a2a947b58a031e7a2aec3c886f711021a8c76a4abb8b323d9c007832f05ca2c42501c35b139e1e9c84086f114060cba552c3cd077a3b5474e8f68946f16647b3835b001e0c841778f691d3a4d8c76a878d104646040ab87331e7a04fc797935502da3dbc7a387c387ca3daa38ec71d26c51db62cc8f67001e02fc05d80bd202e3c3c79783ad02ea1db4233870d0e3e41e480687ad0e621f0c7b684930d1e485c51b8e71021e3cf44e78f6b079a3b540a1809b262128de379835b146e22047b583cd1da91f0e05d8f0f017a3cbc3b684670e1a1c6437d800f202e0eb42cc8f670226045c79e8e710142272c7b583cd229e3b523b6c00f202e02ec78780bd017e16647b3804d0eda3db426f81171ce21a94345835d13de11c47b7853d07d6460a318cabb0c623dc23b6c46d0d3b27bc1ad8e968b33013400790b48393569c095400f8b323dac5a78f6d0f86094400780dd039114d62358ea6801f003c7b385991ed62d3c7548f6c85ab54c437b87ad1baa3a7a128c35f06da3d9473880df809a019a06bc0fd1ce1003e5a78f6d0b323dac06f825101ae10bc2338b4f1eda16647b5835306561f0c787848f0926144c34e86950a6a39c40878f3d0a8e003c57e8c6d17120b54134876c8a6b28dc6b5900d1e7a1c344098f2e84a3035c5a7832b04a214d42474251969e3db42cc8f6b01bf037c2a3820b81f63cf206fc0d708ce2d3c7b685991ed60d4c22184af01fa1dfc51b8e7081af2d3c7b685991ed60d4c3e18dfd13de11a42368f6f1e1e037c06b80dd01f6447c79e854704a247b4280843104e62a94633844518da0fac1f98f710c12180c6348cf9041605ec58a425184a214f2754c5411d4f0fbc7b74ea391021bdc3d68ea308d211b47b78f0f01f63cf44e783b114413a8e51b8e9d0efe3da42578ea18a8233661f58f6e8f870d245a78f6d0b323dac22180dd19b2449492b91b11daa1f0c750877f0de622047388377021e3cf42a38ea29d43119c258d37909611f0e7b580dd224a46c476a809f24ae10bc1a48f6d08863d9c1c7810f01fa3cf478784870a8e51e4a2686330f863a9a66cc0dd06922d3c7b685991ed6110c7508f67070e0e3c18c9181021e03f476a8f3d1e1e027c2a3846d289a336450087c30b863a9e3d384069d432d3c80080dd169e3db42cc8f6b1d420e440878f3d0a8e3a8c28683e91d4b0f5c87a90749d47457c1f48a3f26f2326a750c0dd069216647b5831923020ddc76a8e71013e220437b87ad07d20fc47b48f71076239d25a7cea1075a2d3a750c5991ed611647b28e8b0886045c738802f2a621bbc3af8d49061e3d9c1748e9f87d23da2745c363022e39c25a7c4591eca16647b58443169e3d9c08b83e91ce23da41b1802f168754c41d782e916852d3e22c8f650b323dac221834b05ce037408b91b11ce23b540179531076a2d0e7eb86ee8b333a2c7b283e11ed20ba45a183e307ca3d9c7b78599022e4a5c25e89ef08e2206a2cccf6f1ece110c7b6834d08d216644f793df1e792d0e7458f6507c23da41748b4308860d242698f6d01ba46c476a803507660c3c3be87850f0e1bdc4408e7106f603f47b38b4f1e1d3a2e1f08e8b070239c41a48b4307c63d9c22c8f6d08863da474782eb08d2166474e8f3d10463b52745cb4307c61164026841f07c20f9c1058e8a9d2f019c7384e8ba002168c5e4801716c92d0e7448e8b1eda2d0c7b286df085e102c74b4e9d86b63a625a1c3bd1ed22d0c79e8e8b1eda110c1ac82eb0b323a3a74dc70d1e5d2d0e7458b430796452a74cd0d511012d0e7b68f6523da0f9440980fb1ede3cbc787846b168621aa745c3ad08b23d9408b8e710886044c79e83691d153a5e1f18f67069a27bc74ac4691d1f0f947b74e8b814200bc02e86ef0ebe3524744c3e31ecd3a1e0878f3c9d0b3d9c199d36306663da41f68bc880f3082403c4e83813e570403b4e5b820e3c3a36ac3b50da936fe850915490af0ed442b8cd6853305c40b78f6305323c3a6b5c46d1395287e23e8a1f1ecd320e2a3928898f737f43594b25816e2bd2584c46d15eb03f47874aaf82861384541c4951e5d28861f58f68829b053475b4a1f88ce11fc4e58f0e943b18ec7b54a0f81f63c3a501c0092ad5000e02887a70f461bc4077800300b927e67b583551ecd27b6382816f13b7042c78749d39ce227461ae8f6691cf13c479748699972)) (q (ReplayFast.packedGroup 6 0x3f4077849901be09661f1838c822702eca90400f9e1e3da40778f6501be0d240898f6d001e011401f804b1daa39c47a68e6f0b063de2089c0ef1eca001406f8349022e0de47388f6704b23a649b187071daa1e345408e6f201a044c83e4259800a037c1bc8f6708e23dbc1f28004801f3c3c002800f08d63a3a007cf0f1ed203bc7b2800501be0d24007837b1ece4d8c3c4878d0df640343868f2f04b204fc0a881571e7a3b5401a809b260d096606f8349000a0dec7b393630f1a40343868f2f01de3d9412c83ad0766457c76a425981be0d2459a813189c21252007cf0f1ed203bc7b280df0692003c738802f0262096437687170e1a1db212cce7100c222045408e6f20fa3b52098c0ef1eca00bc06f8349027e25dc76a815d02ae3cf47978d1f2ad503be00280df06920dfc1c083731eda39c47b380ef1e1e11b41f08f691d324d8c76a878d2a8a4034089c1571d3503be00283e101be001407d8f3d06e63d9c1c08e7106fe3db41a48f6901de551476a8e951d3103be09f8e8f08d21c749aa400582263db413680df1ed600142a38c9d1e79001607780fb1e1e00147b781131eda04c4236814c826303bc0988f65009a003c1368f6704b205d47978151260514761d88ed484db0014753425982263db47b580df0692000412586ed04b2293c7384259821e03be0988f6502263db47b580df06923cf4077837701fa3d9c787846d02de092c3d181d116ee18cc353424b8f0e1c5c197801301d50026054905323620eb41e18f6908021e9c3d286f10f2a55aca3380091e9a0e6410e83f32529061e05488810dde1bec9188a2081df00147b781131176037a002c1131eda3dac06f83490a8203bc09f80051e1e03f473880a5030e3cf40b99355222a1cc439a86f10f5a2204a3384011daa3d341d687791501061e507800581de04fc7b581131eda150406f834902fa11ac0c38e7104961c5c12c80eb1e7a001428e418781de04fc7b581311eca037c1a483771ece1a2474340ef9ed6044c7b6854101be03bc79e80fb1e1e09640c3824b88d60d24125425988d605f438b87d116da148c79784e11025092e05285410dda1e8c3e08063080e173425940ef9ed6044c0988f6501be03bc7b68f0f08d606042a08513069204ac1bb8f67091e32e450087c109661e8c2e6889281df05cc7b580a902263db42a081311eca037c1a480fd1ce201440018893080218cc1d691811daa01a4014888119061bb435580ee800705cc05487a70f52000c37887331102018ca3382591daa092c7a6907d1ebd04c60898f6d1ed6037c1a481311ede15042c48f3d04da3c3c07e8e712a62149c37b813f0f5a16a440a426d82e602a42a0846b04da148c27087251e5e02dc5b6909b0e3e04fc3d685a908011c9605e813d027e055c42b8ed484db02a43e287d70f521cd4200826d0c2d16267b581311ede044c7b6854101f63c3c235858902fa3cbc40984e10a46043c3e98e710de254c22c4c1311ede044c7b68f6b01f63c3c5b6900d0de654c40c3c10f1ce104c60988f3d021e037c089830107de0e22098c3010226037c0988f0f01fa0e42098cf6b02263db42a380a9026216a406f8349030e1e9c200418782263db48409369029b0fbc7b3413182de3dac0898f6d027e3d1c39787230df6335c76a815702623cba089cf6b01be044c08b81011e7a39c4787814d1ece0dd40c38f6484db04fc2d441879ece54c4379873302de38ec2a28ea6829b044c79e81011e1e05bc08b8e7100a23dac05480df0692272c2388f6f143e013451b8f2f00d60bf40788f5f029a3b54014814310160b040c340f181e21a8a0a6c1171ce2044c79e81011e1e05bc7b580a901be272c2388f6f143e013451b8f2f00d60d2417e8725016e0c04237847309ba1264007814d1c8e1bb43c3871720da29247a6802d14420baca25898d0b1209b4941875d27b227fa524d07d027e48aa17ece710de20bf251bce7100a2037c1a483eb1ed228dc378888100c63b545408e6f02ae41f251bc7a71c320fcc7b88e751cee08ec1d683b11eba3d7c91d8ed4943f045c195838b01bd1a26054854519721cb430b45a9875a0ed41e4d1b11da90bf644080631daa0a56540814da12e39ba06fc295146e0a5408b80df079213240808f0f029a0f8c7b3929713de11c4747414d852a003c17e81011e1e05bc1e484c9022e39c406f8f65005e014424c80cd1ed63a2ca9889ef0dda1bbc38b875f029a011482991b12a424c0c1d680ad1e5e03a403586890b523da41e28da48b531dec17488f9266e0c4418786d30ada1094818826d24fd05367b28f6b029a3b5217ec295022e39c41e480df1eca04fc2d48f6b05fa3adc76a42fd9d1604fc0c0815702c23cbc17e806b02da33e408b80a91ce201440179531030e1bb43f286ab849e1a9e1318f5e8b5306041e48295022e39c405086a71e5e16a40b086ab0dda1dec17e83e5083e0f847b783e31ed23d9c1d68c7885fb0bf488246ab81be3d9414a8117215e39c22d4c0df1eca0a5408b8e71005e04fc2d446a781be3d9414a81171ce200bc09f81570b533b542d480770dfa1a7637890ae8b530ecc2ccc3e11ed10f2614a80df1eca003c26f8113022e3cf473885370c66166414a81170791166601780a108ce017437686f70f0e1eb42cc8f6b07c644847b34599943e224c7b743c9852a) (ReplayFast.packedGroup 6 0x3c3c0878f3d013609b40a18a82817b00ec00483d11daa01147b6800511023a7437b84690f5a3dbc080854d1ed500260228f6d007602147b380091ed6551476a80bd1ed2038c7388e951d39038e07180851ece02f401d80091ed6551476a80451eda001429f838101fa043c7878f3d08da026c13689ef0286455c54140e3810a3d9c0048f6b008a3db41ad824c817b00247b580851ece01147b68ff91ce20d6c02280091ed63fe4738803b2a8a3b540428f67009a3db444086ed0de61c5c399877f01d6110c07180bb017a3c3c797846d0e1903ae0228f6d0076001429f944d095e3c3c23480bb01f63dbc2788228801302147b380451eda00ec1a980eb0f4e1e8c37880091ed2054476a88811ce203f40878f0f1e7a11b40b7824a82a30f0c8d840eb810a3d9c0758151008a3db41a983f7000a14fc0c38e71014a10041d6838f064108a6797871b1e79061e02283f70e6e00120a8c0451eda0d4c01d82ef1ed200243d381011ce2569c08783131e7a460428e89ce8203001429f80a5020214742004009808a3db41a9803b000a14fc84086f126c611a42368b091ede3c3c73880fb11023cf40048ed481d7110c7b380451eda0d4c0758e71014a05440228f6d06a604047518ed481d7110c7b380451eda0d4c002853f161212bc3e08787066502160228f6d0076001429f808501d639c41bb810f249603f42218f0f0a6a0f8c7b5856504a212bc4f787c10a521c5c24a8e9a81d70bcc0758ed502ae0ec474f4157808a3db41b688810dee1eb404c80050a7e1002075c0451eda00ecaa28f6b01d639c4052836d02021e9c378946700c63d3483e8a8081d701346834085808a3db401d80050a7e02b405d80bd1e1e3cbc0ba80851daa46c4aa28f6b01ae14d4075871f0f5a0404ad38e70820300ecaa28f6b236201147b680050a7e02941b680ee81af0d241bb8e71014a03bc3d386f1052a018a042c0bb1e1e02f47978175015a01147b680050a7e14d40759079201a1cc4379871b1e7a043c73883711101011606b8085008a3d9402684592169011600281171ce2011476a80290132055c7b5855d0aa23cf47b781011ed20ba41d981871e5e08a434e879684533da401d8131072d061e0a18e7c82af045c02c8e7082030fa406b4045800a00ec6fe9053236217dc02285571ed50116002803b2362142482980d707ee011422c874a808b045c738804500b23d92022c04501ae0bb41ba832481af001408b8e710a7e021406b8f6b0bce029402c8f6508b204041d6840102a30bf43d3410180b23d94052803b000a14fc8c083211daa0bbc4408f690dee0ec46e340d7810a3d9c002803b022e15447b780d71eca11640808f0f08e2280c56840d7800a157479e85511ede045c73880a11ece0d44017805d10d21bb2042c4d90009016601d80050a7e16a4a9890b7102900ee002853f027e035c76a815d02ae3cf4797816d00b23d9401d8f6b0152062439886f12a6239c404281171ed9021600280d71daa00ec0ae850b0932159a01dc0591eca035c76a815d1e7a055c797816d000a04fc29f803b1ce202840a8818880770f8c08b8f6d00b23d9406b8ed502ae3cbc002850b1bfa3d9c1a6803b077e105c1e78f691ff603f47b784f9091e11a462a403b80b23d9417381171eda015c06b8ed502ba3cf40ab8f2f02da01ac022813f000a37f40428187219e088c91d8ffb1e9a3d747b7803b032a21ac3c48b250dad061e104853f1bfa3d7c05381890e62420439c886b1ede08a47fd8f4d044200ec7ae8ef9032a440202cc0d71daa057479e81571e5e05b4022813f000a01641f18187049b3fe473841879ece14fc6fe80a103121cc439986f1030e3d34a338dbd06b63d7c7b690cf0aad061e6558749043a3d7c4ce8f5c80b3035c76a815d1e7a055c797816d00d604fc002853f1ed602a40c487310e6a1bc43d680591ece015c83481871ce2179c723946701de101c1268f4d0ef23d7a0c3cf6b00b23d9c06b8ed502ba3cf4002853f027e02a408b85231ed9016602c86131ce1016606b8ed502ba3cf40ab8f2f02da001429f813f1ed602a40c487310de237f402c94671e9a422c52340ef875a100202cc05901ae3b540ae85890009035e002813f0a7e03bc73885271e7a035c7b58589013222040c386f31ede1ccc68640d78a4e3cf40778e7101ae3d940028dfd0b323db422c837f0aae0f2c18f4599827e0f8c7b3835b11021bcc39993551d1d162695083ef0bcd149e0c6800483931c8491540ef9d0e07247b5800501de045c7b6813f0a7e06042b283ef1ece148e1a98af504db05bc30b846d04961cb20e4c0d71eca045c1c080fd021e0722077c09b0a4d035e06b809901363a1c73840d7800a035c7b680ef1e1e045c09f853f1ce23adc7b5855d1e7a185c0a8c69d0e6103be07780d784da3c3c0a880d704173cbc002853f06ce220437987330e36082a0a8c26d1e1e04fc0a88f67069a148c1da83b30b323daa291c03501be035a0a8c1511e7a00d409f80050a7e148c03b86ff0e6606240b98ea684db09b42368f67000a00d409f853f0a4601dc37f87330c2e149e0c68f3c84db00d409f826d0f1a1bfc96080771ece148e1d98e9e84db04fc002853f201a1ccc38686171e5e054479e40df9102026489b400f8d9a3682002c00507c2003c06f80ef82023db206fc005001e))) (q (q (ReplayFast.packedGroup 6 0x151c03a86350c763dc47af83ed1ed201e412f40759ed60024009804f00ee001478080af1e1e019c1bb8f6707063db408181571e79004e0898f4d00260824109825f1ebd004e7b5809f000a3c0401880750dfa420400480fb008601dc0578f0f0026019c081834907060ddc79e8f6d1ece151c8ac833102e62f241f98f6e81f703ec0a1c11304c5039610681bf1eb901de7b580e500ee050c0bc81878c6a0fb47b841799ed603947b680770256027c0028f010062101c3d3910f0f49050e7508f6c82570d4c06fc3e91ecd01de0728f6d00123dac04f80051e0200c47b483b100ee1bf438980d301be39c409583492b4d04ae00480051e0200c47b58f6d1ed20ec406f8e71013e01dc38087ad0802126c8be86131ecd037e1b680de81cb3dac0028f01006204ac73880e51ed20ec41b780de81cb04ac7388f6b013e0014780803100e20fa47b385e71cc60394405412b893200241808f6b013e001478080430706047479e810b1e1e04ac7b381431ed20bbc0bc816f00624474a5a83ad262905e67b5854519b1050e029809f006201a41d882eb00ee3ca437e86f90e2641e436c877b01a248d4135839908de11cc2b892828257047479e810b1e1e05bc7b580051e020fbc7b783e90a8a3da41d8911c80133dac7b283611ed63d9466b86f90ef63adc73883b5000a3c04018807102f23db40c3844302863d9c1be812b00120fa44f78f6907ae4cdc62085151d4d050e66b86fd0f0242041da814305ce068c2d58310830f335c37e8713013e00c436a801301a505e666b86fd0e26027c22490ff00261b52089c1131eda18cc7b580051e0200c40bc8f6907620dac741417987d2044c7b686331ed6027c0028f0100623d9c1a98e8307623da40ab8f3d07d63dac7b38f6d06a618cc7b78541294e101c73887a31972040c7874157800a3c0401883531d060ec47b4809f0a8e07443d48733031205cc66c412b813e0014780803106fa11f42418f6f1e1e040405787190df61c4466b807701a63d941d6844300864422089c1130c663dac04f80051e0200c40958f6707d23da41d880770e021eb42028f6b07de3dbc2a28151823a3cf2095c6331ed60014780803102563d940a1c3b506963a0a095c1130706569a089c6331ed6001478080311ce2044c44080df0dda1bdc1d887ad1ed20fa47b38cd9112632e472d8f3c82273dac1b78e70820300147808467090655dc78740fb9ce23d347af8ac312f103ae07d83e901d503ee1e19181000a4c2c1e182ef00920c9a075c0eb097a4792075c467000a3c041a4838306fe39c47b5802b014a017437687871d0903963778711227902fe05f8f0e81c702f478740bf817602f61f183e5250d02ee0028f01015e052401892350e3240343888e8101a1029e05390d8816f21aca9790fe810b3c3c057931a80b311a423889db1ed9002600486130a7e3dac0028f011ce200ac052836f00ba1bdc3d68045880e18d401ac3f11ee100260048f650a7e3dac01a82d5023a39c201ac0091eca14fc7b58f3d006a0fa44ed8f651ed63da41d7806f015214fc0028f0100a605bc88e8ed514f204fc30b90690e5e1cd43ca87ad11f210141f886011ee100eea9890b71ba900260028f011eca3dac7b680091e1e02bc01d8f3d02de13f40a481411daa3cbc7688566807706347b28f6d000a3c0422490010076005c63a403b9ed65684645875328f218d43158f70801300240818f651ed614fc01ac2d51ce100262ec85651e7a3d947b680051e0211240968009200223ac4a485c7128d00260028f010292050476a8f2f007a020c768934d1d490016002803b008a00247b280591e1e02ec01a8f6b0b5202dc07e8e7102ae021205bc50701f6159a042d5211da901660048f65010a043c738803500b23daa01ac0351d110216042804501ca00d47b380050aca04ac01f87d8810b00d40a6402f805e55aa01ac0091eca01147b6803b000a14fc1a680350886141c22e80bf010a3c3c236944d0f821e1c38b8cb926c61c347b788e71ed102160028035001201148f684431eca3db41a6803b0a7e03ec9d68f3d1e5e03f4738802f0142017437786f30ebe1ccc6a4871b075a0f2201ac03b006a3b5405b81131e1d00d601a80451eda00247b2834d065600ec002853f010a3dac20b80bd1e1e11b44f7848f0a52155424a8f3d01c63cba05ec035000a02147b58417001201c44d48509008a3db47b2834d01fa02f473883dd013217bc8b284450b0e18c201ac0451eda00247b2834d007646c476a80eb1ed20ecc01a8f0f01fa39c44bb88810dda1dec07d92dd155e3cf201ac0eb1ed200ec8d88ed500123d941d9803505ce01147b6834d000a14fc23691210f121e343af877f062210dc25940eb807646c476a80bd016e3c3a071cad70e3502f60228f6d00123d941a6803b01fa39c444086ed0f0e21ac7b7934d041502de01d80451eda00247b2834d000a14fc23691210f1a1dfc9bc84b2810b01147b680091eca0d3401d80050a7e16a404f8059080239c43d380fd21024da47874009808a3db401d80050a7e00241e884ff1daa02147b380e3017a3da41f083eb07da3dac7b785651ee2027c234881301f63cbc0bc8f0f197a02dc1258ce50f46181420340e3810a3d9c0228f6d06a60d6c1268f6a817b00ec00483d11daa001427f80451eda14fc05e8e7101fa) (ReplayFast.packedGroup 6 0x1bc2fc8f7100ee10143d3907926360fc47b34077802a287203ac053002a037c76a80311ed615140018f69007629ea029c031002a3dac2a280a900063da40028f01069201d47b380531eca00e417483af0076100473887a706fa1e0497b8f6c80a701d47b38349002a037c76a80311ed615140b980051e020ddc73880f101ae014a03ac349002a037c76a80311ed61514054817300063da417580771eca01d47b68469065e1e3484087330f4e02d47a3407780063da41758031002a3dac2a280a9075e00ec2008e710f4e0164840832e80eb0d2400a80df1daa00c47b58545015205cc1c182fd0e621e9c05a818880a704fc8c04015806205cc0018f69000a3c0400a8f65007201d4046805306920e141bc8e711ece028402e86f11c31014e03a80151eca000c7b4803102e601bc0298ed500ee020c73880510d3a1e2a041c053010501de0508a7a80a7023403a80151eca000c7b4803102e601bc0028f0101360ecc0298076811b3db404687c1000a3c0401880151eca11242a180b7095e0d3474440b788d23a22046c0151eca00c43c3886b1d1101d603a808d1ce23a2402cc0590061023600a8f651d120234195916507ce2f2203ac08d000a3c0400a8f650072000c7b480751e1e02dc73880bb017e038c7b392970025038e241836913dd02fe0c08005025902ee0028f01002a3d9401c80310692017437686f30f0e1dfc8908f6706f23db42a19222816f001478080b7016202fc79740b7816e3d7412080ba816f01d478780e31ebe00547b28031000a3c041f18f6701de02dc089c10b1ed903be0028f01027e0524abe8ed481c708ec05dc3e71ee101d600a8f65000a3c04018923500ea39c405d8ed5043e001478080af06920dec04f8f6680eb4034379808d002a42bc7b24015802a3fe403a8e70817f0f9c7b8824704821ff47b1407586ba3a2200ac0ef02263db405f807500063da40188173000a3c04028802b0142017437686f30f0e1dec00a873303120f9c1f18f711ece0bac9b1944b0a2a182c1ce40bf806200147808f0f017e39c401580a100ba1bb465c8e88817f044c7b6837f017e3b541e680e313de12f430c411381de00c40b980051e02150c12680f1805655ac844916e81df0014780813f0292551476a40b5827e03bc8c040b387663ca203bd5550e0900c67b783e500623db47b58f6f07e63dc403b83ef1ece000c7b482eb0c6a486c84087a703a101de7b68353029900c67b783ef006201dc74780df0bce020e10f8ed480ef3dbc1f280051e023dbc0898e710056028402e86f70f5a1bb4378808307de3d9c7b580df1daa012403b8f0f02de03c203bcf6f0106037c76a80491ed600c403b89ef07de3d9c0018f6905d6001478081131ce200ac050805d0dda1e1c19886850dee1eb43788057093201bc6fe80f102da0a640b88f2f1ec6030490a83f3053e3dc48518591004a064436980b3016a432c21640f180063da417587870662015c03787e501e23d7c1f98f711cee18147ae81430805044e04180312b4d037e0028f0102920022041c3e500063da41f78f6705d600c403b8f650226020c3d286ef01be0cc402b818100de3dac65080a924c239c44f686050d45044e7b280031ed20014780853f0aa23dac05483af0076100473887a50f521bec39988071daa29e409f810b0c2e3c3a06fc0770062000c7b4878921021e9c041853f0aa23dac05483af0801020e0018f690f861e5499b84e1088a14f203bc3ef1ece000c7b4800501063c02018c03100ed020e233847f26c6053c78740318692000c7b483ef1ece0bac0028f0106fe0e0c7b58e71015200ac02e86ed0f0e00c4198407787ca0fbc7b280031ed23dac1d780a91ece2a946e487a72102068c018c3f31791000e0188f3d000601dc76a405380a601447878075821639c2001c11300623cf403a8f65000a3c041f08f6b01520fa41f583ed1ece3dbc06f8f71069605cc2a28189027e05048af80831e5e39c400c953122ca000c09e86ed112613843e886030a49053e807923481bf037c03a8f650e621bc4a988e7121023dbc02c8dc482870eb491d412b800a3c040578e5a80630f8401881071e1e0fac7b780051e0202bc03a8f651ed6037c075c34b013f4c6c23880798e3e1e4489040758062001478080751daa0fa47b383e11ed6002404f81491e7a047473885e712a21bb40838f0f1972336203ac2ef00620f0c024870b09a60c9a018c3e900f23b5403a803d07d63dbc7b680051e023d9c234803101060eb41df83c31ed63d946e2954d264100c61f58f6f1eda3d9c23480051e0200c479780b100f23b5409f80b71eca03ac1f08f6b0a820fb45e485a3158a336a03ac3eb1ede0e4c03a4113878e0f1463d40fb820639c2072d4d9057900c666c83e11ed601e476a8f6d0726150407280fb02a63cf40b980a903121cd43d6812b0062224a07dc0e500f23b541c983e11ed601d47b685410a260014780915f07860f147b28ef70892157c4a240e580f23b5409f839300ea457c1e290750bee31ea03cc3e1000a3c040a7800880ef0014780814907c2002203acf6d1ed200147808e7100560f847b58541294e00c60c38f688027435402e40098012004c02780311ce2050c7af8a81104e082407240318012004c02780051e0201dc0578f0f02263dac018806702060d241c18f3d1eda)) (q (ReplayFast.packedGroup 6 0x40018f6907c60fbc7b58f6f06c654c401d89ef0dda14546e04013800a3c040048e71005600041f183f11ed60fbc7b88f6f00263db42a094a70c6618e435340138002004c23383f10e52005479e812b020e00041f78f6f001239c41f18f6b014a3dc42c380051e0200ac0018f6900de3c3c0be803900623d7c11d8a81133d00e60be80091ce202947b8805100063da403780051e023d7494a8e7704821bc495887051cf61f543ca861b0c2a147c1fd839a806300041f78f6f1e1e05f40048e71014a3dc402880031ed201bc01886ed0de21c846ed8f63056641ec797403180020fbc7b78f0f02fa002473880a50b0e0014780802b00a2000c7b4806f1cf600c47b1824702fe18cc1fd825f117e082440e8ed48063098c953943d05b5004e00082f3000a3c040048e7100560004052836f00ba27bc37b87ad00263c3c1f78483008a3dbc2a08f6c80270024738836f000a3c0401580a500ba1bb438b80011fca05f475340098002184c0098f6d00123dac00080031ed200147808f6500720ba41af83af08920c3c3be87830ef61dfc47c85d5002e3aa425a4013802a0542004c3e30003005479e8001020639c44e880051e0200ac0188013027e00240018f691ece0bac02b80151e7a01bc6fe8e9926c6164c76a87910e22054c37b8f2f00c239ec05880a30dae03447af81b1215a3d3402390ce806327e400a8f3d1ed6000401880a501f500c60018f6900123d9c9b187910dee005479e8001000a3c0473d80fa802700240008f67002a3cf40018f69000a3c040188f6b020639c42f3802b014a004a018c009002a3cf400080031ed23d9c0028f01020639c40838f6d1d3a0d6c76a93632a8a1e347b2877f089212c2004cf6700623db42348f6f0f863d9c0188f6d0002005479e8009020639c41ad80051e0200ac23380a500a6017424d86ef0e2200f407c9215015a3cbc0a380d2807b3d9c0188f6d0002005479e8009020639c41ad80051e0200ac052805d0dda1bbc37d877b08d23dbc01e8f651bfa03cc02c8ed523020f441e940599ece000c7b480051e0205141d88f2f28ae4b72029c0031ed20014780802b014a00ec02e8f650dee1eb420083ad0762460476a4031802a3cf408380008013005479e8001020e00c4738813f1ece3db41ad84691ede00247b3805907ca3b547b58049007a3d92004cf671eda11a47b780311ce2119c00a8f3d00a606347b38f6d06b6002400080c5000a3c04015813f002a3cf40018f691ece0bac02b806f00b23b540a983e51e5e3dac05880a5007a01747b286ed05e21b4c0c8802480133db409f80151e7a07847ff83e50a7a002451581531da901661f2800880a73d9c7b684691ede3174018c0151e7a040c000cf67002a3cf47878031000211b408e8f6c800300c40008f0f00063da47b3805326c6005479e811d06b23db2029c0051e0202bc0018f6905d61e243c68795201a0e6498d870d2a7e3dbc7978f6307e60acc94a40319e1e3d9c0018f69000a3c04738802b0062274c0299362806339c40008f0f1ece11c47b7835d000a3c0401580031ed23d9c17583e51ed6029402e86ed0dee1e1c3bd87ad28960e640188402807b000c7b49531014a1bb437b91650ef61eb447c9261006317f43514001800a3c0478780af00063da47b383ad00023dac0188f6507663b5401e9297013e3a3a029c78d0f22403437b808b1fc900f60028f01015e005479e803d22be4c9408e813f1e5e3db40ba834d08da43fc125870e80633c3c0008f6b1ece00c476a83e51ede05f400a8f3d00a639c408e8f6d08da001478080031ed23f9438f879106b24d8a029c0031ed202f440d40319e1e00047b583ad1ece005479e80051e0237f4aa28cab02a6057c797817500623d7c7fc8e710056028c0298f6d06fe157420f83e72b22168c169405386b611b402e824b0dd900c6aa28049219e42b2000c3ad000a3c0405780031ed23d9c1758057002a3cf403783b1075e3b547b2804923024924992813f1e5e05d401880a5015639c47af811d0436088c7b68f5d1e9a11b40008195221500c60ba80051e0202bc7b380031ed200c438c90790e46386409984e31ede0fcc7b8823b04823d7c10d8f5c806305d41fb80051e023d9c00a8f3d1fca11b47b6811d1ce2179c015805d03921bb200ac0051e0200c40b980151ed6037c05485451daa01d47b28077075a460409f81890e6241e40298f6700b20212029c01501be3b5403a8f6500ee0eb4024805305da0c8a03bc01501be3b54029807700a229ea03bc031002a3dac2a280a900063da40b9806f000a3c0403b814b20d101de03b8f0f010201641f88f71047602347af4059802a3dac7b380590bce0d4c089405980063da417586f1210200547b580a9000a3c0419780591cf639c2040c01501be3b5403a8f65009200c47b58545015205cc2898003000a3c0439887a70312062c202813f0282093c04083d11e5e3d7c10d822301824eb447992c509e901de03b8f5f0782020a046c01501be3b5403a8f65009237f41208f5d260248ea041c0051e0202bc03a8f6500a6005406f8ed500623dac2a280a9000605cc20287a70f561ea483c87d50e6648d4074931b0312062c23382811ece04fc1668729265a3d8c1f882db0b0e3dc494a86b50c2101de0028f01015e00c400a8f6b0a8a02a40018f6902e6) (q (ReplayFast.packedGroup 6 0x29042df85ad002e080c01e80f525fe20643d88423102e19ec0408267057e0af458691bd01a503d6646828d191d03962df85c70b5a039418580f5057e005c21b803d020e0c2c0bb89ad19a649cc66d41078cf6073424f904681eb06cc54c86e712f5039600b81b3008a041c36882bf102e3fb44fd817701ca03d20bbc017051a19ba083ccb3196a0a3454a40f59542335454e40e594b652a454a4075825e0e4c6f54037802e16b40da8bed01ea01d4072803706160afc591403788c604ac01b85c7136500de43e8bb5057e2c8c2548d190b8e410c4b58819102e1fa43d887691a2e112c01b86570852109c80e93f7257e064c37040f5886e40e4072801701ea16b42df8c33182630f207ac0f5020e03d400b8c130b5a2fc207ac67700ea005c18585ad0b7e03d4254904310324dc43f487b11a2e09f43378c1315d503d660c8c13183901d607283d5002e10dc0d9817717ce2f6c53380f517aa12a482185f1007a2f6428b80750cd625f20bbc437207204ac072834907aa06cc0e48adf086e0f540e881770b5a32320bbc3d5002e10dc25490431032205c40f87c91fda1f8c0f08b971112222c01e8b9125c6497c70591df15f216cc3078177218507862549043102e3fb421b83d5002e0b3c8ae82bf007a2c320e8ca9314b22a2416784a91052144c28b87511515072600b81b598263782072c017036a1a7c07280171b3207242d685bf185d072600b8d99057e25fa0dac69f002e03942d681f881cb18a460985f1007103665a483a90276036407241b3836a06ca0dfc5c70b8a3d220dac2c5036a133c33741b5836a0824a2981bf05920b1406982090582538423b94f6837f37840df82090b8a556a0dfc01718260b0446f41b5858a1a7c00b85bf19aa48220d9c209042d06c6150800083430b0c41c4195a072061a0c5cd1103962eb20bcd0a9046505b608a839081eb0cec25c80f505f205b407e838c82db10bc07a84b905f21dc40b6849305fe28f20b6c3e107d20fac1c480fd26a5051e2f8857b028d03d681c912501ea10bc46289430be207140d081478402297207ac179062a10bc462958b062a10bc3dc8315040e0c542179039097221e4339845b02da03d493a81470d1e063c0934179a07212e40bc8f83030f4de49d4417f996200920bcc87905b505d6a0881c482db0be418d802482bf35f405c41579b1e1aca0a9c46500862f2a0a8c73d13aa33d20a7c19b18b504f6233894d0a3204f20a6c1b703662a320a0c1b7061609fc3b287670fda128a01dc14100762cc20a0c1b70281052e808872906c9051e00f80190afa4e320a2c23300821caa049c0931449050e59d8c08828306cc553413d8a2a255a099d2ef1cfd04b60e58b9282570afc06941298d6251ca041c13b0105027676d80ab013a3992089c49b0689041e5fa85c31379040e24d8214814f05c405341018a1e0c7207dc2771fe103b6076957e805f0d9c01740f38aee2e1a04fc679013d03c62f6851a81df0d2424540e98cc233ba071c39522ba42549c840df9756344c1678c1881af115c18f40d3932e2d2c06985c316a1015e3d887c900ad034ea2c80d3169a0a3406b867101be561c9af40df95ce243ca2c85f5270a037c8a3804481bf15245878b3d072a51642fa80d3169a539487b849901be110c56587af0f8e44fc8178a3481bf1524a2c85f501a62d345738db91696037c59780d721ee43e424c8045121e4e140718b3d146a2c3ca55902927e9038e312942a81bf131406bc01716a5034e4cb85b11695034699c94c4818b28bc0098cae81831a4482440bf83be000205dc5d70176474405f91d10a5a13fc33283e109e902fe1f38d62817b02649148b9c817702ec05e8627017502f629684ff1ac6199470440bb8a5a02ec9879478817714b427f80bb07ce1b0c1f8855f0a66320408e852e817713fc2968d630cca13d41f4839f07c2464c49f8b0509b204742e88444816f005ca7d40b58c5a31c2058cab50bc902b62fa940c813f19fc3428cf48137097448a408d8ab2153c076408ba66a25540c189dc810b464c2e540839af60af2040c75d0afe112a03bd2e90a9101d62128cba80c3359400b405d85964b0a02cc04f064613444304057884a248a029d57912e1004e0098a2e80a301ec1174045aaba2c7a01ec5050fb500ee4c981b5148900e66b094fa806b25b44b1403183be39ba00ac67903cd0026004858d1591004e30185ff144d001615f899480073c147a581491dc9000600a8f3d00620eb401a8f650002004c1b98f6b00063da41d88ed523020bb402480091ce20d240028f010056029402e86ef0e2204fc9928f2f0162034c221832680630024738801306920014780802b000200d47b283731ed6029402e86f70f5a00c47b68401080615045528f6e806b00c47b680130692001478080091ce200ac00080031ed211245a182f28063004c1a480091ce200040018f6906f20dd47b58f65014a54c41d786f70f5a39d401a4013801239c40098f6506d200e47b7803100263d940048e71000200ec080900d0de654c4179403b80263d9400080031ed200ec1d782f2807700c400280131e023d947b68449001204a407a80031ed200e47b782e91ce200ac00a8f3d061e1df43c2877b0dee0e5c916888109c23cbc9918ed4807300c40048001000a122423e81288063004c7b280091ce2) (ReplayFast.packedGroup 6 0x51206cd3d1167d031e15f8b4081231944044c0890122299404480c7088a0364a9b85f5296d0396ac191b481b3299404480c7088a54dc67f94e516ca16c450a40c7aaa6005c6cc8091a79e2d12044ca6501124f4c048408994ca02249e0409181124e945a3408f82be408a044d53708a62f12043c1ab1b2902060d58d8e80eb0b1c37240739b662682037cd09142e072c5d4406d8d161a4ca3c406ba78242743da87af0f3e1f1c1db913f07ee144c5b793a92a761ffc7df937b186101a618591e12a01016e77d926880af015c40187dd234d003658c891900e6294a005c06d03ae051c005806d00b6003403485b310fa16fc416808910ca35cc974942111b100360358848801701ac424806b00d220b402d806f059e4ef43f8807500d220640368fe70ed602242ea800d0016023c0488615100241e43a081cf228a0a1203ac06d0b5a2142037c06f00d6022466a885480df2114035c06d00d6171c46c806d00b601a403785c7011216ec43e8573105a4ef416085fb233e2192037c08701b22242035c06d0b9a01ac044806d0b7621f46b9884b0cdd01ae044806d0b7636dc43e4069818e03ac03487c90112016c036806b01a6068481c803d10ea01d443b406b93020222034c0f500d203943e4805b00d602040bd808880d701bc03587c9231202244568871058e00f441e40e580b6039402d82c110ba2164037806b0f9246244318089058e33f441b406980d206ca0a3c2c100b50396160885e80d31e7403487c901ca022402d82c10586217c01e883e81eb016c15f887281d70afc02d40c7818e016a072c05b01030afc04040d980da075c03685bb002e203443e406980de01a48ed4089802e01b2040c06b00de0202043c5cd00d90206439918910ed016e450806d00b616fc453405b80da01ac03780891076021c29f850b114221b406c801707aa2254162885b23721cec072805b112e22ac0408c89105651d420e845481cb01b435a808701b2005c044883b0a1631aa06cc1d700d9021e03688a103ae0182036c06d010e20ec044c2c710d9021e03682bf034101b6036888500da0afc454406d810e01b404480c78582213442c408980da2134436406d8fbe031c037806901ca01b41558ede80db031c07280d9011201a4037806d1db2268c159902d0a7a568c935408981ca01bc03480c71dd201b476c81ff0406268c159930f1dc60ad407595910112132407a843b01b6051c0b586b71dd60fc48468ede81eb10e41a093ae81d703940378069018e3ba40368ed913460acc9878ee302aa051c0da8ecc81130364121817701122274167888e81cb0364063800b00d601a41f480f504060fac1f082b129620eaca05802105f6521417a80f901ca3af47628ebb1d8203ac75a40e581b2468407240f581b2031c40281c9039a284c8d083eb0756502c17a80e581ea056c07241cda3420b6a0e4c06900da0aac76b41b580de01a435b8eeb07ce3b9c2a282dd11390366063806b00d201b409d89a713463ae40ff87bf01b60e9401240c781b2031c0e481b50365072603d8539113106d603d81bf00fe19c4035806f00da46847988221228e42b40da41bfa38209ec05a41b580d601bc03691a11e623cac10d8f3305c2225444d889709ca2292063c0d900fe01ac03780c70bea1cec9c28147036a22c44578895115a46bc28b87cd0f9e1fcc41991970fe222cc4458273238106d60d9806b00de01a40da88c3008a462418591e0836b06d444d82bf10ed06d6035806f00d246bc28b87cd0f9e1e7c3f988330776465c185889711721fc48e08273111906ce45082bf10f5031e06c807f036606d4063817780d601bc46a88cb116e05dc8cc90390f364dcc45e40c781b206cc0da807b00fe031c095889c818f02248e085f1040619ac13d80c6811301bc04488ad0c9e22ca0dac06b00de234c45388dd119246bc28b87cd0f9e1fcc41987f1112209cc8e088208367141406c807b03660fac44c41b389f610fc21e817e811301ac0378069232a02243cd8feb118d064e8a6819682b705dc0ad88a7057e220a0bbc06b00de01a446e88cb118246548cd909e828f051c455415b80de01a48ca80890f361f1c4234147857e221a083c07b026e080c6a081470af103d6338806f00da227446888d311aa17743f988312a46223c09d869104e6317a072c06f116a22dc459864f027622b206cc15b01b1021e0438ab081c333cc52b40d9810e4412044c06f00d201b48e691948103226c45580bb113901860df8037806e0204030808901c20f540d98b7b103203640728a67020e29a2072c7c907aa005c21b80e5007a01d45ec40e58f92005c21b8107007a01d45f540d980c2038404083d517b6041c02240618102005c21b81b300c235945374061886e143c0708081002e06cc06c806114da4644303812f207901d68c880751fbd038601b8081002e10dc0d98a6b01c200f45fd40e1806e02041ea8bd709c203840448be9127a4bf45bd40e1806e02040d98a6b00c3018421b4081825610dc00b80811aca039421b8017010203642878673036603848f5817681c3038410288f50636533a070c2bd01ea19b40704177825e4644a8a40f5857a09e447a40e5810200dc0d980e5147610dc287867323d6005a072c4370102143c33980370b7e4bcc19e4081806e0f542e380e50f3227a421b83d50366))))) (q (q (q (ReplayFast.packedGroup 6 0x38746a780270412165c6b881f5285e02f40eb8072820b06e40f681eb1a9503fe32e865b01d20f9c2d040118ce251e4095821503721abc32e865b0ce219cc0828379067e06842d081c301fe04440088e271b5237441f98561039e38a2008c215025604141bc81a10386044407f865d0cb6168419f86af0ce219cc0088d591a7e350c1f985611ab6073e622820b0a8611ac2df8cde802308540958349020a0de40d081c3022203fc32e865b0b42161c05181f512b61bb437a906b0eb207040e78d01014638546fc8da71b9e55640b78011174e0fcc2358e16839f082411a908504aa0b846e641c38cba196c2d08587037234f46cd8d8d1b263624733916d046e1bb4377906b0df642140e78d8b032208e40e184e91b2e45a41648976847306e46c68209043a001c8b483ed1b2d06860dc859b29aa367c0e08d3d1b1a364c11d863704122da2082c10503ae0682114c58f16c9074e2c39478820b197432d90510b4900be01581b9020a0a04149802f1c02074c70f41058ce20ab2017c02b03720a04149802f1c0e074c713402f85260a04082802b038208240dc8449045237446fd802f0dda1bbc83586fb255a3b1c70690a71ad908a6082867305020a4c14881d302e237fc16f8dcc8447013c0dc86730d5a070467b81c5064e0f340bc4215842a35320e9c1e9046e074c6eb42158372386c0fa88450c6e0f9c71c421186ba02da106ce2d079a35ba105c26f1909081e3388673001e0b4467581b704de339a0dcc57504c50686338920d16de0afc1088c28806b19c401a41978ce2331a0c2c1b92a8102ee233865f090e131c05d41478cba19c4a758536825719c429b40e98ce251e205dc0fd0212020202dc05b24bd02de05b81850175015e28b8056816f02dc54d812b1b5a04ac07481710a1e02ee05d9105016d03a60958add16ea2f1c2228bd301d2210c37182690d06051c3b18206828f065c3e587f703422f14212817b2722497c3ae82cb072604bc3f382bb1b22051c0fb8bcd0b0a49a41808aa9177d081e34186e3032e1facab08147088e4f1a0cbc5690ada2f3401e92e9032e2f142fd8393277505ee28b817a825704ac2228c14825704ac7a482bf159a0b3c07480bb016e36c442185c319f243dc9c2890515e6126457d8af701ea0e8a074c0e92b5508163fb81e1884a55820d0c0bb270a02da0bdc42524a903a60748f488177210caad80b70d62564405d8cf881d316c442140b79f7e05ec05b85ed13ad02de7df81d702f6068462b86b51f7e03a405b41bf80f609cc8e084ef026e45320d0c8f11f7d05ee00b8fbe8177170c7a440b790860184523843680db01b405ac0b50d3e00e205ac0171ae651fa058c07b037e04dc05a406d802e014c30f85ed034101ae255817a80a701b40298663040e026a029c68b0d2601ac3198053002e4f2400b85ab16c901ae044865b00d63fd405b406b8d161a5c00b869300d62d9415681e1017d01ae0448697002e1a2c05d869316ca083434a88fb016219d405b82051a6a349c5dd8cf11a0632a45d78269072a563c035880f2286163414442058112080632d93310d16061a05bc68b016d02c6345869301622d9466285b113fd02c64908089002e10dc285865b237253da044c08902e20afc10280890d2e01845904089840a1a4c05886332af2081434b806111b60804102869700c2082c33a86a110321f243d886950112427415f82148113081434b8061058e1a540448cd12326253a044c2050d2e018416380b10cea080435088190416088c3d886330d6a54740448693232619f2111c2bf17b902c61058697040a018410080b10452088c34a8423124d08a659f8ae923264d5a111c201040a1a5c030820b01620afc34b869523a61ec422680cf181a464c49740b1884a005c34a868b0cea1a8440c87b10f92112c46d8215016217b415f920881631a5433182bf0cde2cc430f80b0842b2f745ff85150a623f7a105c697040a005c2f7820b00c2080434a8675042a1a8440c881f0f621f243f193e308960c04111892708121052111c697040a018406c4215840a1a5c03088da840f198c3338206841b15ac2b78d228417198c33283d90d8246ea102c2050d161a4c5b289a10b622d72103c8a30d86467a102c2050d164f22102c20704161a2c4ff8695141609a410082050d161a4c5b2856b0cea261a105c68b0d2616c45b242078d161a4c5b286970b6226da102c9f10d16196c163830311ed080634a86970402018413742018d2a1a2c168869316ca16c464241c3838640ac00341fb844a07440f3c9e71a5904f609e894d1296254a0f0cadb039626820e8cc01057e2cca0e6c2bf02e307345e0817117ea173c4de41cd839a2fdca3d8bee839b13740e690f717e107360e68bee82e32fbc0b88bf1039b16c44de417195c205c45f9828d283505c62ea89bd02e2005c5fb4171ab362f042e48bee814f05c411c80a7012f1ccc04b41c98ade12ea0dac25d0c8906ce31381a1a9c645020bdc4ad0089002e00581fa82ef002c4b7415b8016490204bc00b012d02060408e34828f06dc7a44141861606dc0a086550cae16149da844e828b32b464a8c9123f6326a07ac5df060e2c2a048c6b5012203d43458671254e1dbc87b928d028a536c14794ed08f211040ec40f58d6a03d40444145a54e188c14e40f58b9216bc50840eb843e) (ReplayFast.packedGroup 6 0x19c40eb8109024d00be008800d024200440318049005a19cc03685fb037200a4017805f1c4e377c72c80ab2566011406980cf1082257c0538c4680bf19cc224954b008900be0318673001a196c338865f1b36552c069810924f601d2014c673005e552c022805f0052364a031c1150019017e3398045093e00340dc865b0ce21ab432f83770c96123466e85bf041500be0dc86ad1c4e3964959864b0c76075c0178d0a809300b4339806d00220034357865b0cbe02dc03583e700aa397c72c80492566390c02280d30086271419290b52496008c2468d9b11e6033c09e405582420032024c67300d63964959804506122562016c011001a1abc0908560802300340dc8e1b002200b401a838506fa0a94719863b0372386c006865d0cb619c4a3c88450b4a07c41508de8806b06e470d800d0ce219cc71a803505a2081c0f581b11bd100d600681b90cb619c4356865f08ce02ec040947901fa3164325402d802219c405b800d0d5e19cc35683f11c5e0d641a783551c6a38b4719811709be0474085861902ae119c6e98dab075a083491a9171100d00460068673006a38cc00880b706c20d5471695291c5d00461a481b91c3600d471980ab005a14fc00686710c7601241be83831c5e38b40e3840700021e9c15090811bd2068c2c185870022349a024c0350d5e0fcc2af4035882219c429b802d8ce219cc365841d083602dc18f8e2d01de125c30e8016801b00b400681b90d5a312a016c6cb001900ae35790da8053127c0d5400d805200340dc867101d2161c015802d108a00d46a58e0d1bf655b402f9084806b19c40168845005603a42c38029001a06e435680550382165c0c880352ada0124702955900bf41ac376933f00c5012631d8844806b00b4422800d00e500b6014802d03ea00d2016c1b9005204146fd402b801a06e401581c1033a429c10481c5009e00b47128d4b1ada017c70f402d805a00ac0ce81c5009e070410490a70052003402481e91c0a35a4700805f876a0d8c4084049805a00a401ac1051a8d00b601590a7001a06740e2804f0096009c0e08209005206e4422802d013a01cc35686af07be19cc31d8e051af2390411b85d30692017c05e86f50eb24c4a016c1b91c4a352c6b68e1f1b7e0752015c0e9005200340dc865d0cb619c433986ad006a211402a8e251a96379c6fd802d0b4a00ac10482330a6e051c99f8065067216fc2c18c8b1416387c0248375064e389c1d6849b0ca501560148035108a003402a80738c76355a02ac029006a211400680550c76381202ac0e90ce200a401a884500aa00b42c3956520d61bb499f8dd680ab003431d8df0806b00d402a8d4503d2378a02ac1ef03c500d60dc8d4b1bce07946fd402b8ce200e2014c67128f200340dc86af0d5a00ac7128035033601cc0a781c11c3e0f7c6b680290b2d00d601a81b90056352c6f381f3108900d60dc802b1a960034712836f016e161c31a8e2b0b3638841c5838f006a02940dc80731bce07cc2f086ef0df601546b6802d22f223bc71140558de61ccc0dc8119023e04346c68dd11b52201c0a483fd0c2d00d60dc8e1b0057161c006802b006a18dc31d8e5d0b36392c1ae80b707160154039c04f21c901560fa81b92ada19c43568df1005a45e472988ef1af208cc10989751cd900d601581f5108900be21b841900c100ae0068d570c7606e435786ad108a07c46a2819b21ca053c0e0804f07be34ec2cb8d51005350bc1da81d7032d004632e86730d5a01b40eb80e7002d00360d0800d04b204aa006c1a1001a0f8472a812b034200346ac81b91c4e00446f9802d06e60614726400d82560dcc0dc80a3001a00d40148055014237441f280731c5100a6008802902560dcc0d09547027e00340518349005600b407f81850de61ccc017808707ca393c9aa8dd9031a33aa017c13f02ba37649aa83e51c9d00ae09f8373069237b40c2802b1b0e05746e5895b0de61ccc1f293551be900a601a800d014600440958373005e01540d48ded1ace00a40c241a98d5a06e4119867321d20d24338802d01fe1bbc37d81851aea084c3a2813f24964de447f8d94830b19c40e9879280ab00440dc86711c42379c0f9802d03a645e201ac40b02550036051812b069200440dc800d075a0ef41e68def1c4600d46bb400d814600440958373069206e4339800d11de01247248def1c460c9c01680ff05ca1bb43c3805507ce395a006c67321d2028c008812b069206e433886ad046606a492593790386379c6b68d8d18ca00340c288fe838700449bc86ad037208cc33881c31cda359a0e1c1f526f219c44c241a9805e06e409f83e11bde388c6bb81f122a242843a240a382560dcc05181a18ce214dc1f383790cba196c338859f28f103fe0f792ea8147354c6ac865d0cb6198433886ad0cbe0f841f383e5081635542f28d5b091a0d0c00b8469035102665b08cca80e706e4051802f1c42208c23481ab1b1900d60f7887f222d00be0dc80a3013235b2008c223006a01cc165801102560d2410a865d0cb619c4a3c85a506f20ab433894790b0e196c330867303ae0aa4645802f1aa211246ac4035802204ac10a81b90d5e19c433986ad033643940e0920d0b2e50bc0eb8c8b019e00d4433811f04b101ce00880cd02560d2410a81b90ce219cc35680ff033641c487281c1029e)) (q (ReplayFast.packedGroup 6 0x75600b8d1483a7005c61f41cf802e34e20e3c0171959070e00b8cf48377005c5de41b9802e333a0d8c01716e506b600b89f08357005c50541a9802e294a0d2c0171399068e00b89fe8343005c66641398b5e02da05ac139000901b62188004802f4de400b81a100da143c07480b4834312140eb801704060e9c0cec66b09dd066e0dd80b683330f841f28a96832f13d4002419196ae062615f8c22830b0c1405b417d97762edca688b9a82ef3f2411740999996324404c8cc882e7127405b415da5a20012028c1370406064c1318050816302c416b4157857e04320a7c5c90b5e28b20a4c5b116cd051e7cc8f9309c63cd209ec23f071202da086cae30292300c01b814717fe27f42fa813d17ae0b1c494810d005a1cec0028bfd02e20e5418584e51812145c7d89461093243dc0e84149828e27f42fa813d17ae2b8c1638929021a00b46cc873b000a2ff46048171151e37dc05b414797fe30142e189be827b2b8c16282c714d600ac4944037806e02dc60385c517fd00de6038bff03ae005c2df85ad006e301464f81d0800f001c972413b800e2e7a095c0071729049e0038968821f001c957410d800e4b32082c0070605040e0038bce81ff001c2d340fd800e318a077c007200503a600391ea81cf001c2f540d9800e0692063c007215902f600395868177001c97940ab800e3fda053c0070aad029600390fc8147001c2ad403980720c64a5d914b0bee085a050c0070e4d00e6ab186e9063200e426581fd10de213c12d8a05086a314a01cc039229617dc050803711f902868a585f71cd50276003912a807302743ad80a121f200e2050c75b09e651e204ec4d306320c5c3b88a3d16050246003866904e9021e00386b28103140c0024079a9a60012032c03d0009018e09d80048057001cac6400b800e4cc2002c007005600140058065016e018c1fb819918160ffc60883f92b0e2f62031c005181a01e46088005138200ac0318171205e0202031c0050056135487b80628103001c0028bfb005602445328065016e002c24e8aed179e302a03cc005279901d62e080b680e711c47ce406b8a9602da032c0d9000a00ac26e90f71382018e2d88c0e800b0afc0028b3e80c3040c8da405fa11e47e48da4005800a16c4063802b0d1a4df402ac5c9016d01262da80b6805f06fc16b402b81b2001c9e0802f002e00ac0058e0f00c100d62fa807f0a220f6a015c02b005e036401c8007278217c40058a4700c100be0eb93c0805b001c523402b802e4f02014c3fb016d004618480b6801b001c7fa400b80160b1c9cd400b92562432003c00d0056046c357800b093200a42b3800703721ab432380110cba19c433994792a1e311416885c3041500a60088007001a06e433886ad005100ae0088007001a06e433886ad005600a61bd80288057001c0dc86ad0c8e00b4008800b0932003435786710ce600d471c8e1b1c5a38cc01584190c72043c904815726c211243a9402d8022001c00681b90ce21ab41bb80298c8a00a2005c00d0016042c006800b021238d2005c00b000e511400381b90d5a1914074400b87de001c0dc86ad0c8a002c006867100220dec0144011800e06e435686450255002e0058007001a197432d802d00224c9c01787ef0b4100be00381b90d5a191c3388334805b001c0dc86ad0c8e0034338837d00535114a3c400b8016001c0dc86ad0c8e196c36486af0cba198432f8e611c4e12442af8e5f1cb2393431c824307d20d0a005c00706564c9ca22800b1cc236d472f84710b160742005c32b264e003400883830242001c0dc8e391b5638dc7198e2d1c3608ec0be80ab0015004600686af0ce219cc2b184de800f0034008802d000e197c084865b07e649ec08d81210d5e158415080290cba19c4339802f06f6169402a8b65041616c4168402f801a1ab401681b90542197432d86710c961e3ca3c402d802200340908029002200340dc86710d5a0fc40178e271be601540f88e6d045a357c08d802d139900be1f8802f000e00a4008800d00be0e0408481ab019a06b40248e3f08da36ba02fc02f0356119c1f880cd000e00441c3800d0d5e325c10381090359012633886730892160c662402f8022012401740559c0e197432d86711c9a1694114402f801a048401740498932001c0148011001a06e4357865b0ce2197c08481151b0e36340f88a230b06364c1bb8c970926081a003c00d03721ab40248aa3000d012686e800c800f003410f800d002204540848121009202dc01486af0ce219cc0b58055000e017c6e58d671be605242dc81aa80bf00a43388e6c800f06e46c38d8d0426001a02ac0b7001a196c33886730cbe2afc54f88ff0612366c6c9849d008642d42498aac8093004408d800c80530044006811b005100b60dc8e3d1c4e0b7c6ef402987e60044006802d00520484024800d0cb6197c084811524f636046c28d9d1b3611ac2a195328093003433980b700aa01ac017c1151b3500a6017800d0d5e03340b5821f002200340908349005e1abc0668165027e00b4339806d0bf606e4024802900be389c6ef8e5f1cb202ac0b992b3008a062439687350f5a100418588cd1a1e05dc623404986920334006865b0ce6197c1bd8381091a075c030921504de36d4a7e8ddf1cbe390c2388079246900be0068049005e0e140088063001a) (q (ReplayFast.packedGroup 6 0x3ce27d800481e314ac00240eb887a001206fc43f0009031628280048173140400240a78d022f0a051c2bf0741026e63987de811b161c06240138d6a004a003c227000d00d69059209011a00d202dc3f7072604d201ac18703e600dc0d885f5001e00b406980ff03d6502c6c18005006a0aec15b812f04e629fc0f84035801e502c6c18005006e07cc2fa802d01fe07ac069817d052215b40d881f7006a07c434182cf02f64e7c82e4035801e502c6c18005006e17d401680ff03d6034c0be82910ada06c49618035025e016c106408da41648240078abc811307f40e3851913c2235c13b85fb25d205f2004c3e7001102162de80b68013104c0044053821a283416789ac80132a6c04280530012400408a90270cc6000c10f811b052e085c04d80b880130f8c1c2812100ce32fc0044085a1ee0484946405383f2000e8178ff91536000c1c28121251a0f8c2fa81df21ba087c1198641006e029c02983e10d4a19943758bc9096d014ead18bc9048a02dc7d0834f1f31000e2079001022a3fe4813866508c22a6c2fa90f703be0f8c05d80370236042420980b721ba087c07582d7046219041f0800307ca0b6c0fd8053000a0664044810d03a20b0c0424089816e43dc0ef84b71efa0cb47e2858d1ca1014e05b83f709c20224029808d01be091405184a10ea9014e5c585af01be329c5768c8c800702dc1fb854d28262ac4002805318c20acc0fd808900062e2c2d789d8800702dc04680a3072a000c5b581908147289c02a8d1a811b3bd47be832d072a147c14582831ca102265c781d11dea0e54503805519c5014e05b8053011202140e84089816e022428f814f12c902267be896712c22dac11540858b7a23b2034c387177202da01bc069006e17d43a34083829602da01bc03700d203c45804069810601a42fa8fb907ca0f9c518800f0d9d020e1f08b0680d300dc580405391d217244a0403da54a066a01bc03700a6293201bcc7328ba17d411f402f9e5a550c471400f801e00dc07f400f807a36640c3803d001e00bc16d403d8bea0214007823100e2028c0be8291007a020c0029129025e09ac150839500d1020e0c3940b010500f62fa80370119003e0428037001e00f416c80890a76061c2fa80f31bba03e409581c5055a012c020812281930fe405b403d8146021401b82cb01920a7c7698285052215ac0d7867f01ee0afc1038171061616140c387e7007a3fb412186bc81ef15ac12d80d30b0a061c3f3803d1fda2be400240c9830e02142fa8ddd014606bc0be8291000a0324097826b0542109436240c9830e021400782bd019201ec22840f384f63572064c2790389028e0158186810b04dc0c3800f010a086c15981670a1e080c148817d03ee00dc16585f5011a032414282750cfe028a064c00f010a086c159818702c6080c0b3850f055e0b2c01b81f702fa0a44282940b0bea02340648127000a189432183e508260f8c12885a31abe051a064c005019a19d4051869b0d320ab4064824f1f4e0512051c2851a6e09d2046c089036502160c38085000a04dc04682b3001e141407e8166810b080c09b80370146023405b81ff001e17d42708187120a0904148817d03ee0214119807101e603da09bc2b3001e04da051c00f0566028c09bcbd1030d028e04680a30566003c09b818701fb0abc0ff82b3006e29f428287bf00f6241431f817f01fa0c7c1f583ef05fd04de94781868147028c0c340f38ada0e5493483070651028e101808d006e0a64482824a811b061c101817d052207fc15981f7006e003c16585f5010a08cc03d8299082619242fd83f30c4a540c62782850fe6097c002883115f209d2042c21d038a012c0bb40378bea03ca007c2cb0bea0a5401b82db0176003c04280a30cb202342a780530d9102160c789051b3202f4148817d0a760afc11181a502e2081c08681b701c9003e124818103e60b8c29d877704521f8c09b818f01a62414007808527d6001209bc201149900de2fa803701e700b40c34037806e0a5413982d904920604165818f026e0a440d881f301a605f448282e3281607ac3ba803523fe1f243fa820d04523304a828004806f0b64165823b031e0a44482940b006a0afc0e98223034a05c4103805f0b9216c401b80b7050a104c079413784e617d410186211da6310c8e084ef005e17a40ed81370cc6453402083e126de0fa4153813c847717d4016823a854303dc103429f83620a7615f81d2853317d439d80890a410a562fa8fb883d310bc25e93b681ff24140c340f7857e0832079c4c701ee0cfc9f480f301fd05f650c81e8802f005c0be4099802e0262149c01719250a4600b950c851f005c5724289802e2c6a0a2c0170289054600b8150850b005c5b24277802e329213ac0171a6509be00b8c5084db005c4b6426b802e30ea12fc0171861096e00b957484b3005c63b4255802e2eba128c01714a9093e00b847a849b005c381424b802e321a123c0170db9090e00b8ab88483005c548423f802e53ea11dc017126d08e600b8cb6846b005c678422f802e2e92116c01719bd08a600b8b388447005c60f4215802e3242109c0171735083600b8b188417005c64a4207802e2f920fec017195107d600b8c9a83e7005c57841f1802e2b6a0f5c017165107a600b8c3683cb005c5c241e3802e2e820ebc0171435) (ReplayFast.packedGroup 6 0x14621281a10b86068a00ac00500c607640078035000a0ad41398063025e002c00a87cb105e016c0be85f100a249e41c985fb231206e40b893bd03c5016e41788090f963fcc02e92990492233c0f484eb00b618f202ec1c7034a081c9de8212802b00d4139829100ba05f42b682bf00290176007800b1985005e2f8810705ad00560e9956103c90016007850b00160a44002801505764b0c15c81f7040600d4133817d0ada01c403287f70fe61ecc418805d032a063400b816480bb05443fc842b038608d40869523045d005e066826b057e10942278206802b003c006800f002a01ec148850b165a05f42b6800b07e6144c165800500ba108433286690cda0af49d381f703fe02440328fe3002e1fec04c87090f9e238c6af81a504c606b47c4405d801e005403d805d004203ec5ac407b8a1613b45608b550aa615541f7813c80bb003c005850b002a2cb428982cb05220b6c0be827302760af4142824d03ee1f842d581ce802b003c00a874f001e0174038c18d17a10176007818d001e142c0b38165019a017416d8071001e0014005829104e606fc15e817d03ee15b403287f70ff61ecc3d08cfb14520852032c5db24d2069202ec00f0a160594066816705960014005829104de094412a806504e606fc15e817d082207dc11e856500ba1fdc24c84bf0d021ecc818823880cb003c2858165019a13b400a82cb274e2d64333827b066e05440028291048e01948e08c7104ce00d42fd829d0d7620b43b087b1101e09fc2c08cfb04d50196002824702a2003c005829102fa15b40328267101e00d441688cf057e47bc0e94065852205f42b68005048e0544007800b057a07dc01a80650bb64d943fb81c325aa06ea032c1e902f90176137953904a9005e0be8291050a093404f936510a50056336800f057a142c92d8221010d0016007850b24b2003c285807b01e202d400280eb02fd003e00780c500c6021c00a82b90cda080200ac015001e031403181fb0596005c0ff8221055e05a49d3806501e603ac06f805c80cb05f41c99239050a1a6c08783eb016a017606d8024802f018c0f3401580ca003e00a80a7014200540fd829102fa005c00780350e7601741ca81a880bb00d415d81f7258615b40f5918b03ca08140b84017919e02840fd8015052206740be85ff002e07d41ca864d0e2a08b43fb90390fd61ecc12c80451e5a33ec13e8034802f05f42ff82910ada145ca688089041640e410a8425002e07dc81b87e100ba084a00bc5170c660aec15e82cb04ce09cc92a8683002d0226a68863308561a04044882d0fea203c9f294a4833b0054053c19d2381005605381d7002a029c0ea85c30521029e00a812f03f60a440d5803503c205f42b680a102fa145c00b868304d2029ca6885ff2a3e09c4416820b0f9240e491b8214814f07f41ca9143014e109411a90390341078600a8cc2835706ac0f081fb002a1f3c4198517119e53449ce817d1a820a120f0c1ab002a04bc0fd91af041a0e4c0be85f100a106ae0fd8517002a04bc0d590390142082c0449095207506ae00a812f03f60a4405082730a2e085491b87cd0f9e1fcc4198277035635040be41ab83fa069411e92130d7d0056097802b0356003c0fd829103d6088c00a817d0ada08343e587cd0fe649a40fb82b7006a1cec139826b03c2079200ac517001e0a346c89279250a0a141c985fb002a4ee48d7420d872a46bc9ed9501045a40e4022420181e60fac0024199838e06e4137819883f7074c0f5c2bf006907a646782bf0bfe074a0f3c2bd24220aea0d6c1fd040e094c0d64125824a3e920ecc42504d506ae01a81a9857e081a060c0c1119d06960fe85ff038d04967d584e31e7100e601c8aff009103062e1828e807300e414880c1082201d2060c0c1119d00e6060829100920fdc18083e107ca0f8c1f381250d36167c95b85370cd205f401c8743032e0a4ca8d83950f361f1c0d285c303ae3f7c0d541a583aa3f7c11a41258182069409283810a6d0696060829101ba4834163826c824b01241f183e503d20f9c2d181250b2a03e2092c04907c60f9c2d180c1034a049429b81d90aee167c332929d031d0696060837f0a6d065e05c819683131e7ca8d40c1830e0fd41488055051101260608049050a0a442d881a48183012415f8035058206a2024c189009203040f382c30e7e27d42d889e283cf079c57584b70e7652520f3c5b1120a12944c540c18e7e1052024c1b10182012442280551a390306060828103620f8c1c0837f1f060f9c16d81eb1a3a309c69482cf03be079a0f5cf8305020b6c140884504c6077c2d88e451a620b3c61740c183d607ec0608139010a35fa0fdc1eb0e7e24044d285b116f907ae39f84b6836306c42e185ab0db506c60c885b71afd06260d8818903d607c60f881f396ae16dc4cc41f18b8616ac4cd41eb883a2d6c42285b116c5062620e81eb2ade06242db8dc283d707ac15f85ab0b86271a0f5c2bf185e16c442241b185a61cfc0d841b3836604e404289b0836726cc02a8bb0809301240428844836306c409c84148363064402a86da833310946f240b7869602da0bdc355016d05de1a980b6829f0d4405b414b86ae02da0a2c35b016d04de1b380b682570d6405b412787fe02da090c36d016d03fe25080b681fb129c05b40f78b9e02da002c4f70009)))) (q (q (ReplayFast.packedGroup 6 0x45c08e8175043e4ca418f8005008a04fc86e80670036009c0ee800100de56047898f411dba3d4c0b7948922b1001600280070192019c00e8347000a001c01b815d1ce60b6c0af8b8f02a23e8405b8f9880a705dc0bc8053024e04b464c4179908a328c0e58b9882ef0324014818b108905d6033801b03ba437413180a11df2014c422416d804a05a605784b70b6210520b3c2c7057e24720b2d28116f9057e7c580b71f19056e001845e8297152415f8c2c8243034c045c2bf1839014e029841f000d008e011801b0115043e22f810f08c9022604481211d1a05dc74941218242052c7e941518a2a147c5fc40af815e277c4c5414f806e0a8a0a6c17100f700440c28bdc8013023c03d4005801200120a3cc73000905165308004828739a4002413da406001209dd4ed0009016602c80048137026c0024137a3e2001209aca5f000904ce26080048257509c0024129861a0012092d37d0009043ea64800482173e0c0024109a1ee0012083c4d7000903fe26d800481f7409c00240f58d220012079c68f000903c6346800481d7134400240e7899a0012070d59b0009037e6708ad281b7137400240d785560012059d537000902be15f84a4813f1354002408fa05e0012045c98302bd021e00284c512150206262800480e7130c4c5404d9306023a01dd05d00c500ce0b882cf159d008628a903e803f30ac8228c16800f00149498005153600140108001000e437473f801f1f3a0fbc1f8942905b62de40f682a2803f001c86e801e8043001c828801795360012003c00712763d5c00380171cfe07bc12e8f86802f001406d84db099213540858117043e047478b8f031e8602bc04593290c32027c01d801707d60fa40398faa802f3e547708fa5147e02cc0a69556800f3d5c06d8209000e3e1c00b8ee1004239fc0858117023a3c5c7818f4302de0b8488d402183de037a00bc209043e39fc0f78021108a001406d84db09924b6c00b4021800a39fc6de86f50eb207bc6828633251a06f412b8f85046e493c0004007800a036c26480331dc2087c1138021026600040438263251a001c0ed80d700460132010c005043e036c26a809f04c6001e002807f01b6136c2648037251a52b40038081078a01ac7398347024a0084a2b4033800a08247ab80db099200cc94680e10216045c08e95a700ce3c5c7818f431f2a006c00e80af1d8e076c1a386f900023e74173815a81c3001406d84c909aa39fc06f81330002076c011959f0099037e00280db09aa027c1d683b881b7001435480051f52036c06f8e7f026e3e54928872881bf001406d8067003a49441a340db9f3a04ac7d440cb854603dc53940c18992001203cc0cb17f2107c00a80c11ce601e2065cbf9002a03fc0a140c1818200547ed80790a2a050a060c127156501e603c891a811b0f9404640b98006005439482f680e301c413040b595fe0012058c5b115d5029e96d8004813f0c7c2e98f94813b03d42f1409981020272049c8e100aa2442048c07501ee2662046c3e100c9003e007814680a7049c01489ea809b0d1c03540358be202c410182d724f244ec15d812901ce041a012d28d0009006624d81d08027004c0468a2c801f380c0a78034800700147c190270d22199c33290010a1e1ac4007804d0006002408d864b004a08641d340038006003c2098052800700148138665009a006400190010a1e141c2869107038a063c01240538d622822007c005204e1994287800f042d01362878216804b0014279800308b6143400a8025286e569c4ae4025800a1ac427980190006003c2868fd50172141c01b845b062a104c6fb82db0c860fc402681ff00490136002838f021217ec8138667019604bc00284f3002a00dc739804d044a247ca99404d800a43dc01b8015012200fc0028015006e43dc36d8053009a10ac4f981c9146502465c580910126043467482cf1745024e215827103923492048c1d104e2348201fc5b1096d003e00c80b9007e003c0e2403f80060f443588e108007117435886df08c24aec01f91b10006098c0bc917f0465000e0028003007901363b98ab729964b7a021d001000900fe0028461002a4004813868d02da045404140198eae0064230803f009900660028e310a1e141c00c801508b6010c0c790270d222572044cfd11fb60514748407b800a409c3468082809b01340cd407189a610cc7f189e519d901960368196800b00140c3405d81fa0e8a02dc1890f6901460c280fd213900d67d08f3709c63e6a00fc21102f639fa00bc0f700ea024a00ad26d0329003e00f9457033d001611f8291000a00d401b80c0800b003c00280e102f900160028015001e0acc031800b002e065402e80510342109402d405d8016098c94c4051802e0654148856d000a018c09781990bfe0a841ca955f04d5005e01a8157002a0b2c0028063025e0afca8581d2802b00540ca800500c6005c21581eb0219005e0078015032a0014031812f0a16002c1488051056e53d4336826704e60544006805d02fa05d400b405d8ada1fe43e5882f1fe60172028c00f032a0014031812f00160a440fb820302fa15b400680650ff61fcc3e788311fe6082c0e384e703f900560028063001e002c1488015114605f4028805b852215b40028063025e003c005803504d60afc0f484bb2abe081c1c9840d0269) (ReplayFast.packedGroup 6 0x218402c8022805303fc01a82168037006c069814301e207c400f401b803e006c05780218b86105200dc0330382007400f8017001200a4039801b007604bc031925f0a2e1f3c419939d004200b435c86830b862b4a01dc009007600ca014c0030012007400f8033002e00a44c48acf0b6e2b540168039007733dc0134039825e018c92f85170f9e20cc35f40298006002400f8033003a00a4013803b1242170c4c84027833e009a014ccf70065009e013804b008e01040278163008a00f2013c01705b6408a00fc017004e00e40698029003d00ee097803a807324d407f80358a1606348f340298006005c0138ad9003a2bbc1678b27150a2aac1618d2b00be47ec48b8181277e2c5a013c0031892009c5558845057e30740a180f10b6230ba013c08f003a14fc0198a851556082442281af057e043449a85b1185e009c0148be30616017c07281130bf601c2019c033005e2d6c019802f2add00ce001802f126a2a1401a88451892007400b8033036e0afc5c18c350d0609a42b6826517c616c40a08f2d185e03343f38027150e0572019c02f126a2a1442280170b622d8c0788027006614442fb807f00fa035404a80d08067000c017801d15de211400b8ad90b622d8c078814302420b3c6248b1700be007a017c02f0b8600cc15f802f03e6038407b4033805e170c0194035802e002416d8034806700bc07b85b701b604246114031800a023c086402f9afe00bc01885ab138d00c60708074805f0afc03a85ab01b604244cd402d8bf617fc03b402195aa0b3c575401d804200241518b710b6e00745b3402999ee005c004807d05b60132010c0090546007415f8c3d0b6e30ca00ec1090012036c065401b800600cc595401580060272004c0b3002a03dc001810b011e002400a80910932051c3b982bf024e04340b889b900410056422801500aa2d6a00ac00318920054004810b0932051c0458515003a24d415f903f0136006a00ec0112add0056047859c8013042c022804302ba02bc07b8934800702d4001802d1472039c017803923e5000e0178003013e01640ad4003802a00a404f801d0012000c077841e80532414014809f0005005600a802f01d6000c07d810b08ba38c422f80f50cce0c5416d804d02624e9a00ac03100ca0fa400a80eb07c20e3a00ac03100ca0f8400a805c80630054046803100bb027c041403181d622ea017c665013e03ea014c0bb042d006e00d8bdb00523072016c09f0061007e0358b36801f01742fd802d01e204240a2880d024a01ac24c809f003e00bc16782bf01a601e458e80110746003a03cc74d07ee36ec321402f821a05c4008842320321edc3d8802f00aa262a017d585058a15b453a80ad1835007e01681450212027c24c806b0d6a03c4092880d00ba17ec0178c1715d2227c612810d02e2183400f8079000a01ec2f980ab082901e61fb80c90c8617cc5c5401f982e1ad48fe801f0e9a4d140b780a9012e416a017c10909320b3c15f80d316621d3416083f728e2292a016c0490322012436d808900ba01242fd80790d6a12dc05e80bb00da00b48a380c5005e0b3c15f85491626034c0718b22805f2bac6168bdf183205c40db8517005d022602481f880f317d40fc405d82ca012402e80f1024a01e402a89a480f301544fb405381b61074076940f1c26014c45d405d96fe0afc56a4049802e017402486090b0e06cc03c85b11bee2eca03cc1b31bee26d202ec0170092180c95480170092180c2c386b50bf62e045c185ed00f1012602e804915d216c44c5407980da06d202ec2c10092182430185fb059e0a0435a8549014601b454285ed017a03a40169147206a50fc06280d314860c2c02f805d01022912024c58d057e0122037c0110ad605cc6d1404980de04e4162806f0ad609a4304867f0bf601e4143876b034e203c41a8421009205c4211808781020432024c2810b0e1ad400a80eb0006043422e908f009200c42b38a6f00da306a03cc58b00de16c4162856b04d21824301867f0bf61adc038807902e203ac00180bb01d229d203cc081021a108c40787bb08ea126c4b985f5281e270a038c2cb186a49e453b406f858a18242fd82bf05021ad46128a7100db0b6c93c4031800600c408740019a5e0002035c62f0001019e06c800080b30454000405382360002022c11f0001010e08c80008063044400040278002047c084400589360012012c02502e2249449788e50b62009c49881451259009e49788e5096e009c49980e5021a030408440278536170c49a4025857e240c48488e1120e24441678093004a034c09485b11225009602f8086804703fc01e401d950a00740a180f103610076a2c82170002005429f809f234601b409d8e7301ba000c06b82db0046054c080807100f2107c05a851701720222000c1370086030400080f90186029c90a93a68037049c0648be2801f538416180bb018a242a003c0c5017500168db90188003009402180db000205b409e8005000e003c49d813f041217d439d80bb063e174c73c801b02c2209c76e401b9cf204fc4138123018e3b72007c13d02da00040028007003a070467b80bb018a010c02c801b07c60f841f2800f02aa0564091401b8086006c035401d800200c200dc0c1068d001e20f800700a602fa002c16d027a0282000c043013e04f40b680db0182)) (q (ReplayFast.packedGroup 5 0xc0b8800d006e001c615800b0056305c5ee814d01fa032400d402580261052010c2bf0001007e0098d7e803340d4009c003000207342d88001004a00642d88012803316c400f856b0002003404080190846055a00cc08100921a1c13482c7101e0064472882d021a56744f089c2803f000400f808f02ad007e000826900dd0066024956114a10056000919d00561052009c14f001900060068001002a04cc4c980af000600044c88013133205cc0814015800224ec000800d015e000c00089910026034c07e803705462664008800700ae145c81f80c9131d004e0008013001a00dc15180e11336012400a82c32b3a238200ac0030002003401b82a30102264c340899101a6126c01040018032005400080e116ad0006006801500322d5c08480f1006e2d7c00b8143001e00040694015802a034c07f802f002a034c0a38587003e0064009808516be2d6c09a812b083a2b4c06f866501da014c16780670d8e3dd200ac027010900060018019001a00dc5af8b21002601ac59882c126b2044c52580010029009e0018587003e0064590800d006e02045af8b3118de0124010c8250a32278408983f7105e0c043de80db25160cac034401f803e000c24c8019001a03ec0798b211662126c069800b0829007ea008019801a015400f8019002616c4a3540198bea0064083841d281e0fcc0764019803e00dc0a481250cea199c00b803701a6020400c8cef0a910066001800f003e004c00c80210306009c16785b126ca2c8c48981f700720af2013c01f0b622b5200cc5b1000600645914021801e007c2408007007d007e078812500a9007614d8b008037145c81f4009806e0022009cae913160154574898b01b60424058400d804202bc0098021001a006c00e801f0066002401382bf127633dc01485fb0bfe4ba44e4402780360084012c017057e2692009c0030042003400d801d0066005c0048025002602bc67b8029135e26cc4d5867f004d00a60018683057e05c401389c2804b00cc00b800903824d440368263171a011c1f681928043000c01280170066008467b800d0036007400f80090b6e0afc25b817116fe30643418026804b008401981c1003e007400b80090bf601242ff806d0295008601981c10036007c00e82bf004217ec2ff92e90b863092010c00d0036007c15f80210b86305a010c003003600cc00e801f004a0afc0b8868319ee00240108027804e018c09785172772497a012c01b057e005c00f85c316f9008e089810c801b0034285814301e2007c25b85b7015d003600180290036007401981af002e008c00682c7004a059a011c003014a06340158cf702d6) (q (ReplayFast.packedGroup 4 0x1c25b4009815e001e0028105001d0016017800d000e00140708168800f000c0028081021a003c005800902e2004c00a85f5000e005c00c8bdf18320184619401980060204086817102120a6c24c90190f5e1ec43e3801917b63084a5f8c1a803350347ef8be7072a30e200bc003000a003c0b88013061603845ef4015800a002c00e801303f1002e00980010252002c6174005800a003400b800f0206004c00084990212002e00a800b2929005e0a28015802600041638930800b000c00781710022004c000800d000a005407e80c917be0a6c5f082c7124a2c040018171000e26ec0db820e802b01544e140058006003c0b88011002600040028c1917b6042414d849918362c0400a892d000e016c84e4015800605c4067814113850016001800f02e20044004800505360054001817100622f9a00acb0100020b1c00181710022001414d8015000e00c449c4015800605c407e80510f6a1e7ca8d801b187100160018171002630cc002808f03a1003e00780091855003e0098c23002a000c00b80f102e20034092800f028a023c0a68023182d004e00b8021003e004c00c80250052000c60b802702e2126c04340298016003200fc019004a007c010801316fa072c2c3800d004e036c01b80072b3a020461581df182e39cc28b8f80804f) (ReplayFast.packedGroup 1 0x415f8003000205c40078005001206dc00580f1001a03ec14d8499000e038400882c71266083c04c400b8026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33622 : (runProg 6 (evenMask 217) (s33622,get4 s33622 0) p33622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h96 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1056,(R Z5158 u84 84),Z1056,Z1056⟩,⟨(R Z2052 u39 39),(R Z5620 u96 96),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2829,Z6418,Z2829,Z2829⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4299 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1341,Z5249,Z1341,Z1341⟩,⟨Z2223,Z5704,Z2223,Z2223⟩,⟨(R u57 Z3030 57),(R Z6845 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4937 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1712,(R Z5358 u90 90),Z1712,Z1712⟩,⟨(R u126 Z2380 126),Z5831,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z5067 u84 84) u114 114),Z758,Z758⟩,⟨Z1857,(R Z5439 u96 96),Z1857,Z1857⟩,⟨Z2570,Z6102,Z2570,Z2570⟩,⟨Z3635,Z7627,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R (R Z5180 u84 84) u114 114),Z1112,Z1112⟩,⟨Z2083,(R Z5637 u96 96),Z2083,Z2083⟩,⟨(R u103 Z2854 103),Z6506,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4447 u96 96) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1387,Z5276,Z1387,Z1387⟩,⟨Z2247,(R Z5742 u114 114),Z2247,Z2247⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4960 u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1760,(R (R Z5376 u90 90) u114 114),Z1760,Z1760⟩,⟨Z2417,(R Z5856 u114 114),Z2417,Z2417⟩,⟨Z3441,Z7262,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5086 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 Z1900 103),Z5471,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R Z2661 u116 116),Z6174,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3677,(R Z7751 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4093,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5197 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5656,Z2131,Z2131⟩,⟨Z2914,Z6610,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),Z4619,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5304,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2274,(R Z5774 u114 114),Z2274,Z2274⟩,⟨Z3254,Z6927,Z3254,Z3254⟩⟩,⟨⟨Z653,(R Z5006 u114 114),Z653,Z653⟩,⟨(R u103 Z1802 103),(R Z5392 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2459,Z5966,Z2459,Z2459⟩,⟨Z3501,(R Z7445 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5119 u84 84) u96 96),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1955,(R Z5588 u96 96),Z1955,Z1955⟩,⟨(R u52 Z2678 52),(R Z6254 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3725,Z7798,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4221,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5219,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2186,(R Z5681 u114 114),Z2186,Z2186⟩,⟨(R u121 Z2953 121),Z6698,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R (R Z4905 u84 84) u90 90),Z484,Z484⟩,⟨(R u30 Z1620 30),(R (R Z5342 u90 90) u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2295,(R Z5802 u114 114),Z2295,Z2295⟩,⟨Z3325,(R Z6996 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z696,(R Z5042 u114 114),Z696,Z696⟩,⟨(R u52 Z1830 52),(R Z5408 u90 90),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2503 u128 128),Z6034,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3564,Z7579,Z3564,Z3564⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5135 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5604 u96 96),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z2761,Z6338,Z2761,Z2761⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5162 u84 84),Z1076,Z1076⟩,⟨Z2056,(R Z5624 u96 96),Z2056,Z2056⟩,⟨Z2836,Z6438,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),Z4325,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1365 u28 28),Z5258,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,Z5708,Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z6864,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4942 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1726,(R Z5362 u90 90),Z1726,Z1726⟩,⟨(R u126 Z2388 126),(R Z5838 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5073 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1866,Z5447,Z1866,Z1866⟩,⟨(R u52 Z2616 52),Z6118,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3644,(R Z7696 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R Z5184 u84 84),Z1121,Z1121⟩,⟨(R u57 Z2093 57),(R (R Z5641 u96 96) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2862,Z6522,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z343 7),(R Z4463 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,Z5281,Z1393,Z1393⟩,⟨Z2254,Z5750,Z2254,Z2254⟩,⟨(R Z3121 u116 116),Z6894,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4982 u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1764 u114 114),(R Z5380 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2428,(R Z5861 u114 114),Z2428,Z2428⟩,⟨Z3447,Z7300,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z854 65),(R Z5091 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,(R Z5488 u114 114),Z1914,Z1914⟩,⟨Z2665,Z6190,Z2665,Z2665⟩,⟨Z3692,(R Z7759 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5201 u90 90),Z1182,Z1182⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨(R (R Z2929 u116 116) u128 128),Z6630,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4639,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5311,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u76 Z2278 76),Z5782,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6938,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z5019,Z663,Z663⟩,⟨Z1818,(R Z5396 u90 90),Z1818,Z1818⟩,⟨(R (R Z2475 u46 46) u64 64),Z5982,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3517,Z7458,Z3517,Z3517⟩⟩,⟨⟨Z919,(R (R Z5123 u84 84) u96 96),Z919,Z919⟩,⟨Z1961,(R (R Z5592 u96 96) u114 114),Z1961,Z1961⟩,⟨(R u52 Z2682 52),Z6278,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5237 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z5689,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6737,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4910 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1666 1),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5806 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,Z7024,Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),Z5048,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u52 Z1834 52),(R Z5412 u90 90),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2507,Z6050,Z2507,Z2507⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z976,(R Z5139 u84 84),Z976,Z976⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5608 u96 96),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R Z2769 u125 125),(R Z6362 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1084 30),(R Z5167 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u103 Z2061 103),(R Z5629 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2846 u39 39),Z6462,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨(R u7 Z309 7),Z4359,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨Z2238,Z5715,Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z6875,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4946 u90 90) u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1735,(R (R Z5367 u90 90) u114 114),Z1735,Z1735⟩,⟨(R u126 Z2394 126),Z5844,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨Z811,(R (R Z5078 u84 84) u90 90),Z811,Z811⟩,⟨(R Z1870 u116 116),Z5456,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2625,Z6134,Z2625,Z2625⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u94 94),(R Z5188 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5645 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2873 u87 87),(R Z6546 u28 28),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4531 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1485 93),Z5289,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2266 u12 12),(R Z5755 u114 114),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4986 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1788 u39 39),(R (R Z5384 u90 90) u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2433,Z5867,Z2433,Z2433⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩,⟨⟨Z866,(R (R Z5096 u84 84) u114 114),Z866,Z866⟩,⟨Z1928,(R Z5494 u114 114),Z1928,Z1928⟩,⟨(R u52 Z2670 52),Z6206,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3708,Z7772,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4167 u84 84) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1195,(R Z5205 u90 90),Z1195,Z1195⟩,⟨(R (R Z2162 u46 46) u58 58),Z5667,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z6650,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4659,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1562,(R Z5318 u90 90),Z1562,Z1562⟩,⟨Z2282,(R Z5790 u114 114),Z2282,Z2282⟩,⟨(R Z3263 u125 125),Z6947,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z679,Z5027,Z679,Z679⟩,⟨Z1822,(R Z5400 u90 90),Z1822,Z1822⟩,⟨Z2485,Z5998,Z2485,Z2485⟩,⟨Z3534,(R Z7512 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z941,(R Z5127 u84 84),Z941,Z941⟩,⟨Z1968,(R Z5596 u96 96),Z1968,Z1968⟩,⟨(R u52 Z2686 52),Z6306,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3750,Z7824,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z247,(R Z4271 u90 90),Z247,Z247⟩,⟨(R Z1256 u29 29),(R (R Z5241 u96 96) u114 114),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2207,(R Z5695 u114 114),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4915 u84 84) u114 114),Z519,Z519⟩,⟨(R u65 Z1694 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,Z5814,Z2336,Z2336⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z5058 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1838 52),(R Z5416 u90 90),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2525 57),Z6066,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3609,(R Z7596 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u52 Z983 52),(R Z5146 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5612 u96 96),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u126 Z2807 126),Z6382,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5173 u84 84),Z1103,Z1103⟩,⟨Z2068,(R Z5633 u96 96),Z2068,Z2068⟩,⟨(R Z2850 u39 39),Z6490,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4435 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6886,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4950 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1749,(R Z5371 u90 90),Z1749,Z1749⟩,⟨Z2407,Z5852,Z2407,Z2407⟩,⟨Z3424,(R Z7253 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1894 u39 39),Z5461,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2657,Z6150,Z2657,Z2657⟩,⟨Z3670,(R Z7745 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4059 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5192 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R Z5649 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2888,(R Z6566 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z404 1),Z4575,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5296,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2270,Z5766,Z2270,Z2270⟩,⟨(R (R Z3232 u61 61) u64 64),Z6920,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4990 u96 96),Z632,Z632⟩,⟨Z1794,(R Z5388 u90 90),Z1794,Z1794⟩,⟨(R u103 Z2441 103),Z5872,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3491,(R Z7357 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z882,(R (R Z5115 u84 84) u96 96),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z5505,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 Z2674 52),Z6234,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3716,Z7787,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4191 u90 90),Z141,Z141⟩,⟨Z1206,Z5211,Z1206,Z1206⟩,⟨Z2177,(R Z5674 u114 114),Z2177,Z2177⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6674,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z473,(R Z4691 u114 114),Z473,Z473⟩,⟨(R u93 Z1592 93),(R Z5324 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u76 Z2286 76),(R Z5796 u114 114),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨Z685,(R Z5036 u114 114),Z685,Z685⟩,⟨(R u52 Z1826 52),(R (R Z5404 u90 90) u114 114),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2493,Z6014,Z2493,Z2493⟩,⟨Z3550,(R Z7527 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5131 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1973,(R Z5600 u96 96),Z1973,Z1973⟩,⟨(R (R Z2740 u54 54) u61 61),Z6322,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3757,Z7837,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z270,(R Z4287 u90 90),Z270,Z270⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5245 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2216,Z5699,Z2216,Z2216⟩,⟨(R u57 Z3020 57),(R Z6840 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4921 u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u65 Z1701 65),(R Z5354 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2345 u125 125),Z5820,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7078,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z5063 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1849,(R Z5433 u96 96),Z1849,Z1849⟩,⟨(R u121 Z2550 121),Z6082,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,Z7612,Z3619,Z3619⟩⟩,⟨⟨(R Z1044 u29 29),(R (R Z5151 u84 84) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2041,(R Z5616 u96 96),Z2041,Z2041⟩,⟨(R Z2821 u114 114),Z6402,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1058 93),(R (R Z5159 u84 84) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2053 u39 39),(R Z5621 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2830,Z6422,Z2830,Z2830⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4303 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1358,(R Z5252 u114 114),Z1358,Z1358⟩,⟨Z2224,Z5705,Z2224,Z2224⟩,⟨(R u57 Z3031 57),Z6856,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4939 u90 90) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1720,(R Z5359 u90 90),Z1720,Z1720⟩,⟨(R u126 Z2382 126),Z5835,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7132 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z774,(R Z5068 u84 84),Z774,Z774⟩,⟨Z1859,(R Z5440 u96 96),Z1859,Z1859⟩,⟨(R u52 Z2576 52),Z6106,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3637,Z7631,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5181 u84 84) u114 114),Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R Z5638 u96 96) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2856,Z6510,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),(R Z4451 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5277,Z1389,Z1389⟩,⟨Z2248,Z5744,Z2248,Z2248⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6891 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4979 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1761 u114 114),(R Z5377 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2423 u39 39),(R Z5858 u114 114),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3443,Z7277,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5087 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,(R Z5475 u114 114),Z1905,Z1905⟩,⟨(R Z2662 u116 116),Z6178,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3689,(R Z7753 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4111,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z5198 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5657 u114 114),Z2136,Z2136⟩,⟨(R (R Z2925 u116 116) u128 128),Z6614,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4623,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5307,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2275 76),(R Z5776 u114 114),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3255,Z6928,Z3255,Z3255⟩⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨(R u103 Z1803 103),(R Z5393 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2461,Z5970,Z2461,Z2461⟩,⟨Z3503,(R Z7448 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5120 u84 84) u96 96),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1957,(R Z5589 u96 96),Z1957,Z1957⟩,⟨(R u52 Z2679 52),Z6258,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3727,Z7799,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4223,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z5221,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2187,Z5686,Z2187,Z2187⟩,⟨(R u121 Z2955 121),Z6713,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4906 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5343 u90 90) u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2310,(R Z5803 u114 114),Z2310,Z2310⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),(R Z5045 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1831,(R Z5409 u90 90),Z1831,Z1831⟩,⟨(R Z2504 u128 128),Z6038,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3566,(R Z7588 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z971,(R Z5136 u84 84),Z971,Z971⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5605 u96 96),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2764,Z6350,Z2764,Z2764⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R Z5163 u84 84),Z1077,Z1077⟩,⟨(R u103 Z2057 103),(R Z5625 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2838,Z6446,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),Z4327,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1366 u28 28),Z5260,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2234,Z5710,Z2234,Z2234⟩,⟨(R u121 Z3045 121),Z6865,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4943 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1729,(R Z5363 u90 90),Z1729,Z1729⟩,⟨(R u126 Z2390 126),(R Z5840 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7167,Z3388,Z3388⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1867 u116 116),(R Z5448 u114 114),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2619 52),Z6122,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3645,(R Z7733 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1123 u94 94),(R Z5185 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5642 u96 96) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u103 Z2863 103),Z6530,(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4467 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1430 76),Z5282,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2256,Z5751,Z2256,Z2256⟩,⟨(R (R Z3123 u116 116) u128 128),Z6895,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4983 u96 96),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1765,(R Z5381 u90 90),Z1765,Z1765⟩,⟨(R u103 Z2429 103),(R Z5862 u114 114),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3449,Z7301,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z856 65),(R Z5092 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u69 69),Z5489,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u52 Z2667 52),(R Z6194 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3694,(R Z7760 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R (R Z5202 u90 90) u114 114),Z1187,Z1187⟩,⟨(R (R Z2157 u46 46) u58 58),Z5663,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6634,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4647,Z436,Z436⟩,⟨Z1553,(R (R Z5314 u90 90) u96 96),Z1553,Z1553⟩,⟨Z2279,Z5784,Z2279,Z2279⟩,⟨(R (R Z3259 u125 125) u128 128),Z6939,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),Z5021,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1819,(R (R Z5397 u90 90) u114 114),Z1819,Z1819⟩,⟨(R (R Z2477 u46 46) u64 64),Z5986,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3519,Z7462,Z3519,Z3519⟩⟩,⟨⟨Z926,(R (R Z5124 u84 84) u96 96),Z926,Z926⟩,⟨Z1962,(R Z5593 u96 96),Z1962,Z1962⟩,⟨(R u52 Z2683 52),Z6294,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3737,Z7814,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4261 u90 90) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5238 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,Z5691,Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z6757,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4911 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5347 u90 90) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,Z7026,Z3341,Z3341⟩⟩,⟨⟨(R Z704 u94 94),Z5049,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u52 Z1835 52),(R Z5413 u90 90),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2509 57),Z6054,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7592 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u52 Z977 52),(R Z5141 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5609 u96 96),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R Z2770 u125 125),Z6370,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5169 u84 84),Z1088,Z1088⟩,⟨(R u103 Z2062 103),(R Z5630 u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2847,Z6466,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z312 7),(R Z4423 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1375,Z5267,Z1375,Z1375⟩,⟨Z2239,Z5718,Z2239,Z2239⟩,⟨(R u121 Z3055 121),Z6878,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4947 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1739,(R Z5368 u90 90),Z1739,Z1739⟩,⟨Z2401,Z5846,Z2401,Z2401⟩,⟨Z3415,(R Z7249 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5079 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨Z2632,Z6138,Z2632,Z2632⟩,⟨Z3661,(R Z7742 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),(R Z5189 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5646 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,(R Z6550 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z395 1),Z4539,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1487 93),Z5291,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2267 u12 12),Z5756,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6900,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z621,(R Z4987 u96 96),Z621,Z621⟩,⟨(R Z1790 u39 39),(R Z5385 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u103 Z2435 103),Z5868,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3472,Z7347,Z3472,Z3472⟩⟩,⟨⟨Z875,(R Z5097 u84 84),Z875,Z875⟩,⟨Z1931,(R Z5495 u114 114),Z1931,Z1931⟩,⟨(R u52 Z2671 52),Z6214,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3710,Z7778,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4179 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1200,(R Z5206 u90 90),Z1200,Z1200⟩,⟨Z2164,Z5670,Z2164,Z2164⟩,⟨(R u57 Z2945 57),Z6654,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4663,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1563,(R (R Z5321 u90 90) u114 114),Z1563,Z1563⟩,⟨(R u76 Z2283 76),Z5791,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨Z680,Z5028,Z680,Z680⟩,⟨Z1823,(R Z5401 u90 90),Z1823,Z1823⟩,⟨Z2487,Z6002,Z2487,Z2487⟩,⟨Z3545,(R Z7523 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z942,(R Z5128 u84 84),Z942,Z942⟩,⟨Z1969,(R Z5597 u96 96),Z1969,Z1969⟩,⟨(R u52 Z2689 52),(R Z6310 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩,⟨Z3753,Z7827,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z267,(R Z4275 u90 90),Z267,Z267⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5242 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2209,(R Z5696 u114 114),Z2209,Z2209⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6809,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4916 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1695 65),(R (R Z5351 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2339,Z5815,Z2339,Z2339⟩,⟨Z3355,Z7064,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5060 u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1845,(R Z5417 u90 90),Z1845,Z1845⟩,⟨(R u121 Z2544 121),Z6070,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,Z7598,Z3613,Z3613⟩⟩,⟨⟨(R u52 Z986 52),(R Z5147 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5613 u96 96),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u126 Z2812 126),Z6386,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z5176 u84 84),Z1105,Z1105⟩,⟨Z2070,(R Z5634 u96 96),Z2070,Z2070⟩,⟨(R Z2851 u39 39),(R Z6494 u28 28),(R Z2851 u39 39),(R Z2851 u39 39)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4439 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z5273,Z1381,Z1381⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨(R u121 Z3059 121),Z6887,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4951 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1753,(R Z5372 u90 90),Z1753,Z1753⟩,⟨Z2408,(R Z5853 u114 114),Z2408,Z2408⟩,⟨Z3425,(R Z7254 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5083 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1895 u39 39),Z5462,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2658,Z6154,Z2658,Z2658⟩,⟨Z3671,(R Z7748 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4071 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5193 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z5650 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u52 Z2897 52),Z6570,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4579,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5298 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2271,(R Z5768 u114 114),Z2271,Z2271⟩,⟨(R (R Z3233 u61 61) u64 64),Z6924,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4995,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u103 Z1796 103),(R Z5389 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u103 Z2444 103),Z5954,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3495,(R Z7359 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z885,(R (R Z5116 u84 84) u96 96),Z885,Z885⟩,⟨(R (R Z1949 u46 46) u54 54),Z5506,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2675 52),Z6238,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3718,Z7788,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4203 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1207,Z5212,Z1207,Z1207⟩,⟨Z2180,Z5675,Z2180,Z2180⟩,⟨(R u121 Z2949 121),Z6678,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4711,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5325 u90 90),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u76 Z2287 76),Z5797,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3322,Z6987,Z3322,Z3322⟩⟩,⟨⟨Z687,Z5037,Z687,Z687⟩,⟨Z1827,(R (R Z5405 u90 90) u114 114),Z1827,Z1827⟩,⟨Z2495,Z6018,Z2495,Z2495⟩,⟨Z3551,(R Z7528 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5132 u84 84) u114 114),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1974,(R Z5601 u96 96),Z1974,Z1974⟩,⟨(R (R Z2741 u54 54) u61 61),Z6326,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3758,Z7843,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4291 u90 90) u114 114),Z290,Z290⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5246 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2217,Z5700,Z2217,Z2217⟩,⟨(R u57 Z3021 57),(R Z6841 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4924 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1703 65),(R Z5355 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2346 u125 125),Z5821,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,Z7088,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R Z5064 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1851,(R Z5434 u96 96),Z1851,Z1851⟩,⟨(R u121 Z2551 121),Z6086,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7614,Z3620,Z3620⟩⟩,⟨⟨Z1046,(R Z5152 u84 84),Z1046,Z1046⟩,⟨Z2042,(R Z5617 u96 96),Z2042,Z2042⟩,⟨Z2825,Z6406,Z2825,Z2825⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1067 93),(R Z5160 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2054 u39 39),(R Z5622 u96 96),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2832,Z6430,Z2832,Z2832⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4307 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1362 u28 28),Z5254,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2226,Z5706,Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z6858,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4940 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1723,(R Z5360 u90 90),Z1723,Z1723⟩,⟨(R u126 Z2384 126),Z5836,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7146,Z3384,Z3384⟩⟩,⟨⟨Z778,(R Z5071 u84 84),Z778,Z778⟩,⟨Z1862,(R Z5441 u96 96),Z1862,Z1862⟩,⟨(R (R Z2585 u54 54) u58 58),Z6110,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3641,(R Z7647 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3868,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1115,(R (R Z5182 u84 84) u114 114),Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R (R Z5639 u96 96) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u103 Z2857 103),Z6514,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4455 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z5278,Z1390,Z1390⟩,⟨Z2250,Z5745,Z2250,Z2250⟩,⟨(R (R Z3119 u116 116) u128 128),Z6892,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4980 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1762 u114 114),(R Z5378 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2425 u39 39),(R Z5859 u114 114),(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3445,Z7287,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5089 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1908 103),Z5479,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R Z2663 u116 116),Z6182,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3690,(R Z7754 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5199 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z5658,Z2140,Z2140⟩,⟨(R (R Z2926 u116 116) u128 128),Z6618,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4627 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5308,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2276,(R Z5777 u114 114),Z2276,Z2276⟩,⟨Z3256,Z6929,Z3256,Z3256⟩⟩,⟨⟨Z657,Z5014,Z657,Z657⟩,⟨(R u103 Z1808 103),(R Z5394 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2463,Z5974,Z2463,Z2463⟩,⟨Z3505,Z7456,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5121 u84 84) u96 96) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1959,(R Z5590 u96 96),Z1959,Z1959⟩,⟨(R u52 Z2680 52),Z6262,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3729,Z7802,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4231 u114 114),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5235 u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2188,(R Z5687 u114 114),Z2188,Z2188⟩,⟨(R u121 Z2956 121),Z6726,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R (R Z4908 u84 84) u96 96),Z493,Z493⟩,⟨Z1659,(R (R Z5344 u90 90) u96 96),Z1659,Z1659⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5804 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩,⟨⟨(R Z701 u94 94),(R Z5046 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u52 Z1832 52),(R Z5410 u90 90),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2505 u128 128),Z6042,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3568,(R Z7589 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z973,(R Z5137 u84 84),Z973,Z973⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5606 u96 96),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R Z2766 u125 125),Z6354,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R Z5164 u84 84),Z1079,Z1079⟩,⟨(R u103 Z2058 103),(R (R Z5626 u96 96) u114 114),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2840,Z6450,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z305 7),Z4331,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1369,(R Z5262 u114 114),Z1369,Z1369⟩,⟨Z2236,Z5712,Z2236,Z2236⟩,⟨(R u121 Z3046 121),Z6866,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4944 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1732,(R Z5365 u90 90),Z1732,Z1732⟩,⟨(R u126 Z2391 126),(R Z5841 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R Z7178 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5076 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1868 u116 116),Z5452,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2620 52),Z6126,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3647,(R Z7734 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),(R Z5186 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2099 57),(R Z5643 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u103 Z2865 103),(R Z6538 u28 28),(R u103 Z2865 103),(R u103 Z2865 103)⟩⟩,⟨⟨Z387,Z4523,Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5283,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2259,Z5752,Z2259,Z2259⟩,⟨(R u126 Z3204 126),Z6896,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4984 u96 96),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1773,(R Z5382 u90 90),Z1773,Z1773⟩,⟨Z2430,Z5864,Z2430,Z2430⟩,⟨Z3469,Z7303,Z3469,Z3469⟩⟩,⟨⟨Z859,(R Z5093 u84 84),Z859,Z859⟩,⟨Z1924,Z5491,Z1924,Z1924⟩,⟨(R u52 Z2668 52),Z6198,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3696,(R Z7762 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4159 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1189,(R Z5203 u90 90),Z1189,Z1189⟩,⟨(R (R Z2159 u46 46) u58 58),Z5665,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z6638,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R Z4649 u114 114),Z440,Z440⟩,⟨Z1558,(R Z5315 u90 90),Z1558,Z1558⟩,⟨Z2280,Z5786,Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),Z6940,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),Z5022,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1820,(R Z5398 u90 90),Z1820,Z1820⟩,⟨Z2482,(R Z5990 u28 28),Z2482,Z2482⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z938,(R (R Z5125 u84 84) u96 96),Z938,Z938⟩,⟨Z1963,(R Z5594 u96 96),Z1963,Z1963⟩,⟨(R u52 Z2684 52),Z6298,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3738,Z7822,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4263 u90 90) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5239 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z5692,Z2198,Z2198⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4912 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1689 65),(R (R Z5348 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2325,Z5810,Z2325,Z2325⟩,⟨Z3351,Z7039,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),Z5054,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z5414 u90 90),Z1836,Z1836⟩,⟨(R u57 Z2512 57),Z6058,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R Z7593 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u52 Z980 52),(R (R Z5142 u84 84) u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5610 u96 96),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u126 Z2800 126),Z6374,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u30 Z1093 30),(R Z5170 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u103 Z2064 103),(R Z5631 u96 96),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2848 u39 39),Z6478,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4427 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1376,Z5268,Z1376,Z1376⟩,⟨Z2240,Z5723,Z2240,Z2240⟩,⟨(R u121 Z3056 121),Z6884,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4948 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1740,(R Z5369 u90 90),Z1740,Z1740⟩,⟨Z2402,Z5850,Z2402,Z2402⟩,⟨Z3417,(R Z7251 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5080 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z5458 u114 114),Z1879,Z1879⟩,⟨Z2652,Z6142,Z2652,Z2652⟩,⟨Z3663,(R Z7743 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z5190 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5647 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u52 Z2884 52),(R Z6554 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u1 Z396 1),Z4543,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1490 93),(R Z5292 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2268 u12 12),Z5758,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3211,Z6901,Z3211,Z3211⟩⟩,⟨⟨(R Z625 u29 29),(R Z4988 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1791 u39 39),(R Z5386 u90 90),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2438 103),Z5869,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3475,(R Z7354 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z877,(R Z5098 u84 84),Z877,Z877⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨(R u52 Z2672 52),Z6218,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3712,Z7779,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,(R Z5207 u90 90),Z1203,Z1203⟩,⟨Z2171,Z5672,Z2171,Z2171⟩,⟨(R u57 Z2946 57),Z6658,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4671,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1571,(R Z5322 u90 90),Z1571,Z1571⟩,⟨(R u76 Z2284 76),Z5793,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z682,Z5029,Z682,Z682⟩,⟨(R u52 Z1824 52),(R Z5402 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2489,Z6006,Z2489,Z2489⟩,⟨Z3546,(R Z7524 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z943,(R Z5129 u84 84),Z943,Z943⟩,⟨Z1971,(R Z5598 u96 96),Z1971,Z1971⟩,⟨Z2719,Z6314,Z2719,Z2719⟩,⟨Z3754,Z7829,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z268,(R Z4279 u90 90),Z268,Z268⟩,⟨(R u121 Z1276 121),(R Z5243 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z5697 u114 114),Z2210,Z2210⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z523 76),(R Z4918 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1698 65),(R Z5352 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2342 u125 125),Z5816,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z5061 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,(R Z5431 u96 96),Z1846,Z1846⟩,⟨(R u121 Z2547 121),Z6074,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩⟩,⟨⟨(R u52 Z989 52),(R Z5148 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u103 Z2024 103),(R Z5614 u96 96),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 Z2813 126),Z6390,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5178 u84 84) u114 114),Z1108,Z1108⟩,⟨Z2073,(R Z5635 u96 96),Z2073,Z2073⟩,⟨Z2852,Z6498,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z337 7),(R Z4443 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5274,Z1384,Z1384⟩,⟨Z2244,(R Z5738 u114 114),Z2244,Z2244⟩,⟨(R u121 Z3060 121),Z6888,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4953 u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1756,(R Z5373 u90 90),Z1756,Z1756⟩,⟨Z2411,(R Z5854 u114 114),Z2411,Z2411⟩,⟨Z3427,Z7258,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5084 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u39 39),Z5466,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2659,Z6158,Z2659,Z2659⟩,⟨Z3672,(R Z7749 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4079,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z5195 u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5651 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6586,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4587,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5300 u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u76 Z2272 76),Z5771,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6925,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4996 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u103 Z1797 103),(R Z5390 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2450 u79 79),Z5958,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3498,(R Z7413 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z887,(R (R Z5117 u84 84) u96 96),Z887,Z887⟩,⟨Z1951,Z5508,Z1951,Z1951⟩,⟨(R u52 Z2676 52),Z6242,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3719,Z7791,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4211,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5213,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2183,Z5678,Z2183,Z2183⟩,⟨(R u121 Z2951 121),Z6686,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4727,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1609 30),(R (R Z5340 u90 90) u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u76 Z2288 76),Z5799,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3323,(R Z6993 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z689,Z5040,Z689,Z689⟩,⟨(R u52 Z1828 52),(R (R Z5406 u90 90) u114 114),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2498,Z6026,Z2498,Z2498⟩,⟨Z3559,(R Z7568 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5133 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1975,(R (R Z5602 u96 96) u114 114),Z1975,Z1975⟩,⟨(R (R Z2743 u54 54) u61 61),Z6330,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3759,Z7850,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z291,(R Z4295 u90 90),Z291,Z291⟩,⟨(R u30 Z1305 30),Z5247,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2220,Z5701,Z2220,Z2220⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4931 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),(R Z5356 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2347 u125 125),(R Z5823 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z5065 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1853,(R (R Z5437 u96 96) u114 114),Z1853,Z1853⟩,⟨(R Z2556 u114 114),Z6090,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3632,Z7615,Z3632,Z3632⟩⟩,⟨⟨(R Z1049 u29 29),(R Z5154 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2044,(R Z5618 u96 96),Z2044,Z2044⟩,⟨Z2826,(R Z6410 u28 28),Z2826,Z2826⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5161 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2055 u39 39),(R Z5623 u96 96),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2834,Z6434,Z2834,Z2834⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4311 u90 90),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1363 u28 28),Z5257,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,Z5707,Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z6859,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4941 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1724,(R Z5361 u90 90),Z1724,Z1724⟩,⟨(R u126 Z2386 126),Z5837,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u12 12),(R Z5072 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1865 u116 116),Z5444,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2613,Z6114,Z2613,Z2613⟩,⟨Z3642,(R Z7692 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1118,(R Z5183 u84 84),Z1118,Z1118⟩,⟨(R u57 Z2091 57),(R (R Z5640 u96 96) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u103 Z2859 103),Z6518,(R u103 Z2859 103),(R u103 Z2859 103)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4459 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z5279 u114 114),Z1391,Z1391⟩,⟨Z2253,Z5746,Z2253,Z2253⟩,⟨(R Z3120 u128 128),Z6893,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4981 u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1763 u114 114),(R Z5379 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2426 u39 39),(R Z5860 u114 114),(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3446,Z7299,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),(R Z5090 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 Z1911 103),Z5480,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R Z2664 u116 116),Z6186,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3691,(R Z7756 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4127 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5200 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨(R Z2928 u128 128),Z6626,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4635,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5309,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u76 Z2277 76),Z5781,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3257,Z6931,Z3257,Z3257⟩⟩,⟨⟨(R u30 Z658 30),(R Z5015 u114 114),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1815 u67 67),(R Z5395 u90 90),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2472,Z5978,Z2472,Z2472⟩,⟨Z3506,Z7457,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5122 u84 84) u96 96),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1960,(R Z5591 u96 96),Z1960,Z1960⟩,⟨(R u52 Z2681 52),Z6274,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3733,Z7808,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4239,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1235,(R Z5236 u96 96),Z1235,Z1235⟩,⟨Z2189,Z5688,Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z6735,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,(R Z4909 u84 84),Z512,Z512⟩,⟨(R u1 Z1663 1),(R (R Z5345 u90 90) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5805 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,Z7022,Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),Z5047,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1833,(R Z5411 u90 90),Z1833,Z1833⟩,⟨(R Z2506 u128 128),Z6046,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3569,(R Z7590 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u52 Z974 52),(R Z5138 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5607 u96 96),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R Z2767 u125 125),Z6358,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1081 30),(R (R Z5166 u84 84) u114 114),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u103 Z2059 103),(R Z5627 u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2843,(R Z6454 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z308 7),Z4343,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1372,Z5264,Z1372,Z1372⟩,⟨Z2237,Z5714,Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z6874,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4945 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1734,(R Z5366 u90 90),Z1734,Z1734⟩,⟨(R u126 Z2393 126),(R Z5842 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,(R Z7217 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5077 u84 84) u90 90),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R Z1869 u116 116),Z5455,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2623 52),(R Z6130 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3649,(R Z7736 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),(R Z5187 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5644 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u103 Z2868 103),(R Z6542 u28 28),(R u103 Z2868 103),(R u103 Z2868 103)⟩⟩,⟨⟨(R u1 Z389 1),Z4527,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1484 93),Z5288,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2264 u12 12),Z5754,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3205 126),Z6897,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z599,(R (R Z4985 u96 96) u114 114),Z599,Z599⟩,⟨(R Z1787 u39 39),(R Z5383 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2432 103),Z5866,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z5095 u84 84),Z864,Z864⟩,⟨Z1925,Z5492,Z1925,Z1925⟩,⟨(R u52 Z2669 52),Z6202,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3707,(R Z7763 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4163 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R Z5204 u90 90),Z1191,Z1191⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5666 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z6642,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,(R Z4651 u114 114),Z459,Z459⟩,⟨Z1560,(R Z5317 u90 90),Z1560,Z1560⟩,⟨(R u76 Z2281 76),Z5788,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6942,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z669 30),(R Z5023 u114 114),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u52 Z1821 52),(R Z5399 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2484,Z5994,Z2484,Z2484⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩,⟨⟨Z940,(R (R Z5126 u84 84) u96 96),Z940,Z940⟩,⟨Z1966,(R Z5595 u96 96),Z1966,Z1966⟩,⟨(R u52 Z2685 52),Z6302,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨Z3739,Z7823,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5240 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2204,(R Z5693 u114 114),Z2204,Z2204⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6796 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4914 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),(R (R Z5349 u90 90) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2330,Z5812,Z2330,Z2330⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5057 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1837 52),(R Z5415 u90 90),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2518 57),(R Z6062 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7594 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z982,(R Z5143 u84 84),Z982,Z982⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5611 u96 96) u114 114),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 Z2806 126),Z6378,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1099 u54 54),(R (R Z5172 u84 84) u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2067,(R (R Z5632 u96 96) u114 114),Z2067,Z2067⟩,⟨(R Z2849 u39 39),Z6482,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4431 u96 96),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1378,Z5269,Z1378,Z1378⟩,⟨Z2241,Z5724,Z2241,Z2241⟩,⟨(R u121 Z3057 121),Z6885,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4949 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1743,(R Z5370 u90 90),Z1743,Z1743⟩,⟨Z2404,Z5851,Z2404,Z2404⟩,⟨Z3422,(R Z7252 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5081 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u39 39),Z5459,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2655,Z6146,Z2655,Z2655⟩,⟨Z3665,(R Z7744 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z5191 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5648 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u52 Z2885 52),(R Z6558 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4551,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5293,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2269,Z5759,Z2269,Z2269⟩,⟨Z3231,Z6919,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z631 93),(R Z4989 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1793,(R Z5387 u90 90),Z1793,Z1793⟩,⟨Z2439,Z5871,Z2439,Z2439⟩,⟨Z3489,(R Z7355 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z879,(R Z5100 u84 84),Z879,Z879⟩,⟨(R (R Z1945 u46 46) u54 54),Z5504,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u52 Z2673 52),Z6222,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3713,Z7781,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4189 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1205,(R Z5209 u96 96),Z1205,Z1205⟩,⟨Z2173,Z5673,Z2173,Z2173⟩,⟨(R u57 Z2947 57),Z6670,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4683 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1574 u29 29),(R Z5323 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2285,Z5794,Z2285,Z2285⟩,⟨Z3319,(R Z6972 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z683,Z5035,Z683,Z683⟩,⟨Z1825,(R (R Z5403 u90 90) u114 114),Z1825,Z1825⟩,⟨Z2491,Z6010,Z2491,Z2491⟩,⟨Z3547,(R Z7526 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z958,(R Z5130 u84 84),Z958,Z958⟩,⟨Z1972,(R Z5599 u96 96),Z1972,Z1972⟩,⟨Z2735,Z6318,Z2735,Z2735⟩,⟨Z3756,Z7831,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z269,(R Z4283 u90 90),Z269,Z269⟩,⟨(R u121 Z1277 121),(R Z5244 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5698,Z2212,Z2212⟩,⟨(R u57 Z3019 57),Z6830,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4919 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),(R Z5353 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2344 u125 125),Z5818,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,Z7075,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R Z5062 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1848,(R Z5432 u96 96),Z1848,Z1848⟩,⟨(R u121 Z2548 121),Z6078,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z7604,Z3618,Z3618⟩⟩,⟨⟨Z1023,(R Z5150 u84 84),Z1023,Z1023⟩,⟨Z2030,(R Z5615 u96 96),Z2030,Z2030⟩,⟨(R u126 Z2818 126),Z6398,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R (R Z5179 u84 84) u114 114),Z1109,Z1109⟩,⟨(R Z2082 u72 72),(R Z5636 u96 96),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2853,Z6502,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4445 u96 96) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,Z5275,Z1386,Z1386⟩,⟨Z2245,(R Z5741 u114 114),Z2245,Z2245⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z591 76),Z4959,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1759 u114 114),(R Z5375 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2413,(R Z5855 u114 114),Z2413,Z2413⟩,⟨Z3430,Z7261,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5085 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1899 103),(R Z5467 u114 114),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R Z2660 u116 116),Z6166,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3675,(R Z7750 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4083,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z5196 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z5652 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,Z6602,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),Z4607,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5301 u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2273,Z5772,Z2273,Z2273⟩,⟨(R (R Z3235 u61 61) u64 64),Z6926,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z5000,Z652,Z652⟩,⟨Z1799,(R (R Z5391 u90 90) u114 114),Z1799,Z1799⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3500,Z7418,Z3500,Z3500⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5118 u84 84) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,(R Z5587 u96 96),Z1954,Z1954⟩,⟨(R u52 Z2677 52),Z6246,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3722,Z7793,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z164,Z4215,Z164,Z164⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5214,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2185,Z5680,Z2185,Z2185⟩,⟨(R u121 Z2952 121),Z6690,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4904 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1614,(R (R Z5341 u90 90) u96 96),Z1614,Z1614⟩,⟨Z2289,Z5800,Z2289,Z2289⟩,⟨Z3324,(R Z6995 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z693,Z5041,Z693,Z693⟩,⟨Z1829,(R (R Z5407 u90 90) u114 114),Z1829,Z1829⟩,⟨(R Z2501 u128 128),Z6030,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3560,(R Z7578 u28 28),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5134 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1976,(R Z5603 u96 96),Z1976,Z1976⟩,⟨(R (R Z2744 u54 54) u61 61),Z6334,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3760⟩⟩,⟨⟨⟨Z293,(R Z4297 u90 90),Z293,Z293⟩,⟨(R (R Z1312 u28 28) u58 58),Z5248,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2222,Z5702,Z2222,Z2222⟩,⟨(R u57 Z3029 57),(R Z6843 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4935,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1706,(R (R Z5357 u90 90) u114 114),Z1706,Z1706⟩,⟨(R u126 Z2377 126),(R Z5826 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7096,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1855,(R Z5438 u96 96),Z1855,Z1855⟩,⟨(R u52 Z2563 52),Z6098,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3633,Z7622,Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1054 93),(R Z5155 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2047,(R (R Z5619 u96 96) u114 114),Z2047,Z2047⟩,⟨Z2827,Z6414,Z2827,Z2827⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33622 ok33622)
