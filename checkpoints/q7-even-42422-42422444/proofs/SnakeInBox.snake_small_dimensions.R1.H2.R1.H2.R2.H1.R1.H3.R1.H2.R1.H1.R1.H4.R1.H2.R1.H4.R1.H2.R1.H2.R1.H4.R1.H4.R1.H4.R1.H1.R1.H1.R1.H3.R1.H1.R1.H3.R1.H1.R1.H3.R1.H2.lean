import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053958868151468056) (lf 57349) (lf 57349)) (node (lf 101717107859607) (lf 9150485886046581620800) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899970267) (lf 82468338319372) (lf 14899970267) (lf 14899970267)) (node (lf 3227943) (lf 972867686445547556) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 8633995046589074866204) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033746499) (lf 8486529206778466173004) (lf 5033746499) (lf 5033746499)) (node (lf 57181383196708) (lf 7674521155976508391444) (lf 57181383196708) (lf 57181383196708)) (node (lf 98966515908636) (lf 1071953475720003632) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 53328528777233) (lf 9150593961442522431532) (lf 53328528777233) (lf 53328528777233)) (node (lf 50032947060803) (lf 5903624711100845686792) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 828752501456273430) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 128655343566906)) (node (node (lf 26941055131661) (lf 9150449851752004452406) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 882780298319052808) (lf 1744981) (lf 1744981)) (node (lf 17248936127) (lf 118753161986074) (lf 17248936127) (lf 17248936127)) (lf 837755296490422296))) (node (node (node (lf 188423) (lf 1117018059967332376) (lf 188423) (lf 188423)) (node (lf 16711622837) (lf 9150611986836148224064) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 891800691847462924) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277119) (lf 7305766428382346068006) (lf 3277119) (lf 3277119))) (node (node (lf 18143619768341) (lf 8486529180390187106332) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026937276964864197) (lf 8855473099850629562452) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 131407143526599) (lf 6493974571253223391252) (lf 131407143526599) (lf 131407143526599)) (node (lf 102266124582956) (lf 118759604551754) (lf 102266124582956) (lf 102266124582956))) (node (node (lf 3422871587) (lf 8486340042399976734772) (lf 3422871587) (lf 3422871587)) (node (lf 130306155323589) (lf 7010438362724686807048) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129386946608) (lf 882787995303313430) (lf 62129386946608) (lf 62129386946608)) (lf 123158724870216)) (node (node (lf 3154468903) (lf 8265123229802647207990) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 999900281473581064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 891813892027105312) (lf 17248821441) (lf 17248821441)) (lf 1026915279751708696))) (node (node (node (lf 9887652997286160605188) (lf 8043591149838238384156) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35738356244511) (lf 8634031099575349706824) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332220182560) (lf 104457765732364) (lf 53332220182560) (lf 53332220182560)) (node (lf 3211615) (lf 96764002959402) (lf 3211615) (lf 3211615))) (node (node (lf 10404368998033204142098) (lf 8264961094718503436332) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 57729259987013) (lf 8486529217773582450784) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 792714901499232276) (lf 62129454227529) (lf 62129454227529)) (node (lf 900818886352863239) (lf 7969885260326791331908) (lf 900818886352863239) (lf 900818886352863239))) (node (node (lf 10847144912193109417990) (lf 7822338320538517733428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 936823494652674056) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 936836688792256538) (lf 811059) (lf 811059)) (lf 119860995244116)) (node (node (lf 16174817457) (lf 7379562422871689527354) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 8191246156226359771144) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 936836690403262496) (lf 3326217) (lf 3326217)) (lf 1053942375476805656))) (node (node (node (lf 5435957257) (lf 7822284264148849655836) (lf 5435957257) (lf 5435957257)) (node (lf 35738289045536) (lf 8855464086054305038408) (lf 35738289045536) (lf 35738289045536)) (node (lf 9445746396616225063072) (lf 114361557975052) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 11543085080) (lf 6979928106) (lf 11543085080) (lf 11543085080))) (node (node (lf 14765236372) (lf 8633977040986658373676) (lf 14765236372) (lf 14765236372)) (node (lf 57730333745161) (lf 666607512983797768) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177963) (lf 81370840383508) (lf 16175177963) (lf 16175177963)) (node (lf 116560447045686) (lf 118754235842634) (lf 116560447045686) (lf 116560447045686))) (node (node (lf 101166211170440) (lf 8486511179185817124916) (lf 101166211170440) (lf 101166211170440)) (node (lf 123709085556937) (lf 738665110645800968) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528373178456) (lf 855780690384781338) (lf 66528373178456) (lf 66528373178456)) (lf 126458870415456)) (node (node (lf 29140413874196) (lf 9150539925943575281722) (lf 29140413874196) (lf 29140413874196)) (node (lf 16711950553) (lf 747678904554258444) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 7010555471708161441828) (lf 3277079) (lf 3277079)) (lf 954873077803057176)))) (node (node (node (node (lf 286739) (lf 1026940568519524376) (lf 286739) (lf 286739)) (node (lf 855785096552530070) (lf 8265096213702441074752) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832853205) (lf 2818785292) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 882796790993469478) (lf 3162411) (lf 3162411))) (node (node (lf 12080873621) (lf 8265096193911231774748) (lf 12080873621) (lf 12080873621)) (node (lf 55530505150531) (lf 8412697198885266473044) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 747678904554307604) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 109961632350236) (lf 104465953275966) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 53330676293649) (lf 7379517383576880857140) (lf 53330676293649) (lf 53330676293649)) (node (lf 12175256455500821782594) (lf 828743704423596040) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132507192090855) (lf 792716001010860054) (lf 132507192090855) (lf 132507192090855)) (lf 112163071557696)) (node (node (lf 26391299309580) (lf 8265042165009354391606) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547348) (lf 999873890375516168) (lf 48384216547348) (lf 48384216547348)) (node (lf 17181687998) (lf 118754235842586) (lf 17181687998) (lf 17181687998)) (lf 981870486713761816))) (node (node (node (lf 9739988966106397196292) (lf 1117024657037197336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638576050203) (lf 7822338331533634011208) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 87967909806092) (lf 15101321435) (lf 15101321435)) (node (lf 3162439) (lf 936839987327483942) (lf 3162439) (lf 3162439))) (node (node (lf 48930482233367) (lf 9150620974244193681436) (lf 48930482233367) (lf 48930482233367)) (node (lf 125358554316997) (lf 8412724223781565628506) (lf 125358554316997) (lf 125358554316997)) (node (lf 130857387704518) (lf 7305631310497920057364) (lf 130857387704518) (lf 130857387704518)) (node (lf 112161729380396) (lf 114361558171728) (lf 112161729380396) (lf 112161729380396))) (node (node (lf 55528894341157) (lf 8043645206227906461748) (lf 55528894341157) (lf 55528894341157)) (node (lf 129757137731789) (lf 7674521149379438624776) (lf 129757137731789) (lf 129757137731789)) (node (lf 132507191877809) (lf 999881586957172758) (lf 132507191877809) (lf 132507191877809)) (lf 128656283091016)) (node (node (lf 7449468967) (lf 9150566945342316298294) (lf 7449468967) (lf 7449468967)) (node (lf 14564352151) (lf 855758700957646856) (lf 14564352151) (lf 14564352151)) (node (lf 3227907) (lf 101165808025632) (lf 3227907) (lf 3227907)) (lf 900818886352863256))) (node (node (node (lf 253969) (lf 9150395794262824747036) (lf 253969) (lf 253969)) (node (lf 11732417495893935505438) (lf 8412697192288196706376) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025113761) (lf 118753161723916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342687) (lf 114361557975082) (lf 3342687) (lf 3342687))) (node (node (lf 18143888236565) (lf 8043618180232095678508) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333745223) (lf 9150666047623862812768) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 81370840121364) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 119858847760436) (lf 7969930296323065118788) (lf 119858847760436) (lf 119858847760436))) (node (node (lf 11879637157) (lf 8855355988668131672116) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192783) (lf 6493974564656153624584) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 792723697592205338) (lf 1859763) (lf 1859763)) (lf 128657088397396)) (node (node (lf 3959857203) (lf 7822320309438543102010) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 972852292208902152) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685)) (lf 954865381221548056))) (node (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744825) (lf 9150620998433449492552) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 107757106135052) (lf 7181492323) (lf 7181492323)) (node (lf 12885426200) (lf 891813893100847152) (lf 12885426200) (lf 12885426200))) (node (node (lf 4228128799) (lf 9150503889449974857772) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013063) (lf 738665108095467528) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177957) (lf 1071938082557460500) (lf 16175177957) (lf 16175177957)) (lf 126456051843126)) (node (node (lf 58827026571307) (lf 9150611980239078457396) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080987069898653896) (lf 6494001586253917896712) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140754200461528) (lf 12348637210) (lf 140754200461528) (lf 140754200461528)) (lf 126459138850916)) (node (node (lf 1098979476296319140) (lf 9150566947541339553850) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762026697) (lf 882786895388639244) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 855785095276511268) (lf 3195163) (lf 3195163)) (lf 1035937872303685656)))) (node (node (node (node (lf 2483101701) (lf 1026943867054456856) (lf 2483101701) (lf 2483101701)) (node (lf 106115288719541) (lf 8265123235300205346880) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 107756703137804) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 828759099599880230) (lf 3309867) (lf 3309867))) (node (node (lf 116560313417877) (lf 9150539909450900865052) (lf 116560313417877) (lf 116560313417877)) (node (lf 55531042086981) (lf 9150566961834990714964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 855765297221812244) (lf 1892455) (lf 1892455)) (node (lf 123155772080156) (lf 107764488159300) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 12886220956) (lf 8486322028001467220020) (lf 12886220956) (lf 12886220956)) (node (lf 44535388921869) (lf 7674512142180183867400) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436268774) (lf 7010555464011580047382) (lf 131957436268774) (lf 131957436268774)) (lf 126456722931776)) (node (node (lf 11812577444) (lf 8855337975369133785142) (lf 11812577444) (lf 11812577444)) (node (lf 117112149942421) (lf 792708306174345224) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105585) (lf 747685504040091680) (lf 2105585) (lf 2105585)) (lf 1116978477548142616))) (node (node (node (lf 1638537) (lf 7822194192156302082076) (lf 1638537) (lf 1638537)) (node (lf 34088820228122) (lf 8486421118188385828936) (lf 34088820228122) (lf 34088820228122)) (node (lf 1843297) (lf 90164919828492) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 1071947978161864742) (lf 3293511) (lf 3293511))) (node (node (lf 48929945329673) (lf 7379508371979579588652) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 8486529214475047567450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 8191075026037589147668) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 125355869110316) (lf 882809987549134910) (lf 125355869110316) (lf 125355869110316))) (node (node (lf 12148121765) (lf 7527172400960118521908) (lf 12148121765) (lf 12148121765)) (node (lf 6376005711) (lf 747672307484540936) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731837104) (lf 738678302235164698) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 116561923440716)) (node (node (lf 62126769446957) (lf 8855446061760190873654) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967005383) (lf 7674728314962298044424) (lf 14967005383) (lf 14967005383)) (node (lf 3318163) (lf 891800692116209696) (lf 3318163) (lf 3318163)) (lf 1008905279020367896))) (node (node (node (lf 647215) (lf 8855256896282189807644) (lf 647215) (lf 647215)) (node (lf 12953575611) (lf 9150566955237920948296) (lf 12953575611) (lf 12953575611)) (node (lf 123709622460577) (lf 96761989693452) (lf 123709622460577) (lf 123709622460577)) (node (lf 3285391) (lf 891820483057057834) (lf 3285391) (lf 3285391))) (node (node (lf 17594132414484) (lf 8265006130714777223212) (lf 17594132414484) (lf 17594132414484)) (node (lf 57729796874309) (lf 9150639028225121796196) (lf 57729796874309) (lf 57729796874309)) (node (lf 60480320979018) (lf 891813891221798932) (lf 60480320979018) (lf 60480320979018)) (node (lf 128654940913716) (lf 999906876395864132) (lf 128654940913716) (lf 128654940913716))) (node (node (lf 11879637129) (lf 8412670159695316156468) (lf 11879637129) (lf 11879637129)) (node (lf 62127843418129) (lf 720650712136286216) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007269) (lf 101166210138138) (lf 2007269) (lf 2007269)) (lf 123159932829786)) (node (node (lf 3959840787) (lf 8486403096093294919738) (lf 3959840787) (lf 3959840787)) (node (lf 53332287234073) (lf 7969930263337716285448) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 101166075953188) (lf 3244303) (lf 3244303)) (lf 954868679756480536))) (node (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 141300197695649) (lf 8043735291414593568844) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772475619) (lf 122052099522572) (lf 15772475619) (lf 15772475619)) (node (lf 14630469656) (lf 855780691190202416) (lf 14630469656) (lf 14630469656))) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 855758700151930888) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 82468338352150) (lf 15906676909) (lf 15906676909)) (lf 105565599039546)) (node (node (lf 58827831894059) (lf 9150666023434607001652) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429430984) (lf 7305658325498614562824) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153058410180837560) (lf 891817184522125338) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 128658296356966)) (node (node (lf 1098979476296204436) (lf 7527172407557188288576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909905947) (lf 972858889278226444) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 101166076461092) (lf 3326235) (lf 3326235)) (lf 954875276826345496)))) (node (node (node (node (lf 4630618117) (lf 1117015860944044056) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184567) (lf 9150566950839874437184) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 118753161592844) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 882806693175001126) (lf 3309873) (lf 3309873))) (node (node (lf 84022336846697872777953286) (lf 9150566931048665137180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747322053) (lf 9150593983432754987092) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427989127207) (lf 972858889278275604) (lf 65427989127207) (lf 65427989127207)) (node (lf 131951865233436) (lf 936857586492899398) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 123158188531868) (lf 7527109350565335220276) (lf 123158188531868) (lf 123158188531868)) (node (lf 43985633099788) (lf 6124994647185017716744) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129454063665) (lf 101165136691222) (lf 62129454063665) (lf 62129454063665)) (lf 112163608428616)) (node (node (lf 129754184655012) (lf 9150503894947532996662) (lf 129754184655012) (lf 129754184655012)) (node (lf 121510330671253) (lf 882806691161735176) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 792721500313878560) (lf 17249018081) (lf 17249018081)) (lf 900814488306286616))) (node (node (node (lf 24740957888517) (lf 6715425576528734748700) (lf 24740957888517) (lf 24740957888517)) (node (lf 1532082) (lf 8043735289215570313288) (lf 1532082) (lf 1532082)) (node (lf 53332287299617) (lf 855775192826560524) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 882802288551657514) (lf 3178833) (lf 3178833))) (node (node (lf 50031738724379) (lf 8855247897879028072492) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503794375) (lf 8855473103149164445786) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642343) (lf 828752501322055700) (lf 66528037642343) (lf 66528037642343)) (node (lf 136350985551916) (lf 999903577189728318) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 125356406571173) (lf 8412616116499787612212) (lf 125356406571173) (lf 125356406571173)) (node (lf 7449731147) (lf 855758700152045576) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 101165807435802) (lf 974947) (lf 974947)) (lf 126457528238156)) (node (node (lf 11216124835161333678096) (lf 9150620988537844842550) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060287918230) (lf 8781532959386884407304) (lf 122060287918230) (lf 122060287918230)) (node (lf 3211529) (lf 972865486348435488) (lf 3211529) (lf 3211529)) (lf 837769590141796376))) (node (node (node (lf 3288473613) (lf 7527109337371195686940) (lf 3288473613) (lf 3288473613)) (node (lf 1581121) (lf 8855446071655795523656) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 104465953177612) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3219847) (lf 1071965570347876394) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 8043681230626878980140) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 134700107366420) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723322594) (lf 882786895791685652) (lf 130857723322594) (lf 130857723322594)) (node (lf 105565330604086) (lf 936857581124190278) (lf 105565330604086) (lf 105565330604086))) (node (node (lf 12416491657) (lf 8412697181293080428596) (lf 12416491657) (lf 12416491657)) (node (lf 101553310987325458780586000) (lf 738665108498317320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 12348375066) (lf 8121147447) (lf 8121147447)) (lf 128657491050586)) (node (node (lf 102266796671155) (lf 9150503897146556252218) (lf 102266796671155) (lf 102266796671155)) (node (lf 15101272277) (lf 999873891047030792) (lf 15101272277) (lf 15101272277)) (node (lf 3195157) (lf 972867685371428900) (lf 3195157) (lf 3195157)) (lf 1053947873035026456))) (node (node (node (lf 46731190542357) (lf 8855337961075482624028) (lf 46731190542357) (lf 46731190542357)) (node (lf 1153027620231053472) (lf 8265123241897275113548) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57731139018789) (lf 675621310784782356) (lf 57731139018789) (lf 57731139018789)) (node (lf 15704342552) (lf 936845484885622832) (lf 15704342552) (lf 15704342552))) (node (node (lf 35736342749209) (lf 8634058105779951190060) (lf 35736342749209) (lf 35736342749209)) (node (lf 972888033719779464) (lf 999873890375270408) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929895) (lf 7674566193072293806102) (lf 62129856929895) (lf 62129856929895)) (lf 119859250413626)) (node (node (lf 10994736881380318609451) (lf 9150422830154240180278) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 6107586579) (lf 8781397851398063046664) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 107759119400986) (lf 2007277) (lf 2007277)) (lf 136355146301546)) (node (node (lf 531458844581576726) (lf 8412616123096857378880) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154083866) (lf 82466190835724) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195173) (lf 936838887815856164) (lf 3195173) (lf 3195173)) (lf 981901273039798296))))) (node (node (node (node (node (lf 155653) (lf 1080980466318344216) (lf 155653) (lf 155653)) (node (lf 105015642841239) (lf 8043699256020504772672) (lf 105015642841239) (lf 105015642841239)) (node (lf 14765744338) (lf 87963077918732) (lf 14765744338) (lf 14765744338)) (node (lf 3260711) (lf 792724797103882278) (lf 3260711) (lf 3260711))) (node (node (lf 83417800140907063963435012) (lf 8855355975473992138780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5570617411) (lf 9150611993433217990732) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 675621314945531924) (lf 125909316706469) (lf 125909316706469)) (node (lf 100066027552796) (lf 972874283515314224) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 53330676293661) (lf 9150611975841031946284) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 6124985639985762959368) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666798638) (lf 738672807227195414) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 131953878499386)) (node (node (lf 24741897609229) (lf 7527172402059630149686) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 891787497708011528) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040845503) (lf 122052099522586) (lf 16040845503) (lf 16040845503)) (lf 864776894657298456))) (node (node (node (lf 319495) (lf 1080990361923141656) (lf 319495) (lf 319495)) (node (lf 16711688377) (lf 9150620994035402981440) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 87965896540172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309887) (lf 855775193632063526) (lf 3309887) (lf 3309887))) (node (node (lf 13745439023113) (lf 8855464061865049227292) (lf 13745439023113) (lf 13745439023113)) (node (lf 116561924391109) (lf 9150621005030519259220) (lf 116561924391109) (lf 116561924391109)) (node (lf 131407143526567) (lf 828750302298767380) (lf 131407143526567) (lf 131407143526567)) (node (lf 105564659515436) (lf 122058139484234) (lf 105564659515436) (lf 105564659515436))) (node (node (lf 6644097059) (lf 9150422829054728552500) (lf 6644097059) (lf 6644097059)) (node (lf 1062970472298815684) (lf 7231799291609604079624) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192107217) (lf 891795194558070806) (lf 132507192107217) (lf 132507192107217)) (lf 1026930672914726919)) (node (node (lf 4228243499) (lf 8412697182392592056374) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 101164197412872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 101165807779872) (lf 3162371) (lf 3162371)) (lf 1035922479140667416))) (node (node (node (lf 9887797112474236461060) (lf 8412526031313100505116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34638576148527) (lf 8855392028460266979400) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 107756703268876) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244383) (lf 1071953475719790634) (lf 3244383) (lf 3244383))) (node (node (lf 10404369013426501156891) (lf 8855256905078282829868) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 40136939708425) (lf 8855464099248444571744) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 101165002211348) (lf 66527500738633) (lf 66527500738633)) (node (lf 109963242962996) (lf 891820485338775620) (lf 109963242962996) (lf 109963242962996))) (node (node (lf 88859811120685952352403462) (lf 8043699249423435006004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523156041) (lf 74773770223624) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 972865486348091418) (lf 679987) (lf 679987)) (lf 123159530176596)) (node (node (lf 131954281685164) (lf 8043645209526441345082) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287332425) (lf 891787499989942280) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 972865487422292000) (lf 3178765) (lf 3178765)) (lf 1116992771199516696))) (node (node (node (lf 3288604689) (lf 8043645193033766928412) (lf 3288604689) (lf 3288604689)) (node (lf 4362469408) (lf 9150611991234194735176) (lf 4362469408) (lf 4362469408)) (node (lf 1859683) (lf 12348882956) (lf 1859683) (lf 1859683)) (node (lf 12080021528) (lf 130849266286634) (lf 12080021528) (lf 12080021528))) (node (node (lf 120957017759892) (lf 8855337969871575646252) (lf 120957017759892) (lf 120957017759892)) (node (lf 114912455614661) (lf 675614712372756488) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726117) (lf 7969930269934786052116) (lf 15906726117) (lf 15906726117)) (node (lf 119858981978166) (lf 1071975465952673866) (lf 119858981978166) (lf 119858981978166))) (node (node (lf 101166882275464) (lf 9150593965840568942644) (lf 101166882275464) (lf 101166882275464)) (node (lf 132505178579145) (lf 8191093033839028895752) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121139304) (lf 96761989693466) (lf 8121139304) (lf 8121139304)) (lf 128657893703776)) (node (node (lf 3557064724) (lf 8412697184591615311930) (lf 3557064724) (lf 3557064724)) (node (lf 16711885001) (lf 81366679191564) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 792723699337134116) (lf 3293463) (lf 3293463)) (lf 981894675969933336)))) (node (node (node (node (lf 9518817198302440767492) (lf 1053962166686400536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828762948696850582) (lf 8412670166292385923136) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853197) (lf 96760244682764) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 891803990382428198) (lf 3195179) (lf 3195179))) (node (node (lf 14228357269) (lf 8412670146501176623132) (lf 14228357269) (lf 14228357269)) (node (lf 46734412161093) (lf 8486484175180238897236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 81366679240724) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 112160655638556) (lf 972881985465417790) (lf 112160655638556) (lf 112160655638556))) (node (node (lf 87045020344130017658339344) (lf 7527091336166825705524) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175328513094859710530) (lf 7010429355525432049672) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 16175194347) (lf 101165136429078) (lf 16175194347) (lf 16175194347)) (lf 116561118134336)) (node (node (lf 24741830492172) (lf 8412616117599299239990) (lf 24741830492172) (lf 24741830492172)) (node (lf 396363501956268052) (lf 1071931485487185928) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 140753462083774) (lf 738678304785334304) (lf 140753462083774) (lf 140753462083774)) (lf 1008892084880637976))) (node (node (node (lf 79791760533807327459983364) (lf 6641602571436743295004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32439015923739) (lf 8043699260418551283784) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 90162772344844) (lf 15101321435) (lf 15101321435)) (node (lf 3211591) (lf 972868784883318822) (lf 3211591) (lf 3211591))) (node (node (lf 48929945346057) (lf 9150638988642703196188) (lf 48929945346057) (lf 48929945346057)) (node (lf 43435608825923) (lf 8634085152666482901082) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857387704486) (lf 720657309206052884) (lf 130857387704486) (lf 130857387704486)) (node (lf 116559775957036) (lf 118759604682840) (lf 116559775957036) (lf 116559775957036))) (node (node (lf 55528894275589) (lf 8412580087702768582708) (lf 55528894275589) (lf 55528894275589)) (node (lf 129757137707204) (lf 675614717875765256) (lf 129757137707204) (lf 129757137707204)) (node (lf 132507057660081) (lf 82470352011286) (lf 132507057660081) (lf 132507057660081)) (lf 131954818023496)) (node (node (lf 1450033) (lf 8412724203990356328502) (lf 1450033) (lf 1450033)) (node (lf 14967054535) (lf 7674701293364533772296) (lf 14967054535) (lf 14967054535)) (node (lf 3252619) (lf 7305766425083811184672) (lf 3252619) (lf 3252619)) (lf 918833285130780696))) (node (node (node (lf 385041) (lf 7379517370382741323804) (lf 385041) (lf 385041)) (node (lf 11732417495893667069982) (lf 8486484168583169130568) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490593) (lf 6979665932) (lf 141302345490593) (lf 141302345490593)) (node (lf 3228009) (lf 12348882986) (lf 3228009) (lf 3228009))) (node (node (lf 18143888236557) (lf 9150422824656682041388) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 8855473108646722584676) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860028488) (lf 828759098391920660) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 123157382692916) (lf 8191291225207982391364) (lf 123157382692916) (lf 123157382692916))) (node (node (lf 12416508069) (lf 9150503893848021368884) (lf 12416508069) (lf 12416508069)) (node (lf 53331750395977) (lf 828750301493461000) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 101166075904026) (lf 1728691) (lf 1728691)) (lf 131955623329876)) (node (node (lf 3557187603) (lf 8043681238323460374586) (lf 3557187603) (lf 3557187603)) (node (lf 48933972287513) (lf 999873890375778312) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 7010510435711887654948) (lf 3293453) (lf 3293453)) (lf 1035930175722176536))) (node (node (node (lf 1812111379) (lf 7527172387765978988572) (lf 1812111379) (lf 1812111379)) (node (lf 106115691323553) (lf 8855491107652069310536) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 108856617779212) (lf 6913024067) (lf 6913024067)) (node (lf 13422362648) (lf 101166881521712) (lf 13422362648) (lf 13422362648))) (node (node (lf 6375612447) (lf 8043735273822407524396) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614601) (lf 747672307484426248) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177933) (lf 720658405899059222) (lf 16175177933) (lf 16175177933)) (lf 128655075131446)) (node (node (lf 32438613270563) (lf 8855473082258443518004) (lf 32438613270563) (lf 32438613270563)) (node (lf 123159329734856) (lf 828753600028393480) (lf 123159329734856) (lf 123159329734856)) (node (lf 140754200461496) (lf 114361557975066) (lf 140754200461496) (lf 140754200461496)) (lf 128658162139236)) (node (node (lf 1098979476296319124) (lf 9150611983537613340730) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930377) (lf 891794094777597964) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244315) (lf 891813892295540772) (lf 3244315) (lf 3244315)) (lf 1053952271081603096)))) (node (node (node (node (lf 4630585349) (lf 1035951066443415576) (lf 4630585349) (lf 4630585349)) (node (lf 12416639157) (lf 8412697187890150195264) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 108856348983308) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 792724798848761894) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 55530505150469) (lf 8412724220483030745172) (lf 55530505150469) (lf 55530505150469)) (node (lf 65428391796839) (lf 891794094777647124) (lf 65428391796839) (lf 65428391796839)) (node (lf 125354795368476) (lf 936856486981271620) (lf 125354795368476) (lf 125354795368476))) (node (node (lf 15033704604) (lf 9150404814656219037748) (lf 15033704604) (lf 15033704604)) (node (lf 42336231399437) (lf 666607518621007880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 792716002755739670) (lf 1974385) (lf 1974385)) (lf 128655746220096)) (node (node (lf 129754184655012) (lf 9150485880549023481910) (lf 129754184655012) (lf 129754184655012)) (node (lf 121510599237829) (lf 7674638242969750470664) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105569) (lf 792721498568998944) (lf 2105569) (lf 2105569)) (lf 810742494416699416))) (node (node (node (lf 24740957921293) (lf 8043555121041219354652) (lf 24740957921293) (lf 24740957921293)) (node (lf 32438948806682) (lf 8633995070778330677320) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690018385) (lf 972867685371379724) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 972868785957175334) (lf 3342663) (lf 3342663))) (node (node (lf 48930482233353) (lf 7822230229749414133804) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736542807803314182) (lf 8634103167064992415834) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243941) (lf 720657311219318804) (lf 62129454243941) (lf 62129454243941)) (node (lf 126455380754476) (lf 891817184790626366) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 15369347237) (lf 7822320306140008218676) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 74769609474056) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919390896) (lf 747685501624123418) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 119860458373196)) (node (node (lf 62126769446929) (lf 9150593966940080570422) (lf 62126769446929) (lf 62126769446929)) (node (lf 14161600663) (lf 7969876220142187741192) (lf 14161600663) (lf 14161600663)) (node (lf 3326211) (lf 7674737335355692335136) (lf 3326211) (lf 3326211)) (lf 1026919677798285336))) (node (node (node (lf 9961593105864873607174) (lf 9150404801462079504412) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12953575607) (lf 8412724213885960978504) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441441) (lf 972874282441244684) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309935) (lf 107759119401002) (lf 3309935) (lf 3309935))) (node (node (lf 17594132414476) (lf 9150449846254446313516) (lf 17594132414476) (lf 17594132414476)) (node (lf 44535120437257) (lf 9150666049822886068324) (lf 44535120437257) (lf 44535120437257)) (node (lf 60480320978986) (lf 101165002473492) (lf 60480320978986) (lf 60480320978986)) (node (lf 131953475846196) (lf 936857579513528390) (lf 131953475846196) (lf 131953475846196))) (node (node (lf 12416508041) (lf 8486457135990288580660) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192777) (lf 7674566185375712411656) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 855775192826560538) (lf 2007253) (lf 2007253)) (lf 1026940568519524359)) (node (node (lf 12282405043) (lf 8633977048683239768122) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 8191291192222633558024) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 855774093314965540) (lf 3260687) (lf 3260687)) (lf 981890277923356696))) (node (node (node (lf 29139004465171) (lf 8412616103305648078876) (lf 29139004465171) (lf 29139004465171)) (node (lf 141300197630113) (lf 8486457149184428113996) (lf 141300197630113) (lf 141300197630113)) (node (lf 128658297356515) (lf 6979928076) (lf 128658297356515) (lf 128658297356515)) (node (lf 15033171992) (lf 882802288954474544) (lf 15033171992) (lf 15033171992))) (node (node (lf 6375596055) (lf 8265123224305089069100) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013001) (lf 891787497707765768) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906480301) (lf 720658406570197014) (lf 15906480301) (lf 15906480301)) (lf 109963645616186)) (node (node (lf 58827831861283) (lf 7084387493895012302902) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 747672309900558344) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 104458571202586) (lf 2105589) (lf 2105589)) (lf 131956831289446)) (node (node (lf 1499191) (lf 7822320312737077985344) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 81370839941132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7305766427282834440228) (lf 3211553) (lf 3211553)) (lf 1008918473160097816)))) (node (node (node (node (lf 4630683653) (lf 1035953265466703896) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 8412724209487914467392) (lf 16711622839) (lf 16711622839)) (node (lf 8265136760400524181660) (lf 87963749056524) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162431) (lf 101166210433062) (lf 3162431) (lf 3162431))) (node (node (lf 10256524826167014998022) (lf 8412724189696705167388) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840344261) (lf 8486529211176512684116) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 6051252713483388846100) (lf 57731273252903) (lf 57731273252903)) (node (lf 136349911810076) (lf 972886383511928902) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 2617548835) (lf 7822257255745224917044) (lf 2617548835) (lf 2617548835)) (node (lf 42336164282380) (lf 675614713715015688) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789796432) (lf 936849887629803542) (lf 62129789796432) (lf 62129789796432)) (lf 954873077803057159)) (node (node (lf 3288719403) (lf 8265096208204882935862) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 891813890416492552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018049) (lf 8781442900588476366880) (lf 17249018049) (lf 17249018049)) (lf 918828887084204056))) (node (node (node (lf 42333143932933) (lf 7379508363183486566428) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564735) (lf 8265096218100487585864) (lf 1564735) (lf 1564735)) (node (lf 53332622901328) (lf 91264431472652) (lf 53332622901328) (lf 53332622901328)) (node (lf 3244369) (lf 891809487940616234) (lf 3244369) (lf 3244369))) (node (node (lf 50031738740763) (lf 9150395803058917769260) (lf 50031738740763) (lf 50031738740763)) (node (lf 15436677319) (lf 9150621008329054142554) (lf 15436677319) (lf 15436677319)) (node (lf 62129454243913) (lf 738671707715567636) (lf 62129454243913) (lf 62129454243913)) (node (lf 100067638165556) (lf 104460584566846) (lf 100067638165556) (lf 100067638165556))) (node (node (lf 1368103) (lf 8486403092794760036404) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 882780298318921736) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 855771894291628058) (lf 974931) (lf 974931)) (lf 128656551526476)) (node (node (lf 12953460909) (lf 8855491097756464660534) (lf 12953460909) (lf 12953460909)) (node (lf 118761350283414) (lf 891787497976676360) (lf 118761350283414) (lf 118761350283414)) (node (lf 3227913) (lf 999887084515311648) (lf 3227913) (lf 3227913)) (lf 900819985864507416))) (node (node (node (lf 5435957261) (lf 7822257242551085383708) (lf 5435957261) (lf 5435957261)) (node (lf 35738356162593) (lf 9150593976835685220424) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191840) (lf 107764488110092) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 12214255623) (lf 114354578604074) (lf 12214255623) (lf 12214255623))) (node (node (lf 10738704532) (lf 8265042159511796252716) (lf 10738704532) (lf 10738704532)) (node (lf 57730333810761) (lf 16442277930) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973843179) (lf 7674728321559367811092) (lf 15973843179) (lf 15973843179)) (node (lf 900819985864507399) (lf 972886378143219782) (lf 900819985864507399) (lf 900819985864507399))) (node (node (lf 12416589961) (lf 8486484157588052852788) (lf 12416589961) (lf 12416589961)) (node (lf 101553901283135817486237712) (lf 6493992579054663139336) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 104457765732378) (lf 7986798647) (lf 7986798647)) (lf 131956025983066)) (node (node (lf 1482805) (lf 8043735281518988918842) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 81365605449740) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 90166933143588) (lf 3162391) (lf 3162391)) (lf 1080969471201902616))) (node (node (node (lf 46732801155093) (lf 9150485866255372320796) (lf 46732801155093) (lf 46732801155093)) (node (lf 1153027619828400288) (lf 8412697194487219961932) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57181383442500) (lf 828744804740546580) (lf 57181383442500) (lf 57181383442500)) (node (lf 16107044888) (lf 972874282441457712) (lf 16107044888) (lf 16107044888))) (node (node (lf 53330676293663) (lf 8855419034664868462636) (lf 53330676293663) (lf 53330676293663)) (node (lf 972891882211819656) (lf 1071931485486940168) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856929871) (lf 720658410730946582) (lf 62129856929871) (lf 62129856929871)) (lf 123157785346106)) (node (node (lf 10994736881380318601250) (lf 7379562420672666271798) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1745107) (lf 792708304429465608) (lf 1745107) (lf 1745107)) (node (lf 2007261) (lf 108856617779226) (lf 2007261) (lf 2007261)) (lf 136355548954736)) (node (node (lf 101717107957911) (lf 8486403099391829803072) (lf 101717107957911) (lf 101717107957911)) (node (lf 51683154018330) (lf 792716001010696204) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227941) (lf 972867685371691044) (lf 3227941) (lf 3227941)) (lf 1008922871206674456))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179096) (lf 286725) (lf 286725)) (node (lf 105015642742935) (lf 9150503900445091135552) (lf 105015642742935) (lf 105015642742935)) (node (lf 14899962066) (lf 90162369609740) (lf 14899962066) (lf 14899962066)) (node (lf 3309863) (lf 101166210170918) (lf 3309863) (lf 3309863))) (node (node (lf 83418980840616371454885892) (lf 9150503880653881835548) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1613893) (lf 9150639015030982262860) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 720657306387431444) (lf 130307497435301) (lf 130307497435301)) (node (lf 102265050841116) (lf 882809992917844030) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 35736342700049) (lf 9150620983040286703660) (lf 35736342700049) (lf 35736342700049)) (node (lf 58829979639883) (lf 666607514460258312) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143398363182) (lf 7010510428015306260502) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136351925076026)) (node (node (lf 26941055082509) (lf 7822320307239519846454) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 74771757088776) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181819102) (lf 6979928090) (lf 17181819102) (lf 17181819102)) (lf 900805692213133336))) (node (node (node (lf 581639) (lf 1117019159478976536) (lf 581639) (lf 581639)) (node (lf 1116998273120780468) (lf 9150639008433912496192) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1576312652513787934) (lf 936836688792256524) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3350935) (lf 7969849215037097885734) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 9150611967044938924060) (lf 48929945346069) (lf 48929945346069)) (node (lf 125358017413317) (lf 9150639019429028773972) (lf 125358017413317) (lf 125358017413317)) (node (lf 127008828350631) (lf 7010483405318030360596) (lf 127008828350631) (lf 127008828350631)) (node (lf 900814488306286599) (lf 12348883018) (lf 900814488306286599) (lf 900814488306286599))) (node (node (lf 1351717) (lf 7379562419573154644020) (lf 1351717) (lf 1351717)) (node (lf 120960239378628) (lf 7305586267904576503816) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507192107185) (lf 936831191234461718) (lf 132507192107185) (lf 132507192107185)) (lf 125357748158536)) (node (node (lf 7449468971) (lf 8634058111277509328950) (lf 7449468971) (lf 7449468971)) (node (lf 14967054547) (lf 1071957875511640072) (lf 14967054547) (lf 14967054547)) (node (lf 3187075) (lf 936849888300892192) (lf 3187075) (lf 3187075)) (lf 1080958476085461016))) (node (node (node (lf 9887797121270329483268) (lf 8486313007608072929308) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638576148511) (lf 9150539933640156676168) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179345) (lf 108856349114380) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277151) (lf 108863999754282) (lf 3277151) (lf 3277151))) (node (node (lf 10404369013426501148690) (lf 9150404810258172526636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 57729796874311) (lf 9150612004428334268512) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 81368826855444) (lf 66528037642313) (lf 66528037642313)) (node (lf 112162266251316) (lf 936856480001900612) (lf 112162266251316) (lf 112162266251316))) (node (node (lf 15503646887) (lf 8265060178308352278580) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434573) (lf 6125039683181291503624) (lf 62127843434573) (lf 62127843434573)) (node (lf 64877763379250) (lf 87967909806106) (lf 64877763379250) (lf 64877763379250)) (lf 125358553464916)) (node (node (lf 1466419) (lf 8486367067296275890234) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 8781541966586139164680) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 999887085186564128) (lf 3195149) (lf 3195149)) (lf 864793387331960856))) (node (node (node (lf 5436088337) (lf 8412580074508629049372) (lf 5436088337) (lf 5436088337)) (node (lf 106115691389105) (lf 8634112164368642523208) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 882809985133166604) (lf 6913040483) (lf 6913040483)) (node (lf 12214255640) (lf 118754235842602) (lf 12214255640) (lf 12214255640))) (node (node (lf 2214846491) (lf 9150485875051465343020) (lf 2214846491) (lf 2214846491)) (node (lf 119310502125765) (lf 74768535617544) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726093) (lf 936830093333495828) (lf 15906726093) (lf 15906726093)) (node (lf 123157516910646) (lf 972891875701358672) (lf 123157516910646) (lf 123157516910646))) (node (node (lf 101166882259080) (lf 8486529193584326639668) (lf 101166882259080) (lf 101166882259080)) (node (lf 132506252353741) (lf 8781388844198808289288) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121139288) (lf 1071953475719790618) (lf 8121139288) (lf 8121139288)) (lf 131956428636256)) (node (node (lf 99517816152213) (lf 8486484160886587736122) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 101165002031116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231)) (lf 1008916274136809496)))) (node (node (node (node (lf 872488965) (lf 1080983764853276696) (lf 872488965) (lf 872488965)) (node (lf 855785096552431766) (lf 8486457142587358347328) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853149) (lf 12348243980) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 91264431505446) (lf 3244331) (lf 3244331))) (node (node (lf 14228553877) (lf 8486457122796149047324) (lf 14228553877) (lf 14228553877)) (node (lf 55530505183301) (lf 8634058127770183745620) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 792714901499101204) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 116558702215196) (lf 104465953521726) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 87046200935750735069642768) (lf 7822239241346715402292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 82468338483222) (lf 16175194343) (lf 16175194343)) (lf 119859653066816)) (node (node (lf 26391299260428) (lf 8486403093894271664182) (lf 26391299260428) (lf 26391299260428)) (node (lf 46734747664404) (lf 7010555456314998652936) (lf 46734747664404) (lf 46734747664404)) (node (lf 15973728446) (lf 7969732118148251156512) (lf 15973728446) (lf 15973728446)) (lf 1026906483658555416))) (node (node (node (lf 9740205138888510980100) (lf 7084324429206577840156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34088820293674) (lf 8265060189303468556360) (lf 34088820293674) (lf 34088820293674)) (node (lf 1843423) (lf 101166075904012) (lf 1843423) (lf 1843423)) (node (lf 3227975) (lf 999890383050194982) (lf 3227975) (lf 3227975))) (node (node (lf 18143619751945) (lf 9150666010240467468316) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630151028807) (lf 8855446081551400173658) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008761233574) (lf 7674566191972782178324) (lf 127008761233574) (lf 127008761233574)) (node (lf 119858310889516) (lf 122058139566174) (lf 119858310889516) (lf 119858310889516))) (node (node (lf 10773132750418740527108) (lf 8486367063997741006900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465227) (lf 720650709317664776) (lf 5436465227) (lf 5436465227)) (node (lf 141303419117745) (lf 1071939182068842518) (lf 141303419117745) (lf 141303419117745)) (lf 1117002666804314119)) (node (node (lf 35737416622125) (lf 8486511180285328752694) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054487) (lf 7305793433487435923464) (lf 14967054487) (lf 14967054487)) (node (lf 3260675) (lf 855771895097180192) (lf 3260675) (lf 3260675)) (lf 954862082686615576))) (node (node (node (lf 647185) (lf 7822239228152575868956) (lf 647185) (lf 647185)) (node (lf 11732412989545260630046) (lf 8634058121173113978952) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890961617) (lf 130849266024460) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342697) (lf 891817184522125354) (lf 3342697) (lf 3342697))) (node (node (lf 15944730714125) (lf 7379562415175108132908) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 792714903244111892) (lf 1925227) (lf 1925227)) (node (lf 125356405981236) (lf 936856481612562500) (lf 125356405981236) (lf 125356405981236))) (node (node (lf 11208532105) (lf 8043735278220454035508) (lf 11208532105) (lf 11208532105)) (node (lf 62127843418185) (lf 7010483398720960593928) (lf 62127843418185) (lf 62127843418185)) (node (lf 134155586912434) (lf 90164919828506) (lf 134155586912434) (lf 134155586912434)) (lf 1117009263874179079)) (node (node (lf 3959873587) (lf 8265042167208377647162) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 74773770616840) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 747687703063347236) (lf 3162383) (lf 3162383)) (lf 1116994970222805016))) (node (node (node (lf 1812127763) (lf 7822320292945868685340) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744801) (lf 9150639012831959007304) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 114354578604044) (lf 15504023779) (lf 15504023779)) (node (lf 13690830872) (lf 101166881767472) (lf 13690830872) (lf 13690830872))) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013061) (lf 74769609359368) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177901) (lf 82466190868502) (lf 16175177901) (lf 16175177901)) (lf 131953610063926)) (node (node (lf 58826892337187) (lf 9150620987438333214772) (lf 58826892337187) (lf 58826892337187)) (node (lf 131955422757064) (lf 7010510420318724866056) (lf 131955422757064) (lf 131955422757064)) (node (lf 1153058410180837560) (lf 118759604551706) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 131956697071716)) (node (node (lf 9002839869819446395028) (lf 9150620990736868098106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454554312) (lf 81368826675212) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 101166076215332) (lf 3277083) (lf 3277083)) (lf 1080973869248479256)))) (node (node (node (node (lf 1409392645) (lf 1053965465221333016) (lf 1409392645) (lf 1409392645)) (node (lf 136901614297269) (lf 8634058116775067467840) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 4966268940) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 8781442903887011250214) (lf 3211569) (lf 3211569))) (node (node (lf 30238247673875) (lf 8412697168098940895260) (lf 30238247673875) (lf 30238247673875)) (node (lf 55531042021381) (lf 8486511196778003169364) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 81368826724372) (lf 61029942616135) (lf 61029942616135)) (node (lf 126454307012636) (lf 107764488405060) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 123158188531868) (lf 7084387492795500675124) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535388872717) (lf 675614712641273864) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 8781442895090918227990) (lf 62129856913489) (lf 62129856913489)) (lf 131954281152576)) (node (node (lf 15839133869) (lf 8265060179407863906358) (lf 15839133869) (lf 15839133869)) (node (lf 121510599237781) (lf 8191147077034557440008) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105537) (lf 87965896622112) (lf 2105537) (lf 2105537)) (lf 819749693805658136))) (node (node (node (lf 42333143965709) (lf 8264916049926136627228) (lf 42333143965709) (lf 42333143965709)) (node (lf 12752216242) (lf 8855355999663247949896) (lf 12752216242) (lf 12752216242)) (node (lf 53332690018337) (lf 90166933094412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 101166881308714) (lf 3195211) (lf 3195211))) (node (node (lf 396334361072549908) (lf 8043591158634331406380) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12027736546106405347334) (lf 8855464095949909688410) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755045) (lf 738671705568083988) (lf 66527500755045) (lf 66527500755045)) (node (lf 128654404042796) (lf 936853181467017278) (lf 128654404042796) (lf 128654404042796))) (node (node (lf 15369412773) (lf 8043681235024925491252) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 792708304429334536) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731607728) (lf 87963749056538) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 123158993305676)) (node (node (lf 11215908654132681342992) (lf 8486529194683838267446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966907031) (lf 8191237149027105013768) (lf 14966907031) (lf 14966907031)) (node (lf 3350935) (lf 891800694129475616) (lf 3350935) (lf 3350935)) (lf 1080962874132037656))) (node (node (node (lf 1140957193) (lf 7084387479601361141788) (lf 1140957193) (lf 1140957193)) (node (lf 12819325111) (lf 8486511190180933402696) (lf 12819325111) (lf 12819325111)) (node (lf 141302345375905) (lf 96764002959372) (lf 141302345375905) (lf 141302345375905)) (node (lf 3252619) (lf 108856617779242) (lf 3252619) (lf 3252619))) (node (node (lf 15944663597068) (lf 7527172396562072010796) (lf 15944663597068) (lf 15944663597068)) (node (lf 57730333745221) (lf 9150666050922397696102) (lf 57730333745221) (lf 57730333745221)) (node (lf 60480320782378) (lf 936849887495585812) (lf 60480320782378) (lf 60480320782378)) (node (lf 136351522422836) (lf 972886377069363270) (lf 136351522422836) (lf 136351522422836))) (node (node (lf 12416589989) (lf 9150539922645040398388) (lf 12416589989) (lf 12416589989)) (node (lf 62128917192721) (lf 720650714149552136) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007221) (lf 91264431472666) (lf 2007221) (lf 2007221)) (lf 125358956118106)) (node (node (lf 12550840499) (lf 8855337977568157040698) (lf 12550840499) (lf 12550840499)) (node (lf 66526426767385) (lf 936823496263729160) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 891802890870800420) (lf 3293455) (lf 3293455)) (lf 1026926274868150296))) (node (node (node (lf 46731190509587) (lf 8486403079600620503068) (lf 46731190509587) (lf 46731190509587)) (node (lf 869299194036617376) (lf 8855392030659290234956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 118754235842572) (lf 1876069) (lf 1876069)) (node (lf 15301640216) (lf 891809488209231920) (lf 15301640216) (lf 15301640216))) (node (node (lf 6375858207) (lf 8412697176895033917484) (lf 6375858207) (lf 6375858207)) (node (lf 972891882211819716) (lf 74771756843016) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8855504637150434525356) (lf 828750302432985110) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 112162668904506)) (node (node (lf 10994520702001000833058) (lf 7379535399074901999670) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 6107603027) (lf 7969741112153366380552) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 107757106135066) (lf 2105581) (lf 2105581)) (lf 136354877866086)) (node (node (lf 34638307581975) (lf 8043681241621995257920) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 82465117093900) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 855774094120435748) (lf 3244321) (lf 3244321)) (lf 1035940071326973976)))) (node (node (node (node (lf 4630814725) (lf 1053967664244621336) (lf 4630814725) (lf 4630814725)) (node (lf 12953526453) (lf 8634085138372831739968) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 101165807435788) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 972878685722574886) (lf 3211583) (lf 3211583))) (node (node (lf 10256632915856606773254) (lf 8634085118581622439964) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377215173) (lf 8855464092651374805076) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 6125039689778361270292) (lf 61029808136231) (lf 61029808136231)) (node (lf 98967589650476) (lf 108864000032838) (lf 98967589650476) (lf 98967589650476))) (node (node (lf 2885984291) (lf 8043618184630142189620) (lf 2885984291) (lf 2885984291)) (node (lf 43985633050636) (lf 6493929528659879837704) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129789796400) (lf 7305766419586253045782) (lf 62129789796400) (lf 62129789796400)) (lf 116561655005256)) (node (node (lf 3288719399) (lf 8486457137089800208438) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 101164197167112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952545) (lf 855785095008075808) (lf 17248952545) (lf 17248952545)) (lf 954857684640038936))) (node (node (node (lf 42334217674757) (lf 7527082315773431414812) (lf 42334217674757) (lf 42334217674757)) (node (lf 35738356244535) (lf 8412670170690432434248) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622901280) (lf 96760244813836) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342673) (lf 96761989693482) (lf 3342673) (lf 3342673))) (node (node (lf 50031738707987) (lf 7379517379178834346028) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 9150639022727563657306) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 7674584206371291693076) (lf 66527500755017) (lf 66527500755017)) (node (lf 102266661453876) (lf 972881980096708670) (lf 102266661453876) (lf 102266661453876))) (node (node (lf 10846928735012479320070) (lf 8855337974269622157364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 891787497707880456) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 891800691847462938) (lf 974899) (lf 974899)) (lf 131955086458956)) (node (node (lf 16174686381) (lf 9150639002936354357302) (lf 16174686381) (lf 16174686381)) (node (lf 122060287819926) (lf 7674737322161552801800) (lf 122060287819926) (lf 122060287819926)) (node (lf 3260681) (lf 87967910150176) (lf 3260681) (lf 3260681)) (lf 1008906378532012056))) (node (node (node (lf 2214731785) (lf 9150422815860589019164) (lf 2214731785) (lf 2214731785)) (node (lf 4362584112) (lf 8486529204579442917448) (lf 4362584112) (lf 4362584112)) (node (lf 9445746397716005126304) (lf 108863999754252) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 16643981319) (lf 118753161986090) (lf 16643981319) (lf 16643981319))) (node (node (lf 120957017759892) (lf 8412616112101741101100) (lf 120957017759892) (lf 120957017759892)) (node (lf 48933703852041) (lf 16443179082) (lf 48933703852041) (lf 48933703852041)) (node (lf 15839617250) (lf 936830091722833940) (lf 15839617250) (lf 15839617250)) (node (lf 109963377180726) (lf 972891874627551306) (lf 109963377180726) (lf 109963377180726))) (node (node (lf 101166882275492) (lf 8855419039062914973748) (lf 101166882275492) (lf 101166882275492)) (node (lf 101553901350691461298454544) (lf 7010501413119470108680) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 4966400026) (lf 2039929) (lf 2039929)) (lf 136354072559706)) (node (node (lf 3557179428) (lf 8265096210403906191418) (lf 3557179428) (lf 3557179428)) (node (lf 16711885013) (lf 720657306387382284) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 1071946878649974820) (lf 3211543) (lf 3211543)) (lf 1116998268757737496))) (node (node (node (lf 29139004465157) (lf 7822338307344378200092) (lf 29139004465157) (lf 29139004465157)) (node (lf 4765294659) (lf 9150566957436944203852) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442468) (lf 7010438369321756573716) (lf 57181383442468) (lf 57181383442468)) (node (lf 16643981336) (lf 999895880608333872) (lf 16643981336) (lf 16643981336))) (node (node (lf 35736342732825) (lf 9150566939844758159404) (lf 35736342732825) (lf 35736342732825)) (node (lf 50033081294923) (lf 5534689829625983565832) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929839) (lf 738672805079711766) (lf 62129856929839) (lf 62129856929839)) (lf 125356808634426)) (node (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 101164196904968) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 936857579513495578) (lf 1941725) (lf 1941725)) (lf 774704900767711256)) (node (node (lf 105015777091751) (lf 8633977051981774651456) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033282596890) (lf 101165136265228) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162407) (lf 90166933405732) (lf 3162407) (lf 3162407)) (lf 1026937269984591896))))) (node (node (node (node (node (lf 548869) (lf 1008926169741606936) (lf 548869) (lf 548869)) (node (lf 855785096552530086) (lf 8043735284817523802176) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305051) (lf 91262015455244) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 855775192826593318) (lf 3326247) (lf 3326247))) (node (node (lf 117110136348821) (lf 8043735265026314502172) (lf 117110136348821) (lf 117110136348821)) (node (lf 42336097181763) (lf 9150666036628746534988) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099008066820260036) (lf 738671705165348884) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 105563585773596) (lf 891817192172601406) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 53330676293657) (lf 9150666019036560490540) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979607107) (lf 6493920521460625080328) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 747680006481952790) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109964048269376)) (node (node (lf 26391299309604) (lf 8043681236124437119030) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547396) (lf 936823494652805128) (lf 48384216547396) (lf 48384216547396)) (node (lf 17181819070) (lf 114356189265946) (lf 17181819070) (lf 17181819070)) (lf 954848888546885656))) (node (node (node (lf 1122313) (lf 1117021358502264856) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 972865486348091404) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178821) (lf 891803990651093030) (lf 3178821) (lf 3178821))) (node (node (lf 18143619768329) (lf 8855473069064303984668) (lf 18143619768329) (lf 18143619768329)) (node (lf 125358554284229) (lf 9150666041026793046100) (lf 125358554284229) (lf 125358554284229)) (node (lf 131407143297191) (lf 7231844334202947633172) (lf 131407143297191) (lf 131407143297191)) (node (lf 109962706092076) (lf 972891881070067792) (lf 109962706092076) (lf 109962706092076))) (node (node (lf 55528894275619) (lf 7822284277342989189172) (lf 55528894275619) (lf 55528894275619)) (node (lf 129756332400836) (lf 675614715862499336) (lf 129756332400836) (lf 129756332400836)) (node (lf 141303419363505) (lf 972859988790296598) (lf 141303419363505) (lf 141303419363505)) (lf 126457259802696)) (node (node (lf 4228243495) (lf 8855419040162426601526) (lf 4228243495) (lf 4228243495)) (node (lf 14564352199) (lf 7305766411889671651336) (lf 14564352199) (lf 14564352199)) (node (lf 3195139) (lf 972878685319921696) (lf 3195139) (lf 3195139)) (lf 1116987273641295896))) (node (node (node (lf 9887797121271134814221) (lf 8855247889082935050268) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 96111964126363120197550110) (lf 8265123239698251857992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179297) (lf 4966400012) (lf 123710025179297) (lf 123710025179297)) (node (lf 3318163) (lf 12348637226) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 7379535393577343860780) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 9150621011627589025888) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044900) (lf 936830091722571796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 116560312827956) (lf 107759119450180) (lf 116560312827956) (lf 116560312827956))) (node (node (lf 15436529831) (lf 8486421107193269551156) (lf 15436529831) (lf 15436529831)) (node (lf 62127843434569) (lf 720650709988802568) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 90162772344858) (lf 1859795) (lf 1859795)) (lf 126458065109076)) (node (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332377) (lf 936823494653067272) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 747687700915863588) (lf 3244301) (lf 3244301)) (lf 900822184887795736))) (node (node (node (lf 5436219409) (lf 8633941003393546321948) (lf 5436219409) (lf 5436219409)) (node (lf 106115691389089) (lf 8855473093253559795784) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 104458571202572) (lf 7181475939) (lf 7181475939)) (node (lf 12482723864) (lf 855785096081817648) (lf 12482723864) (lf 12482723864))) (node (node (lf 2214846487) (lf 8043699245025388494892) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 720650709317550088) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 972858890352525332) (lf 15906726061) (lf 15906726061)) (node (lf 125356540198966) (lf 999913473465630800) (lf 125356540198966) (lf 125356540198966))) (node (node (lf 32438747504683) (lf 8855464075059188760628) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353737) (lf 747672307753074696) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121024600) (lf 107764488110106) (lf 8121024600) (lf 8121024600)) (lf 136354475212896)) (node (node (lf 101716973625493) (lf 8855419042361449857082) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 855765297221763084) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 792723701350400036) (lf 3162395) (lf 3162395)) (lf 1026930672914726936)))) (node (node (node (node (lf 1409359877) (lf 1117012562409111576) (lf 1409359877) (lf 1409359877)) (node (lf 855784546461073558) (lf 9150539929242110165056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 104457765601292) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 1071947978161602598) (lf 3260715) (lf 3260715))) (node (node (lf 116560313417877) (lf 8634031075386093895708) (lf 116560313417877) (lf 116560313417877)) (node (lf 55531042054213) (lf 8855419056655101018196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 101165002080276) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 119857237147676) (lf 891820490707484740) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 123708011454621) (lf 8264961099116549947444) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921925) (lf 666607516607741960) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 972859988790034454) (lf 16040943847) (lf 16040943847)) (lf 125357211287616)) (node (node (lf 130304007577765) (lf 8633977046484216512566) (lf 130304007577765) (lf 130304007577765)) (node (lf 48384216432660) (lf 7305703361494888349704) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105593) (lf 828753601639006240) (lf 2105593) (lf 2105593)) (lf 1053928081825431576))) (node (node (node (lf 9740205143287027277830) (lf 7379472334386467536924) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34088820293658) (lf 8412634141893413404744) (lf 34088820293658) (lf 34088820293658)) (node (lf 1827035) (lf 855774093314916364) (lf 1827035) (lf 1827035)) (node (lf 3260743) (lf 91266445033510) (lf 3260743) (lf 3260743))) (node (node (lf 48930482233365) (lf 7084360466799689891884) (lf 48930482233365) (lf 48930482233365)) (node (lf 12027628456416746422278) (lf 9150593986731289870426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857387475110) (lf 7969714097152671875092) (lf 130857387475110) (lf 130857387475110)) (node (lf 123156845821996) (lf 882809985535868990) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 10773348923200854310916) (lf 9150449850652492824628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465223) (lf 738665108095582216) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837136) (lf 972859989864153110) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 136352864600136)) (node (node (lf 62126769446959) (lf 8634085132875273601078) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564253847) (lf 882780298721918984) (lf 14564253847) (lf 14564253847)) (node (lf 3293443) (lf 882793494874718240) (lf 3293443) (lf 3293443)) (lf 981883680853491736))) (node (node (node (lf 385031) (lf 8486322014807327686684) (lf 385031) (lf 385031)) (node (lf 106115691405495) (lf 8855419050058031251528) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709890896033) (lf 855780690384781324) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244399) (lf 104458571202602) (lf 3244399) (lf 3244399))) (node (node (lf 18143888187405) (lf 8043645201829859950636) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852101) (lf 8855491123045232099428) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 855785094202769428) (lf 61030076604459) (lf 61030076604459)) (node (lf 126455917625396) (lf 972885278631592004) (lf 126455917625396) (lf 126455917625396))) (node (node (lf 12416589991) (lf 8265096207105371308084) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192781) (lf 7305631303900850290696) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 91262283989018) (lf 2040053) (lf 2040053)) (lf 136353669906516)) (node (node (lf 3959840803) (lf 8412616119798322495546) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 1071931485487448072) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 792723697592254500) (lf 3211535) (lf 3211535)) (lf 900825483422728216))) (node (node (node (lf 5570256915) (lf 8043681221830785957916) (lf 5570256915) (lf 5570256915)) (node (lf 106115288670369) (lf 9150666034429723279432) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 118753161986060) (lf 15772459235) (lf 15772459235)) (node (lf 14227767320) (lf 7305766433879904206896) (lf 14227767320) (lf 14227767320))) (node (node (lf 4228112411) (lf 8855392013067104190508) (lf 4228112411) (lf 4228112411)) (node (lf 114912455598217) (lf 792708304429219848) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 101165136298006) (lf 15906676941) (lf 15906676941)) (lf 136351656640566)) (node (node (lf 58827831877675) (lf 9150639001836842729524) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429430988) (lf 7231871349203642138632) (lf 131956429430988) (lf 131956429430988)) (node (lf 136905573990584) (lf 12348882970) (lf 136905573990584) (lf 136905573990584)) (lf 136354743648356)) (node (node (lf 1098977826827436180) (lf 9150666026733141884986) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 936830091722391564) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 936849888569327652) (lf 3293467) (lf 3293467)) (lf 1117002666804314136)))) (node (node (node (node (lf 2483134469) (lf 1080987063388209176) (lf 2483134469) (lf 2483134469)) (node (lf 12953526455) (lf 8855419045659984740416) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 114354578210828) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 855785095410728998) (lf 3244337) (lf 3244337))) (node (node (lf 30238650343447) (lf 8855419025868775440412) (lf 30238650343447) (lf 30238650343447)) (node (lf 97926090784102505085681668) (lf 8855446078252865290324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 936830091722440724) (lf 61029942616103) (lf 61029942616103)) (node (lf 128653330300956) (lf 108863999787078) (lf 128653330300956) (lf 128653330300956))) (node (node (lf 15033958561) (lf 7379535397975390371892) (lf 15033958561) (lf 15033958561)) (node (lf 43985633099844) (lf 5903633718300100444168) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856913457) (lf 855785094336987158) (lf 62129856913457) (lf 62129856913457)) (lf 136352327729216)) (node (node (lf 15839109284) (lf 8855355989767643299894) (lf 15839109284) (lf 15839109284)) (node (lf 119311307415701) (lf 8781442887394336833544) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018097) (lf 972865486348173344) (lf 17249018097) (lf 17249018097)) (lf 864785690750451736))) (node (node (node (lf 42334217707533) (lf 9150359765465805717532) (lf 42334217707533) (lf 42334217707533)) (node (lf 1556667) (lf 9150503904843137646664) (lf 1556667) (lf 1556667)) (node (lf 53332689952801) (lf 91262283989004) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342667) (lf 855780690384781354) (lf 3342667) (lf 3342667))) (node (node (lf 32437673631771) (lf 8486313016404165951532) (lf 32437673631771) (lf 32437673631771)) (node (lf 12027736546106338197510) (lf 9150612001129799385178) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498697) (lf 6493992585651732906004) (lf 57731273498697) (lf 57731273498697)) (node (lf 131952938975276) (lf 972881979022852158) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 125906229502117) (lf 8265042163909842763828) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 101164196773896) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011597390000) (lf 792721498568917018) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 125358016593996)) (node (node (lf 11216124826914795126800) (lf 9150611981338590085174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060287918278) (lf 882780300735184904) (lf 122060287918278) (lf 122060287918278)) (node (lf 3178761) (lf 936836688792600608) (lf 3178761) (lf 3178761)) (lf 1116991671687872536))) (node (node (node (lf 2214731789) (lf 7379535384781250838556) (lf 2214731789) (lf 2214731789)) (node (lf 105565935583414) (lf 8634085142770878251080) (lf 105565935583414) (lf 105565935583414)) (node (lf 9445746397716005191888) (lf 1071953475719790604) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3187075) (lf 936857579513495594) (lf 3187075) (lf 3187075))) (node (node (lf 17594132365324) (lf 7822320301741961707564) (lf 17594132365324) (lf 17594132365324)) (node (lf 48933166948361) (lf 9150666053121420951658) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830449360938) (lf 101165002719252) (lf 58830449360938) (lf 58830449360938)) (node (lf 102266795671606) (lf 8191291226307494019142) (lf 102266795671606) (lf 102266795671606))) (node (node (lf 11879620745) (lf 8265123228703135580212) (lf 11879620745) (lf 11879620745)) (node (lf 101553901350691461298487368) (lf 6125057697579801018376) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147495) (lf 96760244813850) (lf 8121147495) (lf 8121147495)) (lf 126458467762266)) (node (node (lf 12550856883) (lf 9150485882748046737466) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210304249880) (lf 972852293282758664) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326223) (lf 90164919877668) (lf 3326223) (lf 3326223)) (lf 1035933474257109016))) (node (node (node (lf 29139004497941) (lf 8633977032190565351452) (lf 29139004497941) (lf 29139004497941)) (node (lf 1153027620231119024) (lf 9150539935839179931724) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 55531981545509) (lf 675621309711040532) (lf 55531981545509) (lf 55531981545509)) (node (lf 15435874328) (lf 8781541988576371720240) (lf 15435874328) (lf 15435874328))) (node (node (lf 1318945) (lf 8486484153190006341676) (lf 1318945) (lf 1318945)) (node (lf 936859236700815496) (lf 936823494652559368) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 720658408717680662) (lf 1957999) (lf 1957999)) (lf 116560715481146)) (node (node (lf 10994736874783114616866) (lf 8043618185729653817398) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 6107586627) (lf 8191102041038283653128) (lf 6107586627) (lf 6107586627)) (node (lf 2105565) (lf 936856480001851418) (lf 2105565) (lf 2105565)) (lf 131957099724906)) (node (node (lf 531458844581576742) (lf 8265042170506912530496) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083914) (lf 738672804676943884) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277089) (lf 891802891139465252) (lf 3277089) (lf 3277089)) (lf 1117004865827602456)))) (node (node (node (node (lf 73735) (lf 1080989262411497496) (lf 73735) (lf 73735)) (node (lf 136902151184565) (lf 9150593972437638709312) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034767) (lf 855771894291628044) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244351) (lf 101166210678822) (lf 3244351) (lf 3244351))) (node (node (lf 1491095) (lf 9150593952646429409308) (lf 1491095) (lf 1491095)) (node (lf 125908377247941) (lf 9150611997831264501844) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 720657307058569236) (lf 65427854647335) (lf 65427854647335)) (node (lf 100067101294636) (lf 114361557975114) (lf 100067101294636) (lf 100067101294636))) (node (node (lf 2886000675) (lf 8412553066105004310580) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301381) (lf 828744803935240200) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129789599792) (lf 855766397539041302) (lf 62129789599792) (lf 62129789599792)) (lf 119860189937736)) (node (node (lf 4228259887) (lf 9150539923744552026166) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 936849886690279432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952513) (lf 882806692772347936) (lf 17248952513) (lf 17248952513)) (lf 1008900880973791256))) (node (node (node (lf 42334217805837) (lf 7822230220953321111580) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356244527) (lf 8486457146985404858440) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332622835744) (lf 12348375052) (lf 53332622835744) (lf 53332622835744)) (node (lf 3211609) (lf 972874282441244714) (lf 3211609) (lf 3211609))) (node (node (lf 10404224882845128286226) (lf 8043600165833586163756) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 44535120453701) (lf 9150666044325327929434) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642341) (lf 828753600833699860) (lf 66528037642341) (lf 66528037642341)) (node (lf 105565196386356) (lf 7674737355146901635140) (lf 105565196386356) (lf 105565196386356))) (node (node (lf 10847144907794593103878) (lf 9150485879449511854132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 74771756957704) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 87965896540186) (lf 811091) (lf 811091)) (lf 136353133035596)) (node (node (lf 132504104607917) (lf 9150666024534118629430) (lf 132504104607917) (lf 132504104607917)) (node (lf 122059885166742) (lf 7969885227341442498568) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293449) (lf 1071944679626981408) (lf 3293449) (lf 3293449)) (lf 1035927976698888216))) (node (node (node (lf 3288473609) (lf 7379562406379015110684) (lf 3288473609) (lf 3288473609)) (node (lf 4362584096) (lf 8634103157169387765832) (lf 4362584096) (lf 4362584096)) (node (lf 9445746397715736690848) (lf 12348637196) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 10469212184) (lf 122052099522602) (lf 10469212184) (lf 10469212184))) (node (node (lf 14765260957) (lf 8486403088396713525292) (lf 14765260957) (lf 14765260957)) (node (lf 57729796874249) (lf 134702925692990) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973834978) (lf 972858889278668820) (lf 15973834978) (lf 15973834978)) (node (lf 112162400469046) (lf 114356189265994) (lf 112162400469046) (lf 112162400469046))) (node (node (lf 96768164659336) (lf 9150566944242804670516) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553901350691461164236816) (lf 7305649318299359805448) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 66528440295513) (lf 101166881308698) (lf 66528440295513) (lf 66528440295513)) (lf 125359358771296)) (node (node (lf 3557179412) (lf 8486457139288823463994) (lf 3557179412) (lf 3557179412)) (node (lf 15101272265) (lf 738671705165299724) (lf 15101272265) (lf 15101272265)) (node (lf 3227927) (lf 828759099465662500) (lf 3227927) (lf 3227927)) (lf 918844280247222296))) (node (node (node (lf 46731190509573) (lf 8043699236229295472668) (lf 46731190509573) (lf 46731190509573)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (node (lf 55531914428452) (lf 675621312932266004) (lf 55531914428452) (lf 55531914428452)) (node (lf 94568469331996) (lf 96764003172400) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 53328528777241) (lf 8486511174787770613804) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829174317131) (lf 666607513386516488) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856897071) (lf 6493992586751244533782) (lf 62129856897071) (lf 62129856897071)) (lf 126456320278586)) (node (node (lf 26941055131685) (lf 8043645207327418089526) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 855758700152176648) (lf 1794259) (lf 1794259)) (node (lf 140753864851676) (lf 114354578604058) (lf 140753864851676) (lf 140753864851676)) (lf 819740897712504856)) (node (node (lf 105015777091735) (lf 8855337980866691924032) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060556427474) (lf 882787994900283404) (lf 122060556427474) (lf 122060556427474)) (node (lf 3211559) (lf 936838889426518052) (lf 3211559) (lf 3211559)) (lf 1035944469373550616))))))
set_option maxRecDepth 524288 in
private def p28231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38a405582dd0055187e0cf82488c0b007c0cf8fd71c52092404d8259015604642288e2a8b5707d47db8cf08497014c30f80530c0a03bc1258e131c1a2dcc6838c3b033e08a400f806d030216ac0bc424b81de008c0d3824b1c7a344c114811f00da17460bd85ab8b561832125c1a70046092c114811f050f05ec30686550c023d02125c1a701de34345c28f6700be36547a680ab1cba092c7bc80ef034e017c7a680ab1cba3d9c6ca828708a61622143ce5f034e174420f833b066226bc72a8e5b1fde0ba41b8424b80da069c01180ef04b2092a029ce231ce235cc7278ba91a3e319c011819d023e017c076806d001a06040bb8f7d0c1a182c30884910caa196432385a90b76173c30a85cb001600b402981b7008a0a1c15583471d5e3acc1718eb48c0b3fa4302861f9aaa358c60a8d5d0046069c0c08f988c0b3fa40778fa501de069c3028e3d1a2608a408f806d018a17b62f6817a8c0b069c01180ef0c0a09644d2806d0497092c2d5861e8c0b069c07788bf0c0a25cc02f8fab134a3d9c7a68fe71b2925ce5c28229046e25ca302c1a701de096c4d2806d0c0a2e146ca805f1e9a3f9e0558e5d1ef3111c08b4605834e008c07782290c0926960d380231a1a30041148f4103023de40bc48bf9fce26944bf8fef134e06c445f8ff189ce06527f7c50b0b22162a7f4cfe91aaa07d46784fe981de3edc7d2ce131c1a341c61d819f045201b40c080c502f217b67d285ec9f6f03bc01181a703ea344c5938d0d1802017c114811f001a06040bd860d0c16184432a86590c8e16ec2e786150b9600b402981b7008a0af42898347061a0db469246238c8e188a7d5c1a7004603bc7db8fe91e8118167a080c51f5618127f6c57704ed3fae0d380ef04523d041268fe98c02195430f4fe7880215dc2c44fe59c3607d468c46378c4a18da7f1c36306453f8632b85e6827f195432c85fb0c021854097813f1fbf12cc0db409980d2028404c4fdd85720eea7b8c2c51ee13e2e7c5817a9fb70fd42a24fd9804604fa7ebc0670662014a2e9c5d300a53ece0118fb29fab0f7c0184fd3823604f27e8c3670a6d18a631485b69f9f3d5c3154fcd818e04427e5c1a11e8118d632c86349f9309bc0884fc78196197a2e8c0ef0ba13f160fa8f4c8ba301b40fa85d09f8705ec00480be9f8300340224fbf9f0a1832003c05f066a001a1adc63906b53d267a480528baf175c0294fbd803e029c04d4007859a007c0034fbb845615122e6c5cd00a53d0e7a1813e9f73181432385e301393ed600f8fb49f6f08a4123402f803e00ba7dac01100513d9e053805d033a3d3600f8f670c8e181409e8009000a3d327b3c01f0b7e178c7b346218ca218827d9c06d01da08a40fa80bf1f523ec67b085ea9ea7002c0298f530b4d3ebe32386108c6718943194fad8c463eae32385ee9eab173c02945f58452014c7aa80be821717d40854fa980da02627d3c22902e93e96328860e9f4705dc0208fa18c22191c2e5488f9f4201dc03d888e9f432004040878e9f3f0dd47cec3cd07113e6e7b0860c8bab17540294f178392077a304c6091e2e06d27ccc11f1ef73dec7a04f97842e09da7cac149040d3e4e25a85629f2307fc04f4f8f84ce04427c6c1c903b93e2e0298f530c153e2632b86088c33014c30c8f409f0f195430045f58bea3e1632a85ba9eff008c7bf45d1804217420dcc61303713e0e22881168ba3014c2e885ab8b56177c04e4f818c163d8c0db4f7f801e00a22e2c6590b893cf679e81b69efb008c08f8f6b1ef705dc7bcc5ff1eef196430546198c3218027bac10f04f53dce0118f6a8c5b039406580530086173432b85c28b6b18cc02985b50bad16962e88052800f014c2e685d10b4a16ac2db862d000e00b27b8c053056217447b7c6550c593db630286470c613dae08f813e9ed30a0415b4f678052000c04c4f65808206d42e28f638cb218527b0c6550bbd186632a85d08b6316c430c4007800e0ac27afc6570bb53d460108f509ebb19442f64f4b9e9617f27adc0ed01313d6632b85fc9eaf19642f446298cae18a27aac5e91ea719642e74f499e9217527a8c06d1e9f014c2e885ab0bbe026a2f0c5e10ca2180a7a6c0990052176c7a5c6570b6d176632c85d89e9304f47a3c5b10c093d1623384d09e87181402985b10ba93d0608f813c9e7f06d479ec0530c26195c2e64f3b872e023279cc5910a1a161a79bc553053210541cd456d8aa60f742b64f358a9e0fa42b44f3381fe10f2798c0b901a13cb62aa8f2c9e5f06ac12e4f2d83a607aa795c54f0b2e15aa794c54f0b2e15a2793c37507f13c96083825e9e4701c40ef4f218206097a78fc40b0afd3c762cd854f044615b2313c54f0ad111860878460820b06cc082826286f31054277829f06450a5e1ba8379052e002c31386570b453c6e2c7856a9e33079404445718b3215c278bc6570c25186e32b861a9e2b16542bf4f138c5e3c4632885e09e1f07540f44f0d85e600c2782c411065100060038001058a0abc782835a9e17079c0484f098a9e15b2783c44906e13c1631486570c713c0e22a844f0afd0b8e17182ba9e030bbc0184eff8ab20f4c2b24efd883215fa77dc30307ed3be618184d49def10442bf4ef586060ff2779c5590ac93bc62b28eef8a7a0772776c1b10a413bae0e6823d04593ba61a6835314fd) (q (ReplayFast.packedGroup 6 0x5c08e8fa28b4705fc08e85a2868f003c70d823b1876187c6e682671f2205646838b7301da003401080590302066c0888117018e01042e385c30b963e142e685b1005200b40db80ab068e38ac2288e288c3f01640c080f7023a184e12f85a28c23164c21685848c0700a4300c5b71ebe026a015c5fb0c19003e0158611001e358c71e8e71023e068c090c229016b07cc7b54085819a3df2007c611010a3da47278e47188e365412d8d5d019602d46eb8121170a003c66281e70b9f022424cc08d0247105c06f4121988e365412d8d5d01963d8c05ac19d00b2005c0c28f64810b00ac3088f691aba311c24c8e4f03e6173c5c28e47001a0164077819d004602142ff8f470b8a16fc2ea802d057a02d46eb860100860c341a18e5b06d63ea472e82e11cc102d600680591e8e16fc0168f590c2617fc2d985c5033a046c0c2812f1f8206dc1468093869a0c5a042c1fb001a024c02c80ef15b603dc0ce802303e604f40a080090246048408d8dd70c02021466281e71e1e023406c837b0a9a180c2d28f85005a00a473082e10169180e1bd860302fa04e42418fb70735180e248800d00b201042e385cb1f0a16c401681b71f4a0ab41a3839b1caa0b8c72d4085801a01640ce80230c063d542d285c50bb23d5c7c28043017e0304016802901623e34042837505160e1a301c00d00b2180c2db85b91fc2176405f80c11f1a021404183750162151472e849f1efd180e01680291f4a02c472e4601818e03347878cc48b9f180402c819d002e046c0c2813d0bfe3d642e286130c3d1266727820d1a1a07cc077806d033a12643018140893307cc02c819d01de01b42e78b851e9a028c6628fc30236375c0558e5d0242048c10b8f0b1cc2031c24d84991caa3f2c2f580c10756397c1f8c3f10a893f2e7b0809c9e1704641ec8f0a9f8704f4301c6031e2202722e7c19d0b9d3da6308811f033a00ac0f98f69182a06047dec1771f7318347c38f409ed3047c0ce8f6902f605dc114818118cd3ede7d48217022d3ea622384511cbe0cc472d4fa5855a3dfe1d78e548c3b05ec7bb861c9efb01ac2f64f79834608a408f8f6b82f63da63068f8702793d9e0a08f6d0561184601581f31aaa388c7068e130452068c61d818100b205e43078faf0c42172c123825904b6364470d861116e600347e680409eb701b404e46119876016470681811aaa05640888dcd018e0474308405381ea014a7a1c0f11ea1168e0cd85a28c23068c308465980463d0a316c0570c590a5e1bb829680030cbc00045ed834617b232bc0231fd5195619b8f688133039c04c465381ce3ef2328c0e71ecd19360d08f7c805b007c0164029803e00a209ec02302790ace01282b28563009415842af804a0aba15bc025056d0ad601282b48287008c0a141418046050204ec0210139026e010809a8c970d3c18b45698a9e15a22d4c6550b51192632a864a8bf719542fd45cd8cae1732312c6250c99191e31286488c7b189431e46458c8e194a2fcc6510c8917de32885f68b4f19642d345b38cb217e2005c5b3001516be2d7800a8b5b16b400545a98b52002a2d3c5a70015042e02e801f0215091e11480ef0346091a007c01f01ca017c056800f0192042a7a0c0231f953c6e03680211eb53c3e0f380888c13153c78d45718a9e15c2244c551091107b62aa81ec83df15540f7439d8aa60e72243c551090d123e2a8848e89171544245448d8aa212321d1c55307450e7e2a9839e8737154c1cd43a18aa60e820f5c55503d507c62aa81f083d315540f4456b8a9e15aa2b7c54f0add17f62aa8f0e8bcf164c2bf45a38c1205da235c06301ca047c0ce802300d602b4064800f1efe16dc32b85a30bce17f40058f7901823dac7a0846b06ee08ac7ccc55b0a89042e08580289ef72c3c0668af49ef301ac06480be84e309c42bf84ef043a04e2015c09f00553d8e0ac8dd6995713cc0c9460b870a1f422b4c3e30ad104fe011860d027e182a4d2c18118bd25ce4b980cb01922fb24b9cc23019a32aa45fc15918611846114817b0c22191c2e585ed0006010230ac1770c16184432c86470c2a172c30fc1b5008209647e645f3830205fc61845ed81de08a42f4c5ed017d17462fb85f30ca2196430785e91f850a1e7b1860a805700ac1438e231ce2393c63385d10bb737d40ac8e888ba3067408f818102ee182c32c86150c1a19542fd8059002e3df40db812f09663aea143c2871ac6384c71e8d1301de08a40368023034e047c0fa85d0850f067c30f82870bb518066eb81591c8d0a1e0cf811f050e33c4600822902f6183430586550cb217ec30086151a32060402c811f0046056468180171ed606dc09784b31a550a1e0fa811f0046067c1438c1503023dea143c1f5023e008c0cf8229050d187e0cf8e0d1aaa341c61d80ef045201b402c818102f2182c30886590c8e18542f780bf018e032c6c881b50c0b096408845db9aba343407781f50bb6391a2efc4f30645176e03685cf80463ee401181591fa6375a2ddc0ef004607d47d445ab9b9a056470d424b80da03b42db86570bb63ef2029c09d0bc6188c126402b80a6092c2d58e131c1a2dcc6aa8d071876067c114801f00be03bc036800d030205e4306860b0c22195432c86470b76177c2e7861d0b96010406380cb1b221814716861f04b2046422384491c56) (ReplayFast.packedGroup 6 0x2dcc61d81790c360154006826b0ca201440d28e31005216e42e085c50c7a01040be81c30a2614a47148f691fae0d72328c00f1c1a020c61d865102f114b6296852b0afd19466aa865116e5194e00680288ca3186c02a813f1b9a055470d461b818e032c6c8861584d604420bcc08316e630ec02a8e0d1aaa388c0bc861486bf0dac1b6852b1e0505e66aa8e0d01062dcc61d8055001a003c01480cb1b22031c71180ef0452068c02a801f0b6e17047c4861b0b9a18f40bc817d007e18e40e185131c5e0d7c71485291c620cfc716844902290d7e16f835f0862045231cc25904de091c0f9809f1fc9187e20a857e8c2b18542db8029000600142f646158452068c7f08f890c0600240bd461382aa3732301c22901de02fa2f9c1d7047104be27681968107020c70d402b823a05dc015812e8bb311c426e45b187b60dec79b408382b6003e00780831cd5168e19d8658868f07cc7a04083801e020c723410b801a032c085434588de1372041c00f1ad20d1c08f819d010606040bb8faf0b960164011800f0c2603940658f5f0baa107c0238019173a3a447808e9f068a18e2041c00f18bd004e7a08f1b1d2d003e00780131c26358c71e8c510106366407280570b462e44788800d1f22180c68945a398a2384c0d08d631b32032c02b813f02b2378a09fc1830c3d020e71e811f1ac606846288267027e2e4402a800d010633347c88d1301da180c0558e7b0222031c20f81831bc631c47398e7f03420b64016846b9fea16da041c267023e068403580cd010602c40518e7b1a2607fc1d68e7d01e23edc2f4441f801a01547d14083819a01ac0068055023e068401485b70b723e242ec817702f6060c041413f9c7a068462881591f1e378c06381830c3e016c73c803105d639fc326849b1ce9004e0078347033a185403180131aba305408f818102ee18347c28f9119e204fc59f800d014e00a209fc0631aba047c0ce8c15030205dc0ac8d4d002e04fc6c24013883e004c623846b014e3ea2235c00d01960394031810b005216dc7f08f911a1a01b43288eeb017d092e0e4822c8027067408f8013001a3d7a009c46b17da3e4460080a7134a30c40f38063180201b42d1801318d211ac5f680a718e6092c01782e11e7631ba2d1c0a70ca5107e031841f188e2e1406581590b46005c6eb45a3833a05647308dd70236061402085c70b9617ec7c385b1025e3f7c7ec441f81ca018c0ce8023023e107c45f8bc90b4617ca5e4c8bf00c6067405080a91bf22bd45878bc90302032c30f801916c231c45d74df9823e0394031819d0046168e2d18181019600640bb8f771eaa018c0c0811f033a05dc7d785cb008e18e41a28316917f047c0ce8f5f15ea067408f8f5f0b4722fc03181250b4603f47f745ab882a0e7220fc063083e17cc7c88c010062032c0ac85aa8be73e44593441f823e018c0ce8023083e37e40ac80310be63fbc175864d019631ac24d8c72883f01b40318af50302032c20f81769bf3047c031819d02b217cc31c8ff90196187c6fc85191bf93fe66368c3102fe18e428c8c729ebf018c06581811f4518561a3819d001e3d7c6ae8c151a7e047c0c080591ff2185459f4ff982b23e3c6a680c70c3d3d7e1a3819d0046003c3098c471b2a01647fc8b851ebe3ea47dfc26701da02ac72e8f83188e003472d8ffb0b9a16dc7df802c9ff70ccc1988e630b06397a7afcff9170a01647af8fa99f2234327afc00d005216dc7af8fa89ff301640ce81591f1e375c063811b030a005c02085c70b9617ec7c385b1025e3f640db84b31cc10d1e6aa83471c19180e03686029e23029c7c88d128b5b3c442d646018c023ed27dfc2df1cc109a6134857e98e3079c79d4bcf893619321adc5cd06b5107e072860d0c1e3ddc7b08f5d0bee3d54060810d083e2f2c2c18bcf067a026c5dd83b5164d184e1a3811f001e08ec309805f18e23efa7fbc029001a317a7fac11f1eb23e247f9c13d02f607cc7dbc22704ad31c63098347001e017c08f819b0c2a3edc62f84258046099c7c88117180210c407680ab18de11442238c6d18e20cc42e985f908493ede08f861500be317c1338f91022e3004076806d18e63edc17082df18de1144636461580be066c0c0800d0c293e0608b8f8102213c6e7a38f1a9f6f18040174f639e963d02041cf8d0105269602f819b02fe3d8a309c347023e003c11d89a51846060402c8612934b2694033805915ea31b47808c6918be047c0cd81590be630c40bb801d0c1a17ec097847918e5269608f823b134a3edc57a49a59fe600c47fa8e9f05d626947f3cfe70c993fd64d2811f0c7214647524ff382b23e3c0638fef8b5600c26fccc6d0c3e37e27f5c32f1b613fa6770849b1da93f9e752849b1d2d3f5e21881168a07140c5e74fd389ce064a7dfcc231f6f06043094fa981da01b404d45ab823e17cc31c819b02ee19342d5861f18e604fc28c801d18da3c046344fa5822e3e0620980e09eff0d8c29b463983363e040bb43598c720d627bec4e50afd3c6e19d85d49bef3d042f08f1a8b5737f428c849b1bf20bac6fb4347868e3644031800f0b562dcc61d81810196003402085c71c363e1401480a71f22341a7b4c2df1c5d194e01485b71ebe194a7b1c11d002205dc7df80289e17107c1fb45ab868e3644031819b1876060406585ab0c3f))) (q (q (ReplayFast.packedGroup 6 0x5540424d558342341c6aa826b18be00347fa85b7005a3a7c16f8ea49aab0ab4683c26f1f0102d60aa80b48c7334941988d288057020c007802b0c722d446838b3e9a27105c2bf4d07973a06846e68af4999b308c6c58dbd1b62060c5e74c719b7a36c46dd849b0b4703c42d14639801e056c6b4800f0106056c0ab8638987731bc09f8dfa8c7b3a2474f8e97065e012a31cc1a118be368c6f680cb027d187603681f500a517de041800f02ae056c0188f0105d618743098bc90bee35340c18c148c3b09ac08b8367038605f47f34615822e113c070402b801e020c0d0811f00562cfc30a8111018e2bd409f8b6102aa2e7230ac26b175217ee114861d0c7100ae04181a1001e055c01885fb1a9a361460a8017030600ac3268479093635d41738d7a8bf7003c0ad8157010606842fd80c718be04fc6f64605885a115a2fdc03102b6055c2fd86150c2517ee30285fa8c2706846338df51d76005c0c1802b0c9a11e424d8eaf05ce3aca2fdcdfd1fca3eaa2fac5f5055a09ac7d245f58c2a0ab22f0c15b167d021604280b598ce04fc6fa40858bda0214035813f17d9020e0148d5501062dcc00f85e11b22017405980a71c3638ac6838f91075a388c71680b506760ebc71340b59b2203940258009023a18f405a45e181062dcc2f080551875178670d800f0052020c5b9826f187617847148fc9018e17ec7118f910bea045a2fdc1a3027e184a2fac4511a0e02ac71545e181062dcc0078c3b04de04440638613001a060c02085c71f0a3da401640b5834617d2025c1a304523e2a014c029009602d45c285bb80aa311a0bcc1f50b76178409e40b5801e00bc025c029016a015460a8029016a015402e804b02f2003c61185fb18ce317c1358f9118e230022fdc11f045205ec3068f611f0e16ec1a38c008ba305f4248864c8a073f94744449d84e615fa05ac00f0ba200a40bc800f016a12742818af500ae2d445ce8f91199a2c9a281c15b0a06056c13581570222045c06380d90b2617ec689809f04063f5421681e908ae02347808d2186f60e6a689c04b18be37b4695805b002e060c74f802b1e0211e469049a595ba15fa24ec49d1ef62bd402b8b510bf637e224ec15b093a140a2dec05718bd140e62f80571b4512761358f80809b0134025860d0c9e05dc0be81c30a2614a4281410b95ea015c5a840b5801e05e401480b5173a012c0ab89a518ce37d475d805b002e060c0158eb508f23c0475740b5823e012c0ad8ba9021608a405a809e855b3a2408f85bc8217047c5d48b27045216ec7cd817a8053003c014810b055a1274723465386ea0fda24ec49d1ab9180613280c7019604446ca449d9f22343403680ed02aa18046eb42ad8052391c01481790216003c6ae82ad1c9d11ae06380cb1f923652156c0ef034e3f1468681551bae37dc08d8fb51e9604f2086c1d303d1042e014800f170a00be0ad8e46805305e4007810d005e042c60a800d0342047c01485b71f12384a085c10b01e203940d082ad0ca2308c6dd800d005216dc7ac8f730b0636fc24e83b51b610ab6235810b01da06841328ff50b6e00a40068f911801042e32982ad047606ac62f8da304ba042a329c2ad08d706841358ff50b6e3fda156c26502aa06842358fb500520034618402f821a05e41568d73005e194c68985b68ca7194c60a402f821a0ab40078179182a068408f802f1c2705dc0c18d4d02aa35a2689c1a1023e3d647c48f41048a05ea635c593085a162231ec973018e18f47878d1318bd18f661880cb1b1516f631e8c5e810b30c40428cba855b04340bc800f0b7a31ac07782ac98d7003c0bc810d0b7a068408f802f02f608a4156cc67001a00a42db8f59068d00be0d080230c1a3ddc7c28f871eaa00a40178f73001a0af41568491057631aa6fecfab1bef07cc04f463d810a334a2dec1a1023e16f468f822902f618347c28029001a30022dec1a10b7a3d340fa8e8900da18040aa8df4821b05e4007810d0ba218f46fb8df9964e3e445ce4df7973a068457a8ccd16a23736065813f02aa2d82666c26518e33f342fd463d8c7a33340d0815b1a2631c26b1cfeb1b6d344e0658da2999b0684135815b0222031c638c13f02ae37b2628c4e10a16136a328c0e501da33da30dc1a1023e008c2d285d51f0e3ebc7f945fb84d6068408f80ed00da17a4113825703e637da086c00f021a17462e88b3e8bb709bc6b445d182b635a2086c1790342047c011800f0ca2176c1ae85fb0c362ea45a882290bda17440bd806f021a183c7bb8f5d1eaa3c2c061461b834204fc0ab815b1bd917ee0d0811f018e032c4b98b511b5a08a40bd860d0bf6055c0448d8b03b6005c0c1812c8bb7068408f861b0bb62ea41148fb302f62c9c30688bf013d176e0d0813f0bb62f260d089a5823e08a40bd860d1f0e26941a3c347013d186e0d0811f018e186c5e48ba88c37186c0d0811f179308a40bd860f0c4218e408849a582b63f947a048bf9f0e0d1a328c00f15ea18f60ad8c5e8c37056c74445f78342056c6f68ea51d2211e400e802a8b7b03bc0768d1e86bb03bc0728dac82f3003c6aa8e0d01062dcc61d81790c360d746c8863d0ca2069471880e500aa003401485b70b7216f47f085c50bee0104086817d02ce070c05f80c30a5201bc714843707ed18f61328e1a86bb003c6aa8e0d0106) (ReplayFast.packedGroup 6 0x6ec13b40e5869e0c62061c087073902d61ba83fc810b0ce42e640838816100a037c2290499018614082cd056218a4016405d80421954789809c80a7104c071404980922d4402a8c2280930174024404d8a521442025c4f3065500be22f857708b100ae1bf8029880e10a41ff401389c60d12007c00f0052004c706802f170a00ac6ca80b3014e391c72e8d0d075a397c7c88e4f034e01746ae80e500460ebc72a833b0b9a16dc025802d00220132025c2cd1cc100ae723802f170a16ec0178b851aba2b6c623800d009634347c8809f08d6393c0f981a702aa375c08d813d005617fc7a385c50b7e010c016830d057a0d0c1af8e5a809700bc5c28d5d1a0e311c006826f00462b6c076806d01563974029804b1c9e3efc3008111022e06a406c84531cc615fc29281c31cc205f402085c71f0a114401682df1cb5012e0d3804a80a7046c026c1551bad012e0fa8fc28057008c0d380ef1e91004e014800f0106004c015805d00c201546118c6d18be305413781a1023e012c6008f91013e0484633404b81563e0c637402b8056004c007805300962e740098083001e055c01882eb0b7a3332025c15b0215012602b8af48057004c0158b3f0bee305402d8d7e805700ac02485f717390126009800f01060124015806f04d6045c088859301b210b422b83df0062012a024c02b1ad200ac04185f5001d00ae04181a1023e003c2f0802b013e3e440ad81f301862ea2015c0530026012404181a1023e003c13785f7164e01b40158111018e17a4113804d117e095a015c06d0342047c5d4822903ea00ac0bd40538026003c0298e9f00b6317a037cb9d02ae00c45e4861280a7056c025cbc700b62bd2015cfcb0c19004e0418029005602140098d3f0166029c6b48d8119e23e446b980e9075a360c0d08023075e35ec19d85d51e8e0d1a009c0850056020c0d080230052003c029804b00de02d47c8809f1d46368c19781f3075e03ac00940b58ca2068405a80b3014e349c68c8d2904ca3fd430d85c3067e0cec6968d230a520ba40e1836d02fa0c347e08c00816b19440d0811f19ee36ec6d180ab04ca36e430d8c71067e0ba46df8529057617440e1406f8666194403780b3014e349c68c82650c36160c696833d027d01be67b82ad1b4602ac1328db91b7a0eac6d8833d093636fc32685290849012e0078029010600ac042805300de0d740d080230096027c0f980b5016618640c78eb71d720ebc19d8eb2831f068408f82290555012e1ae81a1023e008c1238229009605ec7d785cb031e02cc0538d271a520cfc19d8d2d1a4614a4174836d18020c3400680cb0085063e11481a1004633dc30e8dba80df02140078029010600ac02981a1023e01bc04f83ad03e60ed405a80b31d6e08a40bd860d1f0e3fa40a140b58342047c0618dac80df0d740d0811f0046091c114804b02f6183c310806f0166029c693824904b20eac691833d1a5a14a40e18d2b02fa2f3a037c11f034208a40bd860f0c4233dc0fa824c80a7014c0d0811f004601bc05a8f91013e3a8c6d18e9f15ba0cbc10183a901d60cc41d7854d0baa169474b84631f5e3dbc16382b5093e0abc0bd82831f7502d632880b5014e346431c818e816b02d4156406f80a601bc199cf91075a0cbe6d180b31d4101be029865100de0ab4053818f1a310ab66d1818f84ca186a037c2ad0166029c6938d25065e04fa029c35d0342047c0118053013e07cc0378f791d6a36b456f8eb901660cc421b8e891d6e17542e981fb07520ebc7a38faf0bf21534759814302f6108c231849f04560fc2061c2291ed501be1ae83ad076a01bc0258dad01663ada037cd6301663b741978ed480a70d740d0811f0046091c114804b00de18e403680a703ea014c6dd406f823e0684123822902f6183c7ae835d0046012c20e818f055a03f42f680c300de0fda156cdb719ee0cbc0558db1075636e2123cdad014e347a0c7c1a1023e008c114804b02f6183c310824703ea33dc69280b3065e349c09fc3ab1a4502d66db83311b75021604181a1001e02142ed8d690222031c0aa8c15027e3532042c00f0056020c0d0811f0052021405a818f055a044408b80d908a2112422a84470666346404f81f30b0a14a40e1817d1f79111e08880c71f221854055815518750ab60078083031e0ab405a442582fa070a156c117089211542c442ab82f6183c310824c831f068408f826b055902d60078029010600ac04281a1023e02d41358111022e03642c982ab0666346404f8203085a161422b83d9031e023220fc4730a99063e2aa81e90afe063c29281c2866709ac08b85930222031c0558c5f134a3a8420f844702fa070c2928584855709ac08880c703423e4430a80ed0c3609ac0d08111022e031c7c8861501da047c03685e9044e095c2c980ab066616140f98023084a3fd47a0800d083e170c2db8f470b5e05f4021802d0556070c15e83431da6143415d4333888e160c76e83331dc502d62fd80b50222031c744811f004603bc02585ed00da3a7c31e8d1906620ed475140b58342044406380b50342047c11485ed02f601b43068f87068e1856600813f02aa340a2fdc1a1023e0ab613785fb1d1102166aa808504d618540884085855a35541378085022e11447c88c7f014602c46934c7f98fe02ac66f408584de068408f8111018e)) (q (ReplayFast.packedGroup 6 0x1f610e86670d7a071c03e8685020301dc0ef40a5881e0f641a1407d8cce12640878eff0df5001e1118035013e087403e849904de099c0528085000e0402042c6bb0cca36b478b4007843a12641378267014a06e4042800704e206145fc81f5186d09c668481f51c05001e0a38153000d021671b81851881001e24880ef048602146238bf9187a312c5768021000e017c62284a7189a145c13840858922061400b8d0916f6390471e802100aa018471d84a71c86021413885b7098a00b2138c3390a0a19142ea41b9843a12641378267014a09641388dd31b7233f46158dd71b9e03bc121814702a6008402c8ddb09222d640038dd5094e377428b8085037109c61388f8d1dfe198a138c17d0272004c2a8814b0932043c1338bdf04e2038439a808d06fa368a5efc419081a368c39a40a582fa05bc5ef82291c2602946f04bdf82de05f46058d49014b04e40098f8d0da101f603e82670149178601f873a820330246768d571ab607d40c28d4f0296351a052cc6b022501f610e809f00fa1a04052816f0d2e004c34980e782523e32052c6811e2e197c6c5810119e6028c0528b4701ce365a080c0a1015a02bc58d8d0f01cf0f6c018407d843a02240be809f17c605bc03e8c0f190e2fd460180a10cf2198c00981390cea04a4602407d844600d410e807d017231b436480b901122f8c0b7817d1a4a19c4009807702721d540948c9b01962f7a03ec08917c605ac0b3816f013e15f403e82291c3602e456d801309b613742c1854708e2101471387571f261d5203ec08917c6303c6c5840f082a321c60a8bf51806178401080e7014219cc3368663020201f417e837d0ce10bf617e83011ea5321e0c08183019e34dc0aa8d30981f2f6c0c08183191a05546434c0797ea301c0fa8c0e9a6734cc56e4e278ab2155c3744e1b8dd634942ac8409080e305c2b24e13830605fc6274dfd8d1602e43994c0b830605fc6054de1985e06046f04dfb86ca0ca26fcc46708f935560b78be2885710ac2004be39aaa2f8c06580cd193d2f8e6aa8be30192306a6fbc0b9007e3524605817f1811349669286969b9b104c08780de9b471b943a88da30ec5371e1e282b49b7f19bc3708eff0e8536ee18184d09b73374c67e81f51b8d36de1e38b269b5b01c403d80e1082e1b821bec40906f9362e6c58dad0cc602043374dad80f201dc3634d8b8cbe1a0403d868c9b0308ec63540358e0a1bbc01a8d8b0d3602e43ae8dad08121d3c6c081cd1b6302040ef4dad8e0a00d46c5869b017231b43ae4da382de0c0c6d18e4e9b171bbc0e68d8a9b4734340fa8e0c9b17087433e86d50932043c3b38d8b1e4603826c8c46702de0c0c26b4d8b882e10343a7875d1b0b0dd41e38c8b80f60e2201ac0350d36087436a8d8519161ae46c5826f0933126406d4d8b9a9204a43b780130ef205bc60481851aad35266028d47030235226c2c21d0daa360e0928f8c86fb0df42014c8b8322065c13782ff8afa037a01ac03505fe031c10e867d01121b5403b8bdb190e060c64542ff818e055410e867d01121b5403b8bdb191a060464540358dde07341178243048a1ae46bd867d0d72031c32e825902aa04c40ca80890daa139c27980770ef21cfc5ed8c95191a00d417f8f3e9a6734cc0fa8c7719d6033c5fa4d81843a1b526bdc1bb032135d62ca85889a6734cc64480cf180d35ce1a0851a9ac713b40ca4d5d82de08ca6aacc091a6a033c6454d4d82de34d269dc00d00c30cd40304d2d8afa341a695c33d0d2534a62348d2782de134a692c0b90eb1348e1bf842f0809347e356802b0d5d341e0dd8194983f04c40cb4add95ba2b6e56d8ca5019a307a681c1cd045d2b7656e8d3a99ef34e460680cf191d33c60e68c7e99bf15542bf4ccd839208ba648c3c50d1a31fe05c822e98e310b422d4c6f86e20ca261dc23d187531b61bf8402987716543864c278e820f143a84c178e920f143b14c018dc20f143724be9847a097a5f3c3c51de52f3e06780c9182d2f261e28b2786ea0e2256fc375070d2b7664880cf181d2b6e06480cb17cd26960668c26917f118c2a2465182de08b2326c19b0ba918f620584008b9b0cdc2e6406380b2018c5734639898612fc5334629897212f425a8a608187104c1ec837b0185171e2fd82250b8e186a30ec46708fd186e11c82568c33151c256461586220c3c5f4461386063b12300c1b104b917ee14381168bf30eac2c284a10575010e18880428bef0eac25445f5830201047d081748bdb03b403680be850f0f8414345e986ea3bea2f0c06900da2f6a2edc5a70b7117460108f4e8b9704740c181748b8f075412b42878b32189a0dac19b036a0a1c0ba45c3842a3c22127c24f0b7f075c11a45bd861e10ea2ddc46508f916be0dd827a893f04c40f4448d881e0e6a235c29b090d117e2a3848688b30df41cd445389c215fa223c5970afd10a62748536884b071c0ee442383aa08e21fec29f07410fc62cf81c10a610ea614e835f86f60e7a1aec29d07450d1e09a81f0868b16742bf434386f60e7219fc29f09190cf625f8562867708ec11a433388160ffa198c59f038209ea197c59f0afd0ad61c482ad8a761592155c10708810a0e29c847a848f0df41ff41a987b2116a0c7c13503d105ee11d825e827f15442bf413d8aa615fa090c1c90465042e1f48f2881d3) (ReplayFast.packedGroup 6 0x1dbc15482911c720614621459b8a5238d42c5c185187d073e00380330072040435c8767039a162c3bd81c10b3e001c29b84e104ee073c3bc458b8e7e1d3c1a783010ef2004c3b782a905223a4a180c16f1c9109162cf81c10a1a14d20e8c59b0ad9073e11d86508203001c03a40d38ab602de23285448133151c1df4085881a100203fc34f087501d62cd856a807300cc00386ef007201d469186e280eb166c2b680750d061b84372859b1e1219941f186dd00fe106436f836b05460d2c1458e9280ff03840388db680eb1b942cd80c7017215b437086650226022c07f8079190900e601986ef0b36001c01ac3e11e1100ce003809f006a021408080b70d061b94122803300561b8a019c6e10cb602e41ba80b507f200cc36f803f060230245fa80d501a605ac03f80750b5a0262019c3370172196c1fa84110dda22fc375816f060e30246768233006600e4079854103a2073c26985a709fa3d521fac411189909162d0855306fa103c37180b91ab230340b7803f0dd63df436f40b7806a021404f8007020202dc12281cd07ea02e41198c0d19de06040c1822f1abe352c0fa81491aa10fd604280b706fa1d441ec809f06a30dec21683b8848b0df434885950d1e103c1228559000e0d44345856307ea1a4c0098c170d2d0fd625f8d91096a33cc34b4351989a13bc6958698848b103c09e40b7806a0214003810107ea162c05b816f039a08cc61f80cd0116330a05bc035010a001c08083f50b1602dc3b180130ebe039c3658555048a1cd42728f14848b1d0c3b180130ebe0c3401f8be6816f00d4042800702020fd42c580b70e9222fc398803f181a02e42158740816f02dc2ac8565079a19e205bc035010a001c08083f50b16156400988bf048a138405b873d067a1cda05bc013117e0aa4003803f181a02e4215803f0026027c3ad875505223bcc6218bff063a31a460883cd02ce01b41968351016e1742122c4db09ba151c201850b0489162e00386910b2a1a342c5868b0bc21a5c45fc01309ca31122f0c1cd1b0219422c5c1cd0bc21a5c0b78651047610ac34783751df63be420e84f70b15178600986930522039c34085550afe138434c84bf090211ec092853f03e201c41c643f5800e00d40428101184e101c20883f502de17843478c070d1517860e6816f0ca208cc11d85e11bf90fd601a8085000e04046138411080e15f40e6855907ea0914628873b1a4a326a1fac68d0d1e1a5c1ba88be848b07341fa873b1a4a09121fac559002613742318471028e003c648803f0a8a30341fa87410eb61d5425f8d0b852211ea648c7310a8a0dd43994c278afa07342ac86910e86309c205875106ea02e461d8763117f22fc26e4c3b839a3572613c0070d221cd401f8743187e30340b78e1b00261d7c5f3c2a90522316a080c10117cd305e0b78c078606391a5f3cdcd0e8619cc1e68ef30dc909be274857e8203373420b80e100e2021c78b86ca810b001c080808504de2f9c77f865e97cf105c0708071010e3bfc78b866284df001c042843117ce36fa121c419065102162188683010a3004370866504de03dc06f80db081a090a137c441087a10746038419081a1b7c371837504de0e1a603c0e10802090e0388db70dc5021620b80e1010e0212080c0071a1e090c370837d0dc602e4063843102021992121cd0f018e10c401a8007013e07341218c1718763bcc6918c270172301c6484c3b9dfe07341be8c3b1a1608ba61dc37d1dfe30ec685c0b90ce130ee1be8eff0ce2027c00380351a1e305c1218c07847600d40e68233013e16542c385890a1e10740a383f9180e14fc0c1847d097e12d46794c1784863bfc0e68559182e0df433c81cd02de119c328823309a608ec05c84f71876161a60bc74902de119c32882330a8a08ec05c83730e82020c20187310bc33fb401f81ab0311090e2ac84311dfe15941e083cf0486178400987450e4a0df41bd87551e6e02e439b8245807e3032121c1cd02de19446ac8d0b187e391c12282430066032c7a8832d066e10fa2f0c3c1018e305c394837d06f6349479b85e11819343e1e28ef31b8e01e43324cf398a21dcc177c4710a1e137a01ac69f006a0bba605c13509110bbe3558c0b05de19fa646cca3191e032c5f242ef8ab21aac1778c8c993730346b483130622359c6b58367054532363578c8d0172347a605c5591b9a1abc177c3c50ac909be18a830f18bd00d634f8007013e0df43568661006a19fc05c8c0d1ad233bc1bd826f07b212346b683d501561a9c59b8f3705de1aa41888d6a84df19fc33086af0203044c07f8d38806b373477f86ae800f027c1118035000e302c13781010d3d30de03d81de820304046e68c370d5d040610e869d0cc20734080867e991b07346c0822e990f0dcc1ba84030d5931362758dfa988b0cac1948361054d30f62a982990afe167c1b84c379dfe1982615c0711b8d09be0dd826e981f2f8c56e82291a6509be2db8195032213c4092826f043a3e3436946bb87ca0e6a137c125043a09bc2ac8f8d0d7509be2b28563078212fc25c84c50cea1da439283cd04de1d12605c007044600d436b86a10ab216dc3818563097e06ec37e8bdf826606422dbc1bf1ac514160e38100894f071c0ef407d8afa0652003c223006a001c03e86d684e301c4070426f86f63f720dcc30317d9)))) (q (q (q (ReplayFast.packedGroup 6 0x1482731c3891cbf150c0ef4e5d88ce135a724c3c3078a24fa71dc3c5078e1eda709c1030881000e0cf80029bc30f4c2b34dbf80b23d926a7c4b51ad917d602c85f49a1f384c6f0405d81e60172037c1a300dd05e60d3817899df0d046df4045802e0112011c0231a9d220e1668cee85970b2c68740f181e2220a372c5530dc918e625a863898e3164c6384e398b3a3f42718c4eb1efd22fe0d18fa68cab009432a46bb881e1aea123c409048d177e20c85de86a3104445f406387b20d4202fc05f00c538be25985ba9c0716547014e2d8b1e189a01ac59900692fd62c88bf49c57163c2c34e29854a0e6a690c3db1a41389e23484d6831704a40c545f78bee189a70dc1d7040d380e12985869bfb15242564dfb88de138c24442b383aa08d213ec27d0565050e08f81429bdb0dfc21783b69a870a4430e4c198f0e1e141e48790934b30644d28d429bbb103c1ce4acd898212ec2628acc9b7f0b1c6a34db9927228f40408872876b0ed41054dad8966130425f8a689b47298c3148a5c9b030f142b04d7580da03b47a94d6d8aae158a6b5c4110bcd35a62ff8fd89acf01c4052464d82ea3ebc3264d5f874a153260cc0cf0192306204dc5910afd01a6034809a9ab706c41314d479a8e0b4c16c8ed89ab305542444d5188160ca26a7c11f0b4d352e2a383a099df0b146774d49857e2eda022c1850089351e75f82df1d85171e13385c69a6f13a417e45e58c8e1792699c16f1dd5343e6878ec105c23b0a687c2d71a1d0b2e16182cd05963b3a698c1a10b9534ae0d08f729a3f347c5df4d2584ae2e9a68fcbb305822f5a687c2d91db533d629e81de99e710541bd83a099df0b045d84ced88da122264dc547077532462aa8efc990310541a14c2185863a4a609cc131a7a03346104c13819e032460943fd86f610541fe45b58b6a0ada63fc54b077d2b9e63f8ae7019a2cb263fc0cf01922b92319c1290901002e0058633056d31ee6228b9a98d313a42434c4d88ca11ea622c2c705a63a3a621c4f11e2930fe10c8074987b13c42bf4c3b80f60e3a58fc0a1163d30b661680a7015a31ea616cca3014633d2594cb2901422c42613c2210119301e276853091df029c0568c808bdf106408945c988da12b20cec19d0cb101060468089082e0e6a002c47109bd000e1148181000a02fc00180090be900162f78f5d1f5e17247d380050081220e1f980c48beb066c2fa453581da3d6a0a1c1a1028514ce29985750a6904fe09f870318d6156412a86ec827f155c3b9813f0c22143c3bb413f805631ac30884f7047604fc3ad84110826220c29e8c7e827f3044635853d04761944015861109ee10b42c986b70eb6301c39e88ef009613cc1b0813f054d305e07e825e9107225c603888291df14ec22b83c11e0a0c942798285070e23ba608c42d0c2231ac2c983d906a2115c04f820306f6154c1db839b05c612842a64c078a7236ea445cc0718221e3403d888a982301dc04087fc980f1ecc421807912a10fe605c83f897ff00fc06b4bf58a1a16125f3c5570ac11b961bd854c87170a3c1c5853f08fd1b5e14786bd88ce11ea2f0c53b071116b6209845c8a57094c6ba446b897e10ae23e83f18a72158a180c22300e90bf6236848684f713e423484d083ef13cc0ca413b80e2078209bc03d006504062788137032d00f60dd8131032100e609881f0806700cc080870500721c0c00386d70ab200f42b184c5097212fc37986ff0dfa09ec236823b0ab204ec0fb427b838a071c0c786bc827704ec122c2b9095900f601981010e0a00f436b41cf8972158a01ecc6b0df63bfc33340398072051c2ca81cf048a0704003827b0a1a0fc42c284eb0079073e0038033038200e40a38245068216541b386fb04f603dc2868585027b107421f40398382001c01986d702ba049401c8135084a1af201cc1c1000e058c01981010e0a1654350827b00721bfc122850d07e212bc2c284eb05d600f6224836a80731bf40e084b5006f392c63181811cd900ce00380370b4200d401b8dcd007200cc00386b90d3600f4208813d08561d7209ec6b91b9a1a6c0e680b9027a35743bc413d88221684272813d117d00f639f803f005611ac3ae403780720734019800702021ae40e7837d0eba0c0439f8037182e1de201bc0330202001c01c81cd039e0c0439f837d0eba1ae432e80130ede14ac34d841701c2021c36a81390252352c6168ded1ba202ec05e803d006e059c0b582fc8a571cfc01f846b81723032180c41506021de4272832b187a0ca2180c6b902de10541be875d0aa61944119823b0b2a02e434d80e10afe09dc04384ef03561b543b78129030d073e01981010d7200e40e680070e9e073c29585ad0bc21de40b78651047616542c384f709a6118c233876f09de1dec3b3830108d60dc2180c32706020a6c1a9872e8cb7156c23485448bc3139426e846308e215142ad87748b5b00cc08081cf0ece1ae401c800709d616b4194840b08321d7434d80b91876166a2d6c74f06c616b439745d18476161a2d6c3c309d614ac1c38389050a0a3c038832b0ede0d1c20c86d501021a6a295c37306ea020c3ae41cf8066040435c8039039e0dbc628877902de0734003852b0b5a06ac0c345ad8b3e09dc11d822c8a5700cc295859b98a21de2295c0330e7e1d3c35c800702de166c1f884e90a56) (ReplayFast.packedGroup 6 0x1be0378e489ba305bc0904b4b82de061a58fcdf118c6060c7254b09985a2d2c58f8b08986330c46f181811bad314e27484888b1738d42c58dd09893343c71b8c41030a374a619cc331c7e314c0c18de4986730cc0bf8185189130ce61981811bb13eb628484d893bb3eb44e683c913b93eb61e290e093370c44316496f92de22ea037c99b079e4392035c06b0c063eb403750e988de13a426e50e783a61532872c98513120f144c950e383921942870c3cf139125be491816f12dd437e16282df173543762a481e8a1b7239448083c311e1436682587e107a628ea825c3cd078a1f92808ce651d7a08a46c4500fa022403c8258a98a1af021c0f8434588260d1286ac54b040d3926724899e941328245008a0f0786287a504ca0907920f144fb4f2388263c8a869c4190095434608b80daa19f0d3429050cd92920d2c49e50cb8266065a864c46f218f139c26e50c5844600d2861c12908d5200640083c9079a1e62400c8d707aa1e723f5c80107920f343f5480194820f5440050c1813e0eea85fc4b5097e25aa85ec07103c542ce8378413182242ca85dc971098224fa56ac4b715a9014e08780528663087419850b984aa3ce285bc25518d5428614890a0a16b10b45fa50b3847241bc0ea90b1882642be04680e0a147166421690a318d542b61288c6aa1573da430846058b2618121c5c07b071542a6483812912e1429e143906ea14b0f8431350a388260f8401a85c708b542861478a36a13f0a4484f43eb87d638b284fc28f1455427620b839ca1370f4c331506fa00641ba7f1c4eb05323f8a84cc4b50b75425e19d825e9f57167c7d5509586f641ae094906aa05b1074816506b83c60774038854120d60e82849c41701c142461e08342a11f0f6c1a1508d878a3bc456f84790acd422e2b2853908f942266fc851d02fe418a843c2510565421620e84f70b1919360cd864ca1070d3c155508185220a3c51a507f85220a3c516507d9f662b7a834c3e91c59087e1e1906880eb087c03a4ef984763be283dc3dd0c4d3e261818f889e230ae47885079869e110283bc3c720eb01ec731507384761802838c07b03c541be2119006a0db06c480d506b850a11fa2b6c58f044615b27f9c1b10c0208ec7f98e2aa0d30d4c21d506786a6130428d506586a63ffa831c46709a541861818f44a0bf04a40ee505d86060c5a82dc28f15bd41666c287e6a0af01ec25350558b1e15a2829c2210c1141461488adea09f0a4435e504d80e20f041c4504b87a22912824c3c50acd411e27b841d1fc1386e0a282131c3541161e0902ea087165c2b45041826a122a81fc285064540f6083843ca077107481cc23b1e9540de1a58ffe87f70c0c77a83fb0a7e107426884f71fc140d610d856ea0670494212503183621472817c28515bd3e4e20e8f92a05b13dc2c2502b8cb60e0c0ef502985720bea7e1c3cd1f85409e15c84a8a04b10742c4502389d233b2810cfa70915407e274848ea03b11b4122501b820e098a80ccef312110ab61568386a02f10745fa5015885e0212808d011201d404e1e283c9079a1f924cec5590aae2672808c3c70796296a724c9b30786264a504d0111411258e724893f12c60f0c4aa4e49a02639241e78932a02724dc1e4894ea0230f3c4f9499b93360f244c4500f90321fbc1e18804a01b0d3c1a98930a01704d40f7500987ba38b2803c1170931401608b80dea007094411b50018b2a09442c4409b8aa213a404d4fff87a20aaa7fec4e9088d3fee23682ba9fcf0dec7f34ff9853e0caa76ac4ef1da93fde2778efc9feb15040ee4ff389ee14727f7c23b0b7d3fae0d8851e9fd311b42454fe787ba0e6a7f2c18503c53f862c78584959f2b3c25f84c514bd2b3e56784c314d53f7e27784869fbb027c1df4fd980e20d0a7ebc4eb088d3f562a984eb082a0cba7e8c071094d33d667a85649f9b08ec11b46458c8a18c2519c291051e28ca7e5c0f7005d3f262ab85649f8b04a477845df86c6177a7e1c07b05693f0609281969f7f0a441c64fbd825237e27d0c4111f413ede2a484a89f6b02041488f6a9f670f0471649118aae24427d7c54109a13cbe11d8f2e9f57070413b46498c9216927d4c10304c53e9e2a482389efb11b47be4fa58b2e3e6a7d1c1e303be150c29e838d08f2158a7d0c36508ad3e6e10d856a9f2716147c7c4f709a13e2e09484249f130a4472e831b0306350a7c3c12903c53e1601f831a9f0304947bfc1ab03252f9e25a8be69efb05142564f7b8102371a7bcc12503b93dce12a85889ed7397c1c64f6989ee3d127b2c1bd03293d7e08180fd10213d6e25f84c312793d6607f84409cfb39f44324f519e9e294c1ea88109e9f0f3c1e987e68f1f040c3c74f4d897e13045364f4b8b1e16227a4c1c703c13cfe2ac85629e6f05141034f238a9e16642bf4f1b81ee037a789c07b1f3d3c460a284ae9e1716542c24eff81023c5a77cc1c504693b8e1e283c914ad3b761e283c914b13b5614d82fc9d830f1475dc4bf0acd3ae667a85629d6f040c06b4eb388ca12cc23d4e7f837639fa757c081094d1e0e040807b0f053a8e081843c888f153c2234ded857237b20ccc1bb03313a864568081154d3a5e04081e29d1f21ec25f88789d130f0c1e28a629cff04cc0cc4e7d81fe1f5273dc081071d39e615c84ae9ceb130436b4e7386a6)) (q (ReplayFast.packedGroup 6 0xb2e165841108321d9c34d80b90e0a400411c8717022a07540818ae7011e2c02165c74f0ede1cfc154829106062eba054c40706fa102c1b782a905ed012e5dd8b83167a012c054876f05f215f42ec83370ef2133c5e285831ec21d741be840b05961d3a17cc5ff05f2160c19b48bf84522e9a2ffd0a51679171e200875c866f2cf45c18ba7046e08a438242f997062eec5e284a9099e11c43bc42cb8e7e4454887417980561d74181873f06c23c12054c60917060c04110821b02f2053c0a580a9171e06445af817f0cc105e62488b3d17062dc4256811f1a5615242ff8f7702f22d7c09c817d047222fc69241799706047c59e8af3030634c445f82271a4902a610d809f164a08845c1814f02962e3c0c88b5f02fe1ac423c8bad050e02a408b8b4e8097171c6a8860900960b2c17c84b70446088410d809f028e2c945b88497178a05e40548b4f022e0fd460682a4815302840548b0d1e762efa0bccb83023e068404f8b25167a2eec33581790cd230345d381170ce6160c5a78bc102120cdc7a142f98c122cf410d809f028e1b9c5928b7103ea125c5d38bc51a46160c7b087548597182478c82f90e4a086c04f814705961b9a17cc60909661cac10d809f028e1bb4165cb2516e207d424b8ba7178a16042b4404b95e62eec5d68313222e0b2c23c8b5f0442055409c807d00950b2e1658f190e4a0f8c17c4f19896e12ec3b642cb95e62eec5d68313222e0c9459e84eb06c60cac20584191e320b5425b82cb0d26088c0658f83169d3c6659e8af30e4a1c7c3448479017203345af86f3161a3c6411c51178e6e12dc259871920861cf26a8caf317761dbc25b84b30e5e1dec628877905f62eb417b831306c61cfa17dc285222a0a641b184eb0e9e0bec6a883c115be1d7288ac73f0552444e181911186fa1d72606c36707ea0bec60682f6a21f0a445d650a588023d843ae45c78eea38b43b48b3d17060f8c39384c10ee6165c7d281470dd22dc469585ff1eae2e6c1118677013e2c940fa806d01da2e9c12b85c7214a089c5a7876101fe02fa886c4ed088d352e20a829f1a960cfa0c9c1310325072e0e5807303bd442e1ef8604a17f094412989678b6e00ca4b2d0bf12ca12e44b3510987e6257a870c1291c5d43560de8e309edb28ec04088709e6f020443d4a95913e020454c481f8972207a3ffca9507a61ffa409c3c5079a204a424c89100f62122550c0710af6154c2aa80e11b15205e1e283cd102d2a7654f8aa709662a8a54dc4b9097e2a6a3fdca9d096a2a823f9c8a9096622b22efc285010e1fec148828f0fe6177c3f24e9b847a3dfc12e4e8b89ee418a742c3ab095d39b611e825c9c3b06ac7f14d138aa6344a6efc1b11bbd38660388f169c23165412980e89b43074c79b45d189ee17426cfc1290855367628784a89b1f04cc278848899a3105414f839a997f143c7f04c69844a0572255c50f0955303615483e50549008600f8021004a2c92450c4bf114128362a984090afd1f6e04483428faf13c487044e188e2138213ec27d22123032305c4ef091d0bae20b83a083cb084c08640af82b2055c0f280ae84fb033c60641419d0e126c70b40af80620bac15e8f01013e07cc81a820706be152425687db04ea31a40578cd71cda3a3474a827d1d5502be0a08ccf1d0e385c7458e85015e126c1c287fe828333440a0849b197e384470c8e1d04fb02bc12d860a82830af413e86311e8e05047088e1d04b61f5a0a0c1a702811f5e3eb8a23079a2832668ce6919a23a6c12d80af0fad09f613e826d1d2131a66d48d8f1b3e36746d081a7093605047b6827c8fb7112408981171fda03823ebc7dd0fae12e425a87db18d21f520f2cf01006205340ac82f3013e081c86a81e500813d9e24d81a71ecd32a60c183130d5100b602a802c993310541d14c93851a11ea644c59907ce189a60ec4bf0d792fae6448bea97c330745f04bf197e232640658cae991332a40658c92983b32240658c9c981b30740648c0ca213033469c5107819e03346a251058ede1ae409486d4a2071a4c358818317c536fe0068dbe97430fcc5d04f6197820fcc5dd4c71881e02941cb80f718e13c8e01f87a698ef31dc0538afe836b04740bf81b48c8b13c4243450189ce3c8a15bc495056e19142804d69804635a2034cf6100d14406110813503d243fe2a4856b0aea1222845c4bf211523b6476879f078a1e7287ec8f112020f1c3d348ed87a60f3447650fb826a40e287cc2111e5940e6108810c9fc7119c7f1847c84f306fc2cf82789eab38b41e08c31887a107481c825e865f060c618405189da0cba023c281066a009407685d71eaa18dc7bb85c5061205d405c804680170144027800a84db0cd414082ae81e709b42bf409d81e6027287bc2f3088a0daa87ac34f087d409611d9024a1e704e40af50f1847a3332877c2c31d9943b605180a116a943ae2a4820a8bb7176c0164fe3824a064a7d6c29d05f913862708fac88b310547f1433f89de0cfa022c05900890c9e2048458864b0c9c2be8324a1cb0d148374fe59fca098a870c13319d9392603b8f169c7f06c41304e3582f631aa6f8c3751a3f01e41c44c11881e3042605c46d18150b2e1658d1e9bcb01640014de38546123a69dc0551a7537666ec83cf07a619aa6ecc67307aa1c826ebc03102c1374e27485510689) (ReplayFast.packedGroup 6 0x44443a74025808a009407c877b1e721dd462887790b2217cc382804b02a206f40d2404b808a17cc38280f90ef616446288779004a3ce43ba81a70ede12dc397858900961ae427681910a6e053417980af0419012e02280f90ef616443b780251e721dd425b872f1c621cfc2f9870518a21de40d3816f009609260a6858a834f056c0ac81530322069605f816f0d7103e601285f3008a1c143b784b30eea0be402e877902b6056410982170322441438b86b902de06c46e74025808a1dbc0128775028a12bc256850d0b06151c3bd840509821d7439783b707b60f0417982f10e9e2b7c19282910e7d00962f9876f0e0a12cc3bd859118a21de401281a5017f1dbc259877b096e1cbc025873f09d60d8c745852e8097015c889804a80af395424d8e0c80970c343b7874f05520a44728849b1c1100960a98151029a064435c816f0b15000e01285f3004a000c025805709361254022876f0e0a12dc259872f0ef61644628877901f202fc0d2809d16cd06960b786b9023713b47b2409d83e62e145bf8b8b066a08142c18b1b171201b407683f3084e179404e40f996662b9459f816f05f61ae459d90d501e30c4c39f40bf8452418a02bc775008b163c7cd40258006012c0a3802500ae2d9c5b9804516f20cd41408495034a141c3b487710c9e31447b7877309820ac202bc49b0eea163c716849b0ed215a41ee8727054e0b042608b81175e2ee40d083350502133c15b4025804a126c3b487750b1e38b4304856907ba1c9c153809f058213045c08baf11062cec59187730342047c19a852901da088c02f8658804b051c01287750b1e38b42b483dd0e4e0a9c1608b6e804b051c012809f163100960a380f916ee160c5b38b3116da08a40d180ed00da2dcc19a8aeb004a03c408d82bd04da18ac3178f6f1eae18842d280bf0492015c063825902222d1208dcb6716622db4114811b096e0b24160876f16ea2dbc1ee82a682371cbc3798e2d050e0acc1ee87210cd61b0c6c2871c81e32dcc1408335166203142f585f11ede18dc07840f9966203b45b98281066a0fcc21386430c823dbc31a80f1855e0c2415e82c1061a0a945b7404596ce133c5bc4019804a016c7b8400b82ca065c0e14009846e259a001c49100960be40048f390016000c3b787790ef61304022805d003202a62ca80e9046e00ca00cc76f0e2e08dc00c405d828a12b4024c549040d011617c87790ede12440038717046e00640f981450cfa31ac3b38117020e2d1c5968b4d0cae2d1200cc705004a1bbc04f823d15e22ea459c8b2116fe0cd4140806d02e60ac431585a70032005c30e4007842e001a001c60900060864003c237000d000e7a586091c5a163c79c82370436027c0ed84910006053c0aa804500922ccc5c28b7f00ba2d9c5ac80ef066a046c0d38658809301245788ba916722c845b68b5d050201b404bc1a1023e005c6b4404984522cc459f8b15066a0a040fa86e70dda13047b340458dfa1c0c26085690de5000e248802500be01140018b8d17222cd40d180ef066a0a042da40038922017c022809f012e01241f58f35022e023406d8d8b15fa2bfc5808ae1161603b400140498e561bcc36e87070a3208f402484451755025e15e82c50092322422282a71105012608b837117562bdc5a08b5301de000e0658002808b00945998b8516fe2dec19a828101de067c2d28f6f05620af41628b87088a0dc2005cf390016163c30482210d9a1b4c26085690d85002e3b787790daa0acc005803d043a3684019400b8ef613042488717008a084c005404585661c1401286ef013e08f45788ba916722c845bf8335050201b40b7817305621ae431581310b4e005c5ae400b83a6051424f81c302c5002617c80090c121de45be8b9d0016133c5d2400b80122e7459b86090ede160c286877b09821cbc0548ba10eb9002602580450012086412880068013012424880970016086c12b80f9044e052c00485831f4e12a2004c009065e047459780f116c50cbe5998b8901e319547e780f0812f38b407c814f00bf025c577805f00ce3e0c57b409780b2016c02b8b931f062d2202ecaed00b6015c5c38f83168d002e0248097166601745768281066a124401280f902962d6400b809f00162c6a02ec49103e607f40ff84af1636160c036805d1711025e0248281066a124404b80f9895a152407c42cb8d6e1ddc0b7870281f3086c30d4097804a07f40a58257029e027c0c88097166a2bbc5ad8b1d002e002e036800b1ae9025e04b818102fe2ba204bc09f044e1984351869f0c9a42cc07c809702222c5a024ce2d15ea2e1402482cb03fa052c5b08301029e005c08e818304ae06445c882270cc21a8c2fa80fd216604445a842cb970a2cfc2488b73095e068408f85830b462f2a024caf500b601245e382671f05011617c804b0ede1de4233832f09ee14343bd84c109a20be43bc832f0b06143439780a90eba124419a8281056218ac31885c51e8e0b2c6958303066e0fcc57c8b770296053c5b1804517290cde5988ae50296053c5978045166902a6054840085972ccc5c482cb07e6171a197c4af0296053c0c886b9065e0cdc267840b95da2d640c28b7a866f2bec5cb818516c90cbe57a832f17090be62388d9c85972fd43bd857d0bb21de4054875d0596103c20a876706de1cfc1a78303178d))) (q (q (ReplayFast.packedGroup 6 0x2b6c6528c7d018b029c32f409781fa01dc6504095803e381c6a98c391c4634147108dcb023a0154006806d059a0a042ed402189de0252001c021008a000a04acc6f05360caa02bc6f902de1d62026c16f0df20c0c37a403b80ae125c24a8e0a8007000c0268bdf0076004c3bc87750d7203b407c870502de031404b84e90b2214dc04a81591e02123a07cc5f3004103b6001804d17be1ae40098779004217cc382816f01da01640a58b7c81db054c12440c18b2214c204ec25304ed025e01d87750006004c3bc85110ef613e402bc0571cb1013601d80210006004c0268c3f049e07040dd87790eea1c14288877b0d7205bc27c8b8b1cb2054402bc49b1c1d013601d80210006004c04b865d0ef21dd438b80990a2613a40de86b9018212242a482390e0a05bc02b804d02a2056c04a404d818a2ccc5768b83092a0cd45c5804d170e0274162805b0622090411f835a8183000c0108097007602640de86b90eea004c3bc814902ae0314054c16f0be61c1202bcb8502a2015a04cc0470385025e7cd8fa50aea432c0e140959c0a126c722403b80423df400140218006008401d846d1b1e025480181c3204605242e4409588da02546c78032812b11b412b8d8f1e72070a01dc0210006004c0a3803b012a025c05482af01320554060814d018a03b40c1869f0d4203e435140ed96be126c5ab40c59706126c5b340c1855e1bfc37487110ee21acc0b7823d16fd02a60018551012a008404b81c309d24394211803b028e02640aa8089022202a438886950cee2b9c07e8b0081530534060849b17062d7c0548b0c81832d9c5ab8b030153060c573867e8133000c010803b028e18243ba8b6b09362e6a04bc0210562009204ac047000500ee01d804789e2432a01dc15702b606ac01d81c309d212242a480471e56095c0a386ef0e2e1c143ba823d0281011e11a823b0c12097438b403b856202a2010c0030076011c04b802104a2025c21180951c5a18240ac803105e2408204ac1470dde1b548198c6880bf304c5f54021800600ec02380970846051c0af812500421bbc21286d48043000c5ef803b008e025c1288095044e051c0098e2d013e017c06086b3018a00845c78b9116f62cd45b48b1d066a068408f80ed0cb100860108003002611d40d68181036202645998b851636131c07683350c9103165768af515e62b945778aeb15c6047c19a80ed0339030606280c1029b2bcc24d8aea818b2e3c24d8b688183008404c849509362d9c5b98b3116322de40c0819b066a03b428885131e7902660108bbb17062cf45b88b250342047c0c080ed00da1ad40ba864d0c1e0c147ae80c4812f2f7c1574095808e051c01d842304a21b6435f81c71ef2057a023c03b0006011c2e48bdf055e025415782510e2e1a8c304814b00b102560a68153047243fc1288716808f000c236803b047612a4256850d17be011c0a986090ef6180435c4047800600ec12c846d095214345ef858304ae108c02386091f2231fc11c405988160164574817f15dd01660c0818316b5011e37786d50ef61ae40d88b7b15de060c212403b8006004c04b80950132197437787790e2e08dc04f870502ba08f459c8b7f15e22ea45c68b2102e205bc0b98059066a0a04076806d008e174c7a983031eba00ec06040f982ba08f424d8b6c8133000c04a80f91c5a18247a58e2b03ea11b4256814b220208dc0ec809883eb3d2c20e8e2d078238ac2c780130a2213a429b8341088a10ec11b86fa834f13a429840f98006025407c415d970622fc59e40f98b1e38ac7a586091c5a089c009910103b202640a585c90a2213a429b844501f2120c0ae856906d505761958415083202346c58b0515fe08a458540f98aa2357a04cc55102be051c2518d5e812b0254009809909d21824715851108da054c25640998b1e18240ac80310c4e0bc42474097846e2f7c019409580261de437780250e2e2f7c35c8095028e0534811877b046e06c4382823d02de38da04ac0250dde05742e48774804b001c05440099c2a126c73b40038006009407c876f0dde00c404a8775028e12cc3bd8097013200240aec71702ba08f411b870482bb05040ac820c81331dec04c82570b6e0aba04cc77b084602646b181388133108c36a82bd0cfa0574634826709321a6c0448077034d025e07c876f012a1dd4259877b028e027c3778157038206f40ad8717012e050412b8423220a37ac24d8dc8812f08f43828423220a34040fa8dc8812b027c07c867d0dde124404c82b702ae05440ad8dfd0a0602a411a87170e0a08f47758e871a2e316470b8de90502025404b42b781f2026479c877b056e08dc0c88705024a04c47c686d4856f1bbc35c82370e0a00cc38b823d036238dc73381591a1d026604c81511bfa186c158c251037600ca04cc031013e0ac43bd82b7095e12b42c18098856f054c0a681910d720abc2118251220a377c38b42b18b222fd428684a9095e151c0a88e310a6643dc1dd42af8066095a106c19118921ae20d3cbe317c22fac24d8d2b0992189430340f99c5a1824018830102b6056411083eb07d20bcc1788191022e023419280db1b16069c07c86df094e1b120d3c0db1976336423c910317d903e630a832501f1069639b873d09821c6207cccbd198e2fbc6548cda804b009400140af878e1d3a025cd430606) (ReplayFast.packedGroup 6 0x44c0a683f301721c1421186d5011201dc65883ab190202bc657414d818e34fc05c89730e0a108c044414b837a04e20a0c29d1a4104de14d83248153002c0098c510ede1dec25982ef0ee9025e0b790628017000c00590550575002e00483010016025c2b5800900160c0408b80db012e189c1ee8c26812f15dc802400ba012011405483010006002400580971e520eac5fa4097813e04541b89053011600c46c58137012e2fbc64b8cad11de3f1a04bc2df0e0e1b0c395866b0d12146404b413795fe2c045708b071622032c28c86988017022c05480310602000c2a780090016362c3048e2d0b1e17e40aa83c1074e0eac2a68bf5038a0dc40e181971b1e13cc15381a5026e05045878615162104de09b870682830b7c16c8cda801708842b585750b2e002c09881c2826f077c36586810d8a1b4c096c10320f102a615c8002812b060c0c08cb680130a1c04a90b50011025604a80a901e3094c63540c589ce1762054c009012a0bbc3bc87170ef617cc38280a9018a002400182b9001204b400140a980561d7404a85f30e0a31ac11d800300120bbc3bc877b06061cfc20880f1015204b639784c10c221dbc2508d8e81e31c5c3bd86b9038606c40b78d5701721a6c78d8e3e818b1ae40e181b102de38f205fc4f31df902a60bc830309e61cfa04ac77b0012000c15c872f09821dbc7fd8d8f0d72012c38b8083a0e631aa025c02504a200ca004c7750012000c15d801186ce00440e083df221610b42098111005d00461b383df1c7215f430240098ef612cc3b78013000b144430840038012000c10981d3093e001421180110e0a1dd435c80830ede12cc25b877b0e5e31442c8877902de02fc0f48125029238c439f804b1c4d020e0048003004f084c0e9818e803f36541148d3e8023084c30440038012108c00190530e09000e0048055000a000c013801f00221c5a02ac423026d007e00281470012108c04f8003004e096412b801f00221bbc0e6823d0282015433e8083012a126c68e80a71b5631ac08b40838012000c013813503ce1dbc25984b70ef61cbc606811701b62b6c34d40558dde156c004842304b2095c0028147013e000c013816102c6140c0928135026206ac3b786b908ca3f6c3ae854506e6063423f808301e100460a38010803f002412c8005028e000c0138775002308840b0816302623cac0e140058012414c24880090846000c013870500221bbc00f84af1f6e026401986b9055e1c5c11e80050ef205bc620800d00aa393c0308e4c813304c424f8063829e064200fc003004e002400886ef08461c1424881db09ee007c0be803d0262040438b82570322065c3b7823d037a139c279877b0ef2130404c806302e6418a04cc76f18ce30bc88a847918c9018e02a800d005a16e42d9812d1be601846fa401f813e1bbc382801f00661ae41578717047a14343bd81c30362358471b8e6f189e39c4688816b02ce0cd41408055001a35d2008c4230e0a084c0e98145093e12b40b181610d7211c40d5812516961de2004c003018a018c0048717042e0044129805c8023000c062806300121c5c10b80110077094c7d54011800603143ba80110d72018c0048717049e1c143bd84b30ede004c3bc846909f2349a008c063000603140048717042e009c0dd85b717be058c3bd876f028a12cc3ba400980c6000c06286d5001200442f981bd02961c12008c00900c600440a2850d095d004600180c50d72002428980630eea053423a8013002202a43bc81ab0be61c140b7803b031214a404c82cd05be395a0a6c003018a00243b791050272166c00180c50d72018c2f9870502de375424a90628153000c06286b900c611d40098779002206ac0a780a90012144c001818901320b347224099801a132c01686250b81004600180c50eea004c3bc8469001213a403185f30e0a05bc06084f709a5002612c80630006031400f80270ef6004435c81c3036202643ba84b30ede004c3bc851109f23a0473b8e431aca315c0048335050205bc0b4816d00aa00346ba87051a2a08142df4099828a17248794011800603143bd806304b202643b784b30eea051425784f705f21de436a85f30e0a07240a690631e8a08ec114867d1f1a077c6358105015a004408b80611a79053600180c500c617cc0a68704813302645ef414d8daa09747c681ab024a06420a5cd830321047e790869a80c7000c06286d50dde19f403185050d35018e08f8499022e104c04f8063215d047e0638003018a1bbc04f802704b2009424c826704d6058c0a38491023e39147348c5d033606046df411f8006009c0b28125018a047c68c8d3b17f9047e36a867d038e028c0f040c586020314022814d023e027c04481111c5a052c32f805f059a19ac1f583e90ce6362c0818c848297009c0a580a3015a33aa0a6c045013e03141808027023e19a435f808902221a1c03b814b98ee32120a0cd710936354a062c0c5023f047406d90090119047618085fa81f30b346a340c58602044406290091b1503b61ee9034818b38b404480c500be25cc16680ed07c619aa076c0ed059a03e41f1870681f303f45ee8ca300aa003410d80610922126c0a38c9c818b022432f868101da031434285f3094e1a0a076cc3f0446027c61640c5844e011404f8257018a08a407640c597c6327c0628c7881db)) (q (ReplayFast.packedGroup 6 0x5940dc806719ea09c403b89a507b619aa138c6890d2a0a7417e857d1a41092603b8cf483eb0a7422f86ba83730594001800b097e002433a8cf500e201dc06d869282cb000c00584b9098a12fc0ed800902ca023406d8d8b036a06e4335867708da0ae40ef84ad038e051433241b980260f341e987470e3a1a343a4874308da3b540158d8f0e621d04355803f037106d633a83cd0e890596001800b097e076c033808902ca19d41e9816b814a1d7a0b2c3c12122103c1d48dd8821f10547fc406783b6002424c400b83b60024001867b0016019c1e987650137173c05240678012003c03880db03e9003e67a8002801719ec7e1874a8013000c0058067001e03dc04d867b0012043c39584bd07aa1dcc2368fdf050a0a7c61d874a80130024033809b0eb619ec005800f01ee000c3b684c302ca1caa0b4c4130bcd05962d88f130e95026e0058067001e03dc0048003097e131425c809b0cea1c940b285b10e8905967e180028137043c33587270e3e11b47ef8285053e026c38e410f89de04dc14d83610bde0caa07bc0030da612fc26284b90d9a1b0c76a86ce801f019c005800901ee000c0b4800f0da61b2436284bf098a12e436686c30d9e004c23686d11b1e0c0c34e8165021e022434081b5007e362c5f641658d7e06c40b2400f82d205ac088841304e2019c007824884cf000c3ad84bf0ea909260ef81c5039208e404e41a580061cf425f8736801f000c033816b001203dc00781a504921c2439e84b90e7211b46c78d5b0d510926009800306061c4c3bb84b90ee2098c23681b11b1e1ad20d2c0030e1a1d6c25c875708da363c6ad86ac801f004c0d2816902d60444209800300ce09243bb800f0972077c3b881c7028a1baa124c00300ce092467a83cd07aa1d2c0a0872a8493000c033800b01ee157425c824904c61c442368d8f03861a8c7358e3d044a05bc2f986f08493145c106cfaf03bd0696033816b001203dc334867b0ce219b433c830303be098c2a0851709a105ae0b4810f02d60694005808900ce000c6c581b503ea131433580770d1107d633d80770d3106d620783e506b906960058169021e02240048013000e323c6618cd3034a09ac11b8ccf045206b637c86f506061c020d2cbe519a6330c0098ccb17be060435a86ad02f30c0c354416b801605a4087808900ce00240b5867b0eb61a6403b8007191e02e4801809c82d705a4087800901ee000c25f86750d261d5403b81df1e62071411c86fc82d303dc001817902d612fc33a875f02d21cda0b5c067022e05ac001867b0eca0f4c77986ed033b085c7084179822e05ac0bac4f11cfd05ae089906f00ce000c08b80f7006605ac3b284bf098a12e43af87210ec205b615c8f7c82d705ac33d866d069e02a421f416987a641e2033c067022641bc0b4416b87a602a421e416980ce05a408b416584c61afa033c0670222104c0058c11215d019e079800b04b216dc0878139011207040b48227047208dc2a5826702ca00c41b380671b160f946ee406799aa32e46658cc300ce06d20b4c5b7007700cc10b803a81e7154427480f30b6e05ac0b4803282d7167411b826b1e0614da0b4c4e90aa2167429584430892127421440f39ba6044206cc6690e1a1c2c04dc3cd15bd002e00581170222104c079809b0012002c08881170826038404380f307ea01c406c800302d212d40b587410e621d1c270874902363644355416b8012002c08b81110826038403880f307ea000c0b586710cda0dd47df416b879a0ad2079c0090016045c088841301c201c4043800301e605a425f867b0eb63e7c3a541698cea1d547cf874482cf000c38784bf0e2903ce004800b0222045c20980e1010e01c400180f30cd21c347cf870a81e7002400581170222104c0708071010e03640098101038603dc001816b01e605a40b384ef0cf63c1426283610cd505ae3a58d5b0d5505a607981670cf619e4338866d036205bc1818e3c82cf0f346ad813b827e1592079c661190e3e7206cc42300061bdc3338f9f0df1027600186fd097e1c0a005c05503a6015481c8211001615d409d809c8017015487c80d90226021c0a6800b00e208442aa80090006337c079859f040e05140b08163896a12fc3b941618cea1d543af8db70e89053687d805481b3015481c821101b204ee1358f9481b3168404e403d80061adc25f86b080170364089840f0115002680a802b0225001e13380068007000c004800b0ece00f43ae813b029a4054089414d8cfa0df43a783c7015e036c0a680ff0d3502be1be80af0115053606d8caf00f21a6a09dc3a707561012057c40d01bd02a620e852a807b002c057869b0cfa00243b3814d0152054401e803321f201c4043813a82a31d9c33e8117200a036c20b8071027736dc3a740a9801602bc34d849900160024057814d0e0a1b5434d87670cfa045c054813b035606ec35c816f16963614882874f082e0704010877b0e7e0dbc181834f1cb504ee00580af0d3600240a687050daa07240a8807d03220384092813a82a3002c0578009022e0534019859504a6001c13b40a9801602a20a6d06f0d3502be00580af015302a43bc40af801619f4004876701fe031c089814d00060c0c39f80af1a6a0544211870502de1ae40aec4f3183d0546063867d0daa022403b8c84815f19f43b380ff018e) (ReplayFast.packedGroup 6 0x3420b1c0011a46099c0fa8423013a000c0b584bf007a1a6405c867b001201840b380fd19ee097c109823d0dd900f6000816b000612fc691826703ea007c00482ff01b6037c2ec8c1f010e10643bb803d02c63e240d2416b8002348c13381f50012000c0b5869301b601c40438163036a2c9a0b5c00300021db433a81f504e20a9c038806102ce03f4131816b0a320f4c7ac42a784e2000c00081f5084602743b68d2304ce131439286751e6203fc3af840f18e23482138c0030002348c133867502c606d46f841f58002002c00186d3097e1b320bcc0db0d320b2c5f1416380061d2c25f8744803f000c00f876d09721da200fc1630005000600480030002036c057801f02f21d6400984e10eaa12d43ab4179800200240fa80df0826007c15880db010e01c462887491b6e19e200fc001001207d406f84190826108c06d8087015e01c400182710592007c19881790e1a1c243858f890e1d05e60bc82a702de0c0c6c88d950cea041c3af4179856e1cca00fc271000200240fa80df0832000c0bc801f04da1aa200fc0db00e202bc04380df08260a9c06d80af0846021c06f841905920c0c06f841301b6021c172866f0e86041c00f825e85cb021c038837507120e340da83cd11da0f142ef417984da05e2164c6f70cce1be437a86fd079a4142138c001001207d406f841301b6021c21180af00e209c437b86670df236dc37d4271800200240fa80df0202104c06d8087015e01c413886ad0cc21abc6db86aa84e3000400481f501be106420980db010e02bc0388003054e09c415bc66d0e6236dc39a42a78e82371c3a8427182de0024181800103ea036c17f84d708c612240f38e4683eb002424c80019a4600020b8c2131e59018687c805480bf1c4c386870900ce1bc2000c0090002017c0308c5102e209b4211817906621c4c38687090e1e3644378417986621a8a0b8c0090002017c0308c51084609b413881790d521ad4356866102e21a820bcc179054e07d20bcc7330dea19b40bc80b901fa34d2153c03f00ae0a9c33c870101fa02e460140578ce2015c07e8c1a854f00fc6c883030cce03f461142718d1e1a14349868b0d2e364433f426d89da307a0fac7550dfa19d43b58171817203f41818d3e80cf05bc09b406180be0004005800900060224366800f096a1384367405f8002002c004801300be0224007405f80be13a400980010012108c080806700c2197c342868b0d2e19fc0b783031b2a05c4348810709aa1a1c27b8e0300a905c6080867f00261a5c211868502de13a40fa80310d122e1416f82d9062d0186211800902e21aa435a86610d420c0c05c8d3f01fe01843574171884600240b88179007e09b433387010606308c07f80610df509b600480b902de300c33c80ff00c20ac20bcc6f502de1cea0b8c423026e1bd433680b91a6a03fc0308734826f00fc6238c09060602e43804067884619c434787330d5a00fc02b8c1b01fe1d44030c59d081e337a02fc0130002002c004808b001e108c080805f0d1e1ab402b8be280bf002400580010116003c211805f0cbe1a1434586970cfe0c0c0b78cc51b2a02846868e470426027a02fc42300122f8c0b28271009a1d2439d87010d6a01e401f80b917b50136211804d02f1003e36486810d8a1b4418181648003002c00480030aba0fd427580010cc61a0404486cb07a606e400786cd021e0fb400cc363026d003e1fa800b0d96000c26186c308b21b1c6c58dc6800313ac1fa8003001e0ca41928577082a14bc15b829b000206d425a850d05690006007832507ea13ac1948415056e0a6c045830d0a26002400180190ce21a3c3a887410eaa03fc03c81b902ca12d46568bdd05ca0bc402d805f160200040304019864a0a6c15e84eb06521054045828508460fd418680090a26019c0dc8be302ca0b9402f8335050209b43158f6f0c6a18ec18580190ce61d0c1ab8079054d0066004800315be19bc37b87451e6603fc7ac80b902e212d4210801918050ade04582850012000c2ae8dd907da06e4347806795be1a32007c00307ea0d8c0338dd90682003c3358f590d11003e00183f506c6019c6ec83410012157425e84c3001e1a4c7ac8674801f13ac1fa810f01160fb40dc800f0d2906e64d28bf080cf000c39084bd09861d843af800f826a408a005c00b03b60024001806706fa003c063808902ca06e413884eb021e116433a84c30cd506e600780770006002c03381db018e02240048165037233d2158c0030ec6004c270875f096a1d820dcc37d000606e413883d3014a1d4415883030e690ac600182b102d612d43b184e10ec10ac60099091081e1d8a138c0030ce219b4181867900260ac20b2c97302ca34fc0678c1483731054848400f80ce076c0048003001e1264044865f07a60294348400f8016002400181b9001e036c7788fc9024a408c34a41b9801600240dc80db001f01c400741b980061a4c7e28ef10cfe0494097406783b60234138800901b6362c0018067036a077c0e481c71f4606e215ac677079a1d1a158c67509c212d433b42a7995a325c0658bee84e3002400581db011a036c6c584e903be150c0e481c703c604942478285071a06e637b85f30dc1019e001800900cd05964b98c948017002400181650016019e0ed808d01b6362c67a400b8012000c00584c50972))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1446d44dd8afa137204ac095059116960cd85a48c57107477d433f99a2151c19f462580ee0182310c62707822c9a30cc3c71be1185605c85de8c1f0f74184443586ea02e47938389086a3cc2294cebb078214a2305c85f00ee1f3a303c1071e4a409421e417b82f616222e3c5c7123517fe216840a8bf70cd42b145f58576326a2f8c0b901a10cae19587f901021eba2f7c37b0919116e088845a8bdb13142b345eb8bd6212403c807712a917ae402879101021eda2f2c3d30879177e11e8d028bb73d6c85d431d85160d2c1e1838f0882033c18e45d380ee397c68f45cd839230da2e4ccb321da33ea2e3c5c710b601ec3c045c7810201dc3e445c182062fa22b8c571143a227407e88148b7b1e142dcc85f020e21c22dac3cf121116ce1a9834d14f1036616280d88957013480340ef81de379213bc43104ed00b623884aa801b003401643a987b60ea2035c0ef00d5168e2aa90e68b3f31ec74c459b8b3a3e822ccc4f31c39162e12b8f388ae315c407f810710cd15c63c787d88a53158c29c853d08f6077c1428071073d13fe1e284fe8a4f12d453244ff86ea2b7c2de83f682cf10ec1a08166835f06bc27f851c8a0f13b4689450386a6146c816843a84df154413744d58a1a380a265c4171a4113260a2851088c3104c23044c785720dec1db44c389e615fa25ec5511879129625b84651925115e1b6845681a302040684443825216ea0d2c443034a2fe2086d05711ad01d608688bd00ea3f4445841e183920782086c07511621e6410d856b0ade166446d907707ba235a03ac799021a01d4466410d821a22f411085fd006a231c46d823d1e49043610a810c894703f479844a187ce15c224fc253042112761bd8e2889370d3c2904497885e18f224acff508f9120e8408a43051a29d222fc5270a4a15fa22cc07700f62182227c3011f36095a222c5a10b32089214dc29b0c15110e0d28cfd030a3422214c93912620a4449944218a16380a205c2570b11100e61483131b5d100610a8f2c87cb167422943618a1616442c342f385e62b341b084c3097a2b2a1b0cacd15a611d45668ad486bb139c0cb435b869e146a0dfc59f09da06fc29b43578a9207ba19ac75104ef09dc30843319d1a392c1148d6e865f04c40f24277866214341978001066a1d42108c1d3207208447ca8276866b15643718335085a31ac38f82b907be0cde1de83b7040a186219ac3350822103c27b851b069a29c41e48566866b13dc6b9842d0b26115c1e085668663155c3ab432f827e2ab2195c32b110e01dc4a6432b80f201ec420432390261ffa0c0c18118aa30d40bf8c4a8617346c66a80a3173d062e0e481291ba205bc0c580cd03c10c261bd8cd085330a6464c42fb81fa06c46cc8d9b099e364a0c1c4f3048506060c08e410306379a0c0c1850302376a17cc52903850bce6d186391b5a29ba172c1d503dd06de0cd81b681d703ac2e642cb894a15320dbc17f036d0b260008bf2856f14d47d885ec8563403c02fd0d92026017a153c7870f160f143c8427d81163cb2138c3cd07a62a4a133ca1b078a282a10ec27d191907d61d3854c834b06940c1817f17f506965fb818119fd05e647690fc82d705ac0bc883100f620aa0bcc07700f222ca0b5c79d0efa02043c9416788320c8a0b2c27d1945058e30a8cda829b053466e831317dd053618a830f17d904de0a58196821f113c1b540f78b2e41ea06dc9371e2e273206cc2c71a9103560408f6a815f11a46dd406182063cc202fc3cf0e85015e0a3815e809b021c849401f824a0792007c325050a0e3a005c0130eb1002601f808101ad000e0de8bde8003000c004800b0002007c009800f009a015c36486d30da202bc25c80db0d9e1a042368be31b1e05bc34e4057801e007c00080090006015c057810f0eb6131425c871f0eae33b47f482ff053a022a02bc01f02020134113800f00260004004800301b601840bc84b901aa04d4605857d09de07bc2a584030d1e1ab43868733007e015a026c00f009a108c69186f8809b003c0058d230d91003e00483ef009a173c007404d809a007c00980010012000c21187030e02131425c86f30dfe04d476a8ced1fd21bd417f829d06061a140458164809b0fbc00f801300020024001822700be036c007810100c201340bc81c3007a131425c80d5026a3fa414e87190d4e37dc344400f8012036c00f80130002002c07b800e809b002402f80db003e004c0808061026a079402686970cfe1a1c6998682809b017c0308227003e002408080030002004c0bc81350972035460581e504ae11b4820828509de0fbc5f1816515ba0364026823d0dd5035606d86950ee23554359405f8002002c004800300e2017c06a86d30d32037c04384130e96371c3b240d580be007c00580090006131425c80d50116023417f80df0826043c676848f0e8e204c817410f826a007a06ac0d50d021b3c36182ff1f59035604386890d2a04d404ec29d1fd1017e0388227003e004c0008003018e02e4044808b020200f404e84b91e62035402f866d007e198202fc03d07de004c0b380ff021e053402f410f82021acc357846d18e2410204ec6b7059604dc39e403d89de043a00fc0010006007c0fa8423013a348c133816b097e19ec01e86990172058c03881670e2a015410e81d3028a094c103416781fa) (ReplayFast.packedGroup 6 0x15d4279858711ca08ec81881b102de38fc11884fb09fa18b40c4435194de29b46fc812514020d444c9844f0d7a0a142af84df127e149c2ccc38503bd149e1ba86290711137e1ba84df0b4a164c2934351839a08f432888e5045b13cc0cb401f8e0e007c2b18567027e3b7200fc33d017608a4392837506a20ddc2cc857509e6007c27b85870b0a08ec20e822d07ed1a160c482950c5908b627b8ebb0d0a133c116853d0ac51a163088ee2803f40c445888e1003e37e22ccc5991d761844158459986ee13dc818851d035616643688fe311610dde1bb85bb8506158a2ccc4f70a3a06ac2aa8ebb0b3237e40928cab1ad618ba2ccc32f11c10d4679f830d131e1b6c35e829506a213dc27d84fd06ee2424037857509e6161c2c288bd047610740d8816f031209843168f2686ef3ae41c28eba80df15546b5806f1d750d46818851d0b3222f219ec2290176273c4ea89d71382274c25f833d09e6231c1a89030867b12fc4e0833d06a313dc1bb433d9bf20494818851d1efe231a114c0bb04520d445278a51067a292c28784bf0b763b0419a45bb9b021a4219ec55706790d4605d84e506a217641794493932212fc4c943fb93fe12fc5004351817608a427283fb09260d4427f8edd0acd13fe1588eba87f71bcc1fd8c4d0b760a140928d4f14de2804227861114b613fc314c12500e2169449f81290cd2434c47245a583a607ba2afc375038a072449f84df0b2607bc293ca5b00e213fe6db87ee89bf1614648841d07f221ea227c4f72062147447281ab19550fee27283fb089e3cfc249c5d914d1113e2ec898c87f70dd423283fb039a3e621fdc9930aae36044c483f18b2617fa1bbc6851d7508a6114829314b900b60a2802c852713942ec422994c2298c314855704520a4c2b0422994c6155c27b80bd9b02158428d8a5307820d042088604817702f41808719017a02ec2c88377147228f46288a41045228fc2278f38845327244f983030fc20fc42168a3b020e389c12f822907f50fc67b48fe086ef02f405d83770d2e1c7a1bbca4906ea0ddc5fa82ef083a3bec52f437794920dd452e8c5114be11a41bb862b1fc10dde1818f8e817b02f438c422b839a15642a240bd817602f45248a3914a2427c1158a4d0d7a12d452590b5148e0f14156422b8a16184452383c517ce0bbc52540bd817a02ec39283770e3a08ac1f8855f0e5d0fc65fa841d14da13fc85a8a5684570dd41f884df14da29a4233830309ae3d1477a822b0926151226fc55f0a4d0fc6148904f189a29921bbcc5101750a4e744829286b33604149c61114a502f605d89cf13ae272c4e48291017a274c1818adf0d323d1205ec9cb1392142c3428ade81770fc405d8a2b14520dd4716860907821f7c1108c8b126102ee1f88725017628e484f8e2d0c120f04110838f0fc601ec49a40bb8e4a137c1f8869d0d3e1a5c52180bb060227ca05dc6970e360c0c7a28e5d09ee13ec0b983fb1fc202ec05e841d07ee0ddc3088a3b0c960d6414981b30b52169234fc72509be0fc45208a3320f91a764e989cf1392272c4ea830305220c5c82743f18e32137c1f88a39148228f41818f4509ee290c51e8a45097e28e452083030c220da451d834f1dbd18e605d80bd1ea50fc626f869d0e4a0fc45278a6b14de157e233830306ea0a441c386bd1dea39742af8fba87e3137c392829107e2294460e8a4c87e3137c392829107e218e41818317862e3d121f8c2910d7a0fc453643178a2a0c5a34ec9d3139e27544eb84bf209d1a6627b86848d231844523448d8a1e11c4793841d09190fc61f88d0a8d0f02e401f8c048d0b18444ee44df89be15f42ec868509be1a1c5148a2b06ea15dc5178a31146a38bc092868d1262189c1e08c8b0fbd1a3611081f1209a3c22343c71d0d0a1a34148868720fa293a343c68d05221a1c34286970d1b1a143468a488d0f3acc525465da062411c1fb44df85de1a142c7865d0d0e28ac51a8a2911aa28c41ba84df13e23c741e08a2f14520e240388e2f024a04a411181f11261137e51784b3206238bc27b81250252137c34c89308d0f0bbc34386910d2e1c7234cc22121b91a5e148907c8d2708842b74691947a1a361ba90531c5a24e41e0868b99161f9a32ec54f0cb91a1617782f30d160bbc150868705e61c9434282911ca61a046bc868d04523ac42c184df08c611ea346c9d713a2155c6c0842d13991a2e51b8d6d14611a1e5248a39149e292c84f8eb28d0b29146b68a3e8d070a4475946819da23b1c1f98d788cff0a446264679948a4284531466d9f8a236a334cf371489198628785848cbf2fd44e8465d89ce15fa246c4d90aea161212cc25904c603f42de848d10d91966275861e8cab16847ba41a5883a13dc78540ab8aa6103c2f3405980b230cc05581a48c9f13c4689464d826a37ea324c07b1ed5190e2768cde8c83296c2608ac881b303645ea90ef1db118f652f865111b9036667780d917850e8e20b83a2819718f406680cb195918f616480c9184918ee05c81208c732b3c5688f4d15ad18de41d88470982210a317c62f21b510de2778cec80cb10dc0324403880636f231ac9bf144e08f44f74631847a2172021c015019a010a1acc34f0a3e13dc7168fe10782107403f432d93fe21e40818a5881d70e5c0484065865a019407583588c3f154c30f462f8792)) (q (ReplayFast.packedGroup 6 0x262a0b3d05300e9038603a854f0176006c2758591192202fc37980e10d86039c35340d38392034a070c9f9127203847d2898a81c3072411e8c510c7901d638e80bb003601d407083c50e5d03861fa872080eb01d400d80e1149229445f38a4b0a1a380c779898681c3059c00d8075037a1bcc10481e1003601d40de86f302ce08241ba81f701c220bc073883a8413164424f803281c303841fc850b083a0a520f0ca6311ca24fc334812903c107de6dc8b2682cf02ec00d81bd09d6164464881671492236449a812920e21f8a0b3c0bb003601d42c884eb037a1bcc6488167042a298a0b3c1f707ea13ac56f828517ce3bcc1048167083a2fd4295898c8413295426a898883ef16442758c9112720dd434540e181c202a605483f881c30fe420e8be717ea26345328467045501d638e801b017601d405a81bd03ee0ac40708a4914a227d4523820910dd03861ba823101c2280442f819b07f103861308a5b10f610d433480e1127d09861ba8be704c20c14183841d1d464234070883a860f2fd414a88df14ca13dc04b43058a160a5420e8ea309c221d214ac5910b0909864388a55202e0fe2118c59111ba21cc05c8f27083a2fd452e858509ee142c6948a5e83ef06f405a80bb003613ac2c88c9103ee2924528893511b2291c09483c51de107de05d801b09d616446488075037a02d40fb89630c5e039c114ce8914a507de39284eb0b2232440fb8215927e039c47241f795be0a145f381f7211a19b20fbc4eb0b22324449b893b202e059a0dec01b017606f40fb4209820610f420e8be717ea292a070c59109d632440708a0110f6296c7098adf06820a1419240e18b2213ac64880e110be02e4793819b883a2fd45f389fa81c30dd4275859119222b7c1428be7064a0d0407083f91c2610745fa8a5481c321c443a9017087502d600d83f50175007e2088365003d01d605d801b09d616444e789d7138201d446380e113ba27347e280b5122d038605d801b06ca104400f89cb06ea13ac81f8386817b0f3468f4075939601d44ee89cd017a423448b40bd89d6164405acc9110ae040c21e841d17ce197a03ac5910822190c48b8fc30f8d007e1e086048037006c180801e80cb0eb4104401f8036163c2a780bb003e28e44e48a3d13e6414c499807510da02fc46b8129084a019203ac58f017243c4032cf9b1309007e00d858f0176007c7168609078201948298075149e24f4310807b0fd901d6829860900ea02d449a821b130e415c3f140b58a9e163c71683c10c1202d405f80bd124a188403d87ce817b2b7c23c8f8d1162180410d823d121102d61ba86091c5a0f0456f84791f1a18dc1a8821b121101d62c78a491272188403d87e680cb272c1ba8221122e322c3e3401f803602ec19e801f00ca01d45248a4f13ea24d446c812920623ef427b8a4d09ca08a203ac07514c2238c05e893c80eb01d405a88cd124a02f60948494816b3fcc2c783751162189c1e08c8b0f3101d64fc88dd127240c40e484f71c5608ec070863c80cb007c2a7858f017e019449a8eff10dd01962c7854f017e007c03289ff127a21e403a87ec80cb007c2c78375061a02f405c837507f2107405a8fe11e9613dc11d851b0a3a3334118819b124a1b04032825e817b153c05f883b0c4e0f04645878480eb03f42f8401f852a007c5248a4f13ea236403a8987047a180203ac1b10b1e074c10a807510de40c427b8e2b0476098407e87e280eb32440f484e5024a37e4526401f8b1e0c1c00f89ff11c601d44c8823d1a6629ac2728c9119e221e203ac58f0b860f0410a8375071201c4796401f817a0dd41a880bd00ea163c0e6882f10be40c400f84f710ee038627284da80eb02f40e6858f083232442728075119a007c4fe4075847a18044708df9024a01d407040bd86ea163c05e80b907f210747f08f4b09ee08ec28e822f0462150423e817f060a22f205ec58f06ea0c142a7858f06ea0c344bd80bd0db6212c81881b10cba324427b833909ca38ac7f0898f047610740b786bd09fa38fc3428f26860f29844fc8ff311b90a560ed854f0b1e05f42798d6b060e27d414a8a47065e0d562e08986860f0dd4183435181720fe481d8d02867b272c4ea89c106ea0cf448b835100f61f1a1a8c4a7071225d41e09034867b0dd41838ff3118d0c1e2c781310d190c162e1904d0801006e38e8001003501be4e784bf13a9006e00d872e803f42242e88650803702ec00f801b00de1cac18289351e7e261c0ce8d9f11b10c1618280f109fd0c1679f89091e261eea037c6f30e5601bc38f40b789ee4222037c595093e00cc2aa859509e602fc6b580b700de022c87c40b786ea07342ac822b016e36042338a5510e2295c05c848c852b236449a829510dd02f645e80bf1095006e00f80bb1492273c5318a6106ea1c8c19e8a5f017a14e42ac898b0a56380c216841d09ee294c79383f70a36147426983c517920d541838305033605cc56f801b0c7102f605e84f706b10cf679f898b1c0613dc28780bd0aae297214ac555017d007e00f871c845311f423184d8803f02ec114801f1492293c52889f5149a12fc79f898706ee1af46fc8935050a049414a88d91dda0d04192429583a615542798d6b03de30ac523401f800202ec114833d0e4a0c3400f872d14de280453686bd1bf20a54092844f06a2) (ReplayFast.packedGroup 6 0x6cc5004065801201940cf83e70782085411f87e501fa097c11d85f3056626242828936842b00240cf83e701be08520cfc2ad045e01941e0801f01ea1fb4082ca5914de3c842b282490ace08ec2ac893d05e6386c4c840f5844e3aec39687ef14b603f47098f331e420414131834901ea067c21185d5127e188c282824c855b0f04007422f845e007c52980df10e629841e0830f0505019600483dd00c908fe0818c30842b0f0443885bd186106ce1e08eba80cb0f0418a83c1003e003c004837b00ca085411f82ad060a0bcc0a281b314de296c187c3111f5106ce25f824114b206cc49e4305801e159c3f780fd1b510ab606f83c1003e0c3c156423f81be003c004837b14c6294c14182f31de6262c0a2823f0367168c790823b0091003e06f800f10e50196182821b003e0c141e080df03660194109823f1d1e176c1208e490fdd0c4628c8e12848312fc12487ec847f298c43987e7049224e20d9c28306220c4c06f8283001e159c3968a6f0fde296c07e8f21087a3ea47098241047e06cc1a485d70426191c49f8625084d0c564fc831393fe3aec500431193aa3aec4eb430580120f7406f83c1003e0c141878a631de6262a187c4931de60982182c01f055b037c1e0856704c3280452d887b04c23c8214ac03102bd0a0e2b38a6284c3275c500823d1325085606f801f0231037e10a9003042a037c78e80df045f0f740044229845208bc188830f18b508be748831518bd08a66308e9f06263a4a06fc00906f6002420b80df0012085411484170aa616542bf84e5045e0e6c14280010e4a1af4394423184a60aba117c009042a08a48498553010e0e5c1178f07064908be295809f045d08a6004909300e2021c114872f19ea1b0a117c595077e17e40ec81f484570a141d14229882e0f0424e42158012007c2554209897e1fb41e98a5883c307841e987ed0a521ea20f0ca590a5224da0b3cd5b11c901be49f906b11c9006e00d893e80cb01bc4eb4029810e05c200fcc110011006e09488e48013006c8018008801f21ec75d887880131c74383800f1f6600240f0800f003e125c00d906f00523d540818208805324dc5238f6d164d002600f81e1001e019410a80091a46059a004ca53145e24e443981030052002446e40298052443210ad01502ce4054529893920b229220f0d053001f007c00d81e1001e258c8258a5b20de21ec6d88ef91e41003e0f0801f0036085452d893f045241bc43d86691c260d0400742298cf20e3c56f8669202a294210ac01b00ca007c392906f042905ee21e841d02f508567798be7017a10740fb8ea3109642e443a41f7931242e452a40bd8b222fd47b9898c8053348c20d401f803e01941f08f28803f0194392801f017a1fba00fc01b00ca07dc0f08591042a21ec49f8029003e174a014c1f7005108567e183cd085a3dcc80c41f78826078485740bda16a353c3f440298e4a02f433c887b00f20e341b983750052294205ec3cd055a1594148853b017a21aa0dec1071ea9064e60b81659df2077a05ac0771d710196032871c80eb159c1e081bc80cb006c03a8065032627dc05a885f0b1e1f3c1e380ff20a6249482b843d12f610747b94065816a07840c9807503ee163c00d8119012208240b287a90102129c3dd81d704aa3dcc313821b00c9059607e8079042a059483b83c71b6e3ccc68f8935083a0dcc199416581fa24dc25389890436059210ac2a1194e41fc83b8428841320ec43890770f0907de3f381e11272064c83b8a5283270a1c03a412d81fa38d205ac0b50259059e0b38a2d126241dc3ef416782ce07dc83b819283ef1a5c49a41e18846006a0c9c6970fc5059e34b8a46825b41bc00d40b5803602d403a40bb85221f7a05ac58f085a3dcc851407580ea078405d801b016a0ac4211893f0cd22c9c24b8a50816b02ec00d80b51dba3bcc2f98990816b02d405d84fe816b27e453181e110e602ec5298f7b1272040c1148a611de6356c05a898a80eb02ec0f0812d00ea078405d812d02ce29bc51b887b14b60d3c1588e1282cf13fc2418edd055904b6114812c81771c1c05d842d0c221cbc27b859300363dcc392872b082212fc81883771e7e242445e8555098502ee38380bb00560784308819314de298c33c81670a1e3acc5344193837a15f42c9802b0c2213dc635823b003610b47b9819303ee28d45278d4f14ce19848308a6a83ef164c2168f73097e3cfc36e419394c221cc4c5825d0c0206ac46e8eaf032624e205dc1e10b26006c2168f73078207dc4fc8a0107f602ea0fbcc6b047607dc43d8c170fdd07de1e08c6b047607dc75d813a83ef21cc60b87e683c342cc00d41bd885a164c22b412d94c227e45298873025a28ba0b3ca5114de28dc33c8a6d06060c5c35e40e183623ea2069c4f31e2903460d8832f11b502ee2b085390ab2342c4c1401b9a46006a03ac9f114020fec03a89f6816b0cbc46e407f80fe411c1ad407585220a0c6c0401b80ea0c0403a80bb003602d451e80d310da414c49980d1094e01dc3f040d389d6153c2c88c91017e24cc46b8f8b01a33e944c240b580ea006c7d2801b00ea038405a81670de6162c06889f510de0d5452340d186ea0344492885f039202e4117903b07f103461ba81bd01a602e42ef80b91312242408180d081a720ec43a80d3109506f649c8db9094e))) (q (q (ReplayFast.packedGroup 6 0x40a2068c13b01a2074c109814502c905c600087eb03c20f241ea846719261fc209dc13b216a034209dc3250626036e1e08333047e00241ea83cf0f79034606d813b02e20c4c0df831101a200220b8c0db0002304433d8de10ec904ee103800901b605c4608831101b604ea188c3c907aa200a0b8c1710011081e06d824106260ae41e081bf085a027c1de40db840e036c188861109ee00240008567000220040f090890fd50c4600082978aba0ac42b3420781b607a60048c1102e30c4c0b0c3cf07aa19ca06dc29703a6084c0a2820706223c442c1814503a6084c10580db05720edc1e080d102e207a40388d23024a422c0b0429780aa0a5c196433380023cfa196c311064b000418983179e7e300217ac2b906de0bd218ac3c106250c4600083110acd0c4e000856686230f0418881d3028a084c1038f110b06131a188c3c1047f0ae411f430f8002158a183c4170281091620b8244860b0ae486042b3883a0ab61ed84c6852f0f7c15c8c6b045e186a141c28309722282141c8a7096a228a13cc57701bd09c61ed835e84c30a7480f42598ab2155c4da424d8ab224420bdc27102f509261ba819e848b021c847424185720f6c11fc37b218108be2a590c0844f0f344444209807e082210dc2851f090856279861e81f303e44418bad05a22ef2108d0df173e0b3474c420980f20b220fbc135086d07861ea83c90ff906fe40b8a9707a6200a0d9c9490da20c0c4ae40978916123c2a38096833713a46f1406b819a01aa0c9c4ed068905ee40883c50ff905ce203857e82cf151c1d884a882cb14345fa83b5095d043e1e683c90f5104162be85770a6103d61ec82a50bdd036e2a383b30959034615c83df18d610b419b40bd882e423a05ac145048902a60a284710489025e2be839a80df11c4372405187b217ba00ec4eb1921003e0818bfe8013003c00480f70e5e006c00e824f0036007400782511e72014439280971a9e02a403740978036421c00e40518036014400e406f9a9e2632028c00f04a209e4004855300a23f5408781be803b1c9400d800f0b220074037842104a614ac0ce8211016a1a243798097085e24d40c58a4c812f14ac21788d8803b1c9400d800f0b221bcc037842104a614ac7018f39083a13dc0ce8097093e02e41fc8543046600746ae86d114ca04a484c401d8a7e1a9447088df02e636ec25a8c4d052e007423e4097801e006c0ce8e0309ee108405a882f012e21da05ac00f1c06094c2c880090aa6105c22f8f96815324ec7c588de80df003c4b3801a80cb0f04142801f80e20d7a00dc66b0036019400f8a0100de24fc03b819280df03f40ea9096803f019400d801f001e01bc4fb80ff07a610f42b2841d0aae156405e406f803e006c00780fd00de006c07e801f001e1644529816702f50196397801b003e003c03280b5015224944fb807707a633d205ac01b139e392449c40a981fa01be2c8825f0476353c79c858914aa10742f2406580ca006c00f800f00de27dc07f83d3033610f2037c00f0b22019400d801f01fa097c11d8d4f1e72162452a841d07a63cca032c01b018e007c08c800913f2059c07e80a91316084c1be89cf149202e469c401b801e007c00d806510be085443885910c0d01960328009001e16442838417016a059c1bd8dd900dd02d6004800f0b22141c0548ef311ca3e2c49f40a99de6298a032c009001e1644283841700ca0f040b3834306f601c403783d31a9e07dc06d40658012003c03290b30b22141c20b855306f603d405a906b127e2f9c05480d081eb2334835892481a316442838417016a41ac49b8917020e10f420e8306816b181c46d40a98b22114a032c00f0b2227e43038a528037007c0078009009a21ec4398215023216f400d8ef31095006e2b384b510ea084c2868bf5028a12bc1d58da6801f0024007856d0e561c94007800900ca03d405487ef127e01dc28281e31326067400d40a9897e3aec2b183c10a7214ec2ac847b050a0c9c05a80a9020a17cc25f81e1121102a605480d0816b24d405a87e2820b12fc0f0891681eb1cbc0078725001212fc75d85630a72156423e812520721eec60883d31311037e288858680cb1c9406f800910f63a3c60882150acd003e03280df001e03d42b7885f047e249410d87cf0a0a25ea07ac1b3001f0194716800f00ca037c00f822f01ea29bc52c87ed07a6041207ac0df00ca0024007801f045e089c11f80f50482082432085db02ca1fba120c37b04821fbc49f8a5b02cb01dc0b28f24848314a43d483d3126d08fe211800e845f089c08c8e8f0b7a08546e1422794c2059c11341e186f614a2007c00f1382037c0f089250c163c5a0f0c0650d26003c0d9c7cf13fe27e40048a01182227dc1e98eba801f0194716800e81a31eec7248908801f037c032801f0232003c5308a6f065a29643f6887907a63bcc6d389910ace084c120893c801f007c06f80650012003c1bd8167042a03444eb87ef04c203f46ad88e5065e06ca068c20907023cfc2b1853908f60a141cf832700e2078406887c70fca01843f140d187a609640688988842b21ec3c283d310e1059e5318f4f14a5003e00f80df044e003c75d82150fde098407e832f02cd089e4398283061e294a10acebb13ae1fbc0d9ce49127d059e75d8166833f02e477a4065801201944fc83dd13fe) (ReplayFast.packedGroup 6 0x15ba09dc2f302760abc51184a514090abe15784a5150e29fc83287f6873f0014608809900ae00d41aac64d0371095e12b8360855f27b44548abb0c2a26e2110c355150d06e63a787750e7e1dbc341877a83270a941d040678ef21a6c38286b90e7e019c3ae40578846015c109846680af026411082af037201542aa8057032605421c3c821156e2a7c2588b268327064c0024057813208840dc813100aa015c1ab81ee80af02641578221037209b4098821300aa15242008d8f08f2046402b81ab05f6289c5108a23140a2864512842109660c0c6de42fb88b210dc13142af877a06e2104c4a308b20e7c13141b98846348c24684db0426088404c805505f60abc25c8c5108c2022c0dc8459037210dc12f84c707ce13541c38630837308243ee416380120ac41f681b902c512e611082fb055e026426d821300aa12e426e83fb886e0fec31a825e89bf0fec18e42af80aa088404c837d055e0d5e0388488855f0884109809900aa136c08c809f028e0aba17dc2fb09be022c17d813506ae314a26fc13518a615242a3901f0426098415d900b072e430226ec869141e01e424142fb826a37ec02a84db0232088404c81c305f50abe157869b0e0a303c37744db8426136602a83f082c7224444c88a502c6416a26ac979136e23144d48d911379131e4cf8aa511e234cc4f044a991de2ca20fac40103e911e62c984a8801f003c3ee438780f20b2423c803f070d12e641487f7104a20143418820847b08f4465420991a621a45028209141d003e3d387f70f22003c40c44af895e2882258ca9f078e2b12257cab7114a27ac30a89b688b320643c884591e4112a612b80de85f71a6c33e87170d721de43bd851105f5128e42e8e9b10a5127e43489c714321084798448b90d21f7450c8a0f0c32287a241c48311a50fee24583fa892723a42498904893b23a4249c8f10d06240a1fdc60107f6097a246c2130442026402a82af18d60542245c48b086e1162245c25f1ab6232c11e88c489131a6c33e87050e2e128c3ae448390d228142108bfe88f3234c46587a7106e128c47e44598f9a08f43e143fb87f61e9a04cc099004e11620d0c1a30342389222fc09519690ece2c88658856b11cc37241b586ce442a04cc45901320c4c0e986e508c611e40928c11000211f433a83d30ebd026622c81d308be15540da814504160264238854d0766143c25841b586260ad46a781b488f3079422c443d820e10f2233c05508c310bc63685770815117e109845980aa08fa22bc50b0c21114e2878610889f13946b5443d81fa20d221bc10701fa227a1fcc50907f110a61cf8421020e227a213cb27071e0a4453e44218fba0e7c434437394da28dc1818a5086b30dcc1ac440182b606421fdc0fd106d0fe6238902683eb0dbc17b40f983ea03e21fbc821153e2adc6f888a487130aec06c434d87121e42053c0a7069a2c4a0f6c13518a615240f640bb8fc202ec3f3413b95062b4c481813b14410d2626082b1066e0d221f3c9d9140a26644748d33150905460a8875c877f2a64553834f14ed0ec6278819687470e8c1d88a9e877b139c60f43b785463fa21dac7fb154d0ec6145828f15050e8e146828f14ed0e7635c816f0e090d46774835083d707ac2a4854b09ba0e721cfc0ff01fa287a1c6c4b310510e2640c81030fb90e1e4ec8a7d094628121c0c0b31b510dde1e983c50cdd0dce4128aa3078e2b1a1acc8a9104a2a8c6f88aba86ab0a44553431d915a2a9c55f88290c322b220b8c2290e3101560b8805485b70c7456442d787e62f3216acdc1058e36d2053c5c9015a029c64141f583ea036207cc2d701f20b8416a82db1761058e60c83cb07aa22420a6c14d02c6336216bc0f906aa0b5c1678bd486ab2edc16e8ecc81f303e41aa82d105a62f5a1aacbd105b23b921a8ca6f146e0d3c52d434da1da2caa07ccecf1d920b7c5d940d981f2036210fc21f069a0b7c1688b98869b2e8c1698e94842308441a6433d8b3e0cf46108b9e853f0a7c1b4434d97463aa41638e9c86932244402833915310d161a58a86867b311415f8b98843f3aa45cf82d91d25069683381a5043d0ce61a98f58866f0a3c1c3853f08f50cb62f08560862b0f141894311824a10aa09bc4ed026e065211fc3330cca0ccc18983cd062208fc4be884d025a300211fc31307a60f5419983c1000230444c485630aae08fc4d6431186260f3419986e106260ccc1ea83d3082e0c44608814113110c46189833307aa0f4c60889ab131209046a789ac85cb1eb41e287b0852f03fc46842318f0611643e8401d8b220072117c135053508b6092822c840f1644283416582ca3d7c73e8a1a83d311b42fa405b84a208c2021c05b008507562d0846082e3165424f416590ca1e34083889a82770d3477640d189de122204cc13b01a20cbc15c8315045e43042a38099095904ee068815d0275054e147828d0fe104ee06887d70276002400081710acd04ee06887d703d20344197824081a30344013805501a204d467684ef0afa11b4820813b0bfa07c40b2815305450596013829d01160fc4802413b81a204d467684ef08da41042aa813b02ca0754172854d07220a8a0b2c13b01a204d467680270aea00040a985ff052d054e0008c111bb2159a09dc42301a2000409a8ced004e13bc811901d07e2054c1b785670782)) (q (ReplayFast.packedGroup 6 0x1403340d980f237ec00781310126000406c83df06ce0444216802e81b30c4c40087eb0ac631ac85b853d0aae08ec32880d90f963f0c4ef413583d2314a098c00f026204d40b18fe919da0a742be90ae82c704c40a88175026a003c0b1817304d612620b9c093042e04d4000855d0caa06040bc856682c7024c10b8dfb1f56165406f415d87b6025a09ac131026a054618983c1012d04d6098809302da01e4049825306260f04098809702a206ec00780930002085c0488b1f0269054604985a11f2d04d60b58cd682630c4c1e081311bb2374c09a41318126380c6fd81310aba024c189825302a20ac41e0800f0fb6085c7f6415181e2024a09ac36d03a904c60e08511028a085c6eb40938666024c09a8417001e00040988567078205447ec8eb882a3243c18385b4827716546894135864a04c60498dcd047d043e2ab85591359040679f88c081f311446d44093847e024c278819881b3043c4a940938626024c06c8001062d036611f90ad0065024e11f80932046070413081470529024e18983c1012e024c06c833313620f3c4c840d9801e024c18983c1012e37ec000837d01b23cfc4cb40d981f23cfc4dd8851118626444d380d9007e0c0c167831881f3211c45c81b304360142049c3130782025c6fd800118220df404980f9079e3cfc4c140f99e7e2652049c00101f20004080830304f604c47f482850c96024c18d88db007e21c2098cf3f135a0f3c4c641019e7e26841e7898681f33cfc4d783cf131d03667c28303134e141440640c38b3a05ca05bc24101e9026606c82f7001101e600080678ace35b419140638a1a409a02bc80f06061fda026c16f007319442e884d2804f0a9c1e98226801f108c007401d95320a4453f400fa0a6348c007801d03a60154109818f065e026401380010d7205443b782ef216a18443bc80b70ef5009e00e800f065e026402a869b0d721c1438b867d0eba0bbc08880fd017235343bc401d9a46026402a84d902a2026402a83570132015426c8151004e026400e84d900720154007858b00ad009e00e83470072003c04c805504823044004858b004d0076691800f0132015426c801d03ce018c02681510fae01c42c5831d026a058c03c82b909e60aa40fa404d8132018c00780550b160132031c071013201540438488803b015426c809902a2019c09881ef00aa003c26c858b003a1f5c04c831d026a058c15c80631bf9019e26c809900aa003c2c5801d009b054402b402989820cda00ec04d0132003c00e87d70482002402a84d901861a6c33e813b0ecd007626c800f0132015400e82410012009e0268100803b003c04c864d03ee0134033400fa0a6108c0078027003a00a402a8419000a4012014c00f004e106402a8555089e4012013c00f004e13ac2c880990aaa00a40388f1f02ba0fd40dc402980523cb40138555001e16442758f1f01f2079404540f9804e00a402a800f07e2164404c811901f238c40f8809f02ae2c2433e40f980aa026401383f1005207b407c81e5804e05761d9800e804f003c0ae802683731a6c3a787050eba10d43b340c3915a27bc31a89bf19e22afa013c0290186009c13e416386920022013c099004e030c0e9800f0b6230440b186e500120bcc092846308fa22944108ad302762b12013c0270185058e0f280c3801e125c061809900aa0fc402b4135904212c41fb40c38132030c02a800f0b6230440808008818701540078099045e00f40614029805205740074079893e3dfc10440298426003c04c80550aaa00a409281e7026a055424b80790b2219641f88e3101f304640b140798372015c20a908f19e60df41798285090212ba014c00f0aaa07ac2c884eb1e3e015410983f101f2026424580550132003c10980f903d616441f880290422116421b8079056238c40d582fa80f3046403c8d8d02fe365a108c3c107da38c40d5807985f601e2014c179005107ae07c8213001e026402a81eb092e015e26f8869138e108450c80571e6107ae00785550373113c00240f981f20154109800f013216c460880090766040608088690fba287c513813b87a20ce2080c3fb08b103e6007803d045e084c04c80550186314c1fa854705760fb486040c388c20fc415884df00f321a43ee8a0f1be2286202bc8690fba01e45074029906e23c43d38df111f9003e2119053001e015c014813121ae09b4080402980ae1824014403584220022014c029001e026402a8d2302a100a601a800f0aaa104c0b484d903a6009c01482a909ea18440da8523001200c423980f8806b015c304800f202a003c02a809902a2003c209855507ca015c01a80c3013205a427181b8801f108c0074097853a025a007c055001e0cbc230800f04da414c02b800f027604060808099037104ee01c8071013201541578488801f348c0078c5120a60264033400f80ae1824691809900ce04ec3269053073e02640f582db00e20154241800f1a460c741c38359093a12cc2328eed077a0efc1e38d0b14fd0b6e02b8f2c83d70b6c8298057013201541be81ea85b7015c09d839f0c9a182400480570132015416d837d06ae3cb209dc0990276414c1aa43bd884e124c1df8eec85b70a841b482f307463b3477483bf115a0b6c543413b873e015c04c805506fa004c157813b03d70d5c1ed81ea827704ec00442af87ba) (ReplayFast.packedGroup 6 0x1de439f803f0eb908ae3fb8f230f2105860b089b68313431c09c40b592ca02d20c3c1251c5d05be6c18066802f06c40b780010a3a061c2b1852109f613f429c853d1ab6135c0c48233002e266a113c4110826006a006cf630019048600087790e7e348c3ae85f3032e0c0c0908e60843720f47c6885884330bfc22342138426207c4104213896a0e32108c0550111082e00790ae8413003c04441f787b202420fac0011c3d07c656c857e83df00046cf41ed9d4225c20f5c23b0b12161c20e84f7087e096c28f41e7842e16ba0f2c08f19cd0756361871d01021a2205ac0b512d107462ab830e8373003c36a4095812a117a0c2c18503720b341628b52837336cc16f8b4e836b036c45d41b38aa216547fb419f824a066e777856283330f1c303418b84320742068c46d01a2019a0c2c2d516a9054e0a98c01133e0f1c4d941518b7605442b3417d800210aa0b8c22d1bf1058e11c8549218d05860948160828b16842a8814482c3003c489415398021f0a0a2c4ef1ded028e6568b53014633e207fc5b901fe03f44fb400585360012090c39d0ef1044e36a877921c61ae2065c0cb1a82032c5e78c96821f153c2c780be82030f6418440db91e2020441b4095859202540c28cc0817320dc03b87a6816f0f2c61d40b592e212cc4b6409d86a22b241a28a6e812705141054065847e013e000804e80c30b941e683d3129d013e2b3802d1b9a11d4027806107a60f3c00485631a9e156412087be80c311d42b180db021d013e0168dcd062d01260dd8ff0804f07140928026805b08fc8018033005a13cc683402d80020c4400dc06700361cdc0078049009e0184032802d00ce000400d80931d7201dc4088f21047601c42b185670a760f041be83430aee162420e881d1df62022049c01b00ce024a030c0490036019c030806500023ae404980771022040c7908263047606ac1b0809d1fa61e8204ecd5b0ed9024e000889b0ace0f4c3c640739f9a3c82032c01b00ce1b32030cc11009f0004033801b036901260078048805b0294038802c80930124033801b10ca24ac3ea8077005b000475c401b801e006c027802d0002019400089450ace0f4c3d5404f982200b6007804f003600042dd802d00e625048248944809f006c02786c500020184039ceb901021cc2030c881005a1af2027c01b000216ec016804f1d7202046a7845314e5013e6a78453128d00b641e887d1d720e142b34027846a007e7978fd28037003c05a85f3003e013c00d401f80360004215801f1d7216ec1488477012602dc2b185671a9e14ec1e0888f005a02e46f68027033e05ca013c55d004d00b629d84310b2600ac19a83031f263bea00dc01f0002012403386d1005a01cc000855d0d7a158c2b38285051a14ec2ab83c100360c9c0808c1100c202744ab83d30f5d040648e8921013b0acc77d40738d7a158c2b38291012614ec2ab83c1123620fc04e8ded033e2532016c01f0da200040248067005a249c2ae86bd0ac6159c142828d0a76155c1e0801b125a0c9c156862b125100b63688001209d007e00f8101000216ec148828d051200b4027c00100c900b605a80011d7210ac093812b02fa133405b85630ace353c016807700e6013c17780b980020c8c2b3404f886200ac1eb83350c7e02e47bb85a70242013c0bb402d805a223205bc0010b8e3ae200fc067009202d400f8001016e044c2dd85630ace0a141e08c1105de01861938557108a25844ad835f00e20182089c0010aba16ec146801b0ac6155c05489208203000408080650002367c0b58eb880cb16ec2b380651d71040600f800118a204042b1855705de21144b588b701c22582080c001182202de2dd85630ace0a1404985570782027422983f905e9007e05b8049000216ec2b3828507821afc00f8eb8816f012405b80010b760a4449382311e2d02de48a885500023ae403b87c4816b08fc024c067016e02d408980010092159a05ac0b700ce02d40808001042e094c70184f71f5635b40b1410180ce02d412c830e807f00fc1818c72816b02dc03383130202044c024c253042e05140248161016a0022089cd7b009504066bd800102020c4c00780b70226380c27b817107a6062c0a987f508861e6a0a9c35b02a5062e3da835b0f5505c605b81711b3e353c47f4171816e003c6b689608227044c0b883d31b3e353c3d14113821e158a080c1c1016e040410b8253022609d2080c31302e204041e98c5120063cfc3ca877f0f72062c3e0410182e202dc6cf810082e3003c0cc41539046110c3d240bb82a602ea05bc0f10002019c0cd80b700ce06cc0078171001e362c75c417188621b442b1802b0ab20cd4856817110722434124890a836b222c75c89510f660f3419641b388a6066e608800f0332158c29e85570ab226746d8884e833309342b1409388ea024a0c7c00f027105ce063832a82e3246c48f904f1231058e5608acb06b62a020a8c3c1045504c61328190813b251c148895281270a340044067800a1f5c04980050262019c04e9023028a070c14a4075867a05c2033c093000a408c236813100ce3fa40a284ad05ce070c0af4067876e00160338151000a01e2033c3131bb200166fd800500ea019c20981b480eb304403384130002066c03a406780ce044618983c1012e03666088dd880cf0ec46fd800101b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1be0378553006a0034023804906f60f6c20f85b1001e30440448137211e0dbc03e81572051012604d8049042a13cc20a8553065206542968c6f014a115400785ce80930dec02380ed01ea0a9402483a106d6082409090048093105c104806f0afa011c152835f0092003402382a501ea024c1d783ad17ea00c41b4807480df01bc0658245019a304480340cb80de082406540cd80de032c0379039008e00d409b81128197423c2be819680df011c037837b032e15f4279819280df065c27984ed008e03d41b482a500de00c404c409b806a011c00682b480df003c2a9837b006a003402386e500de0b2c239406f86f60034023819709e61b9407a857d054a0e6c1d790eb041e04c4055400d8a920034322800d03a6026c03780bd84e2132c044409b801a0392037c0cd03a6126403781d3011101be0068051019a074c0e2837b05d60d7c67983a1078215f42bb81e7032e04940378f6506d20c4c04e809b00d605646d2406f8e4a05f4037409b801a0dec1d0857d032e087c024c1550329003606681d30136011c06581d3009202f40668001054a0dbc24c8089211e15f403e819702ae05540a4800c819704bc09981d3026d02f62d8841509e600f40778196809303340e9803507820f6c1ee83970726038c1be80bd0092032c1fe80ef98de052c0ca40cb87260f041ed83dd019a0e5c071837d006a02f40248f65019a0e5c1c980e306fa0f041ed83dd006a02f4092828506d2075c0e98313013a032c077821a8093049406681d3038a15d427984ed03ce0c4c04e806b0882012205ec285032e04bc27980bd00360274065888501df227c45682350c95033660880ef02ea033410a8c1101de16dc1b7818b006a34b408f82a5024316dc0dd8217032208a4092873d0e7e11ac39b411f83a6423c089ce0304a614440748088819b075c0e9803506f6044c1ec80a50056115422583b90112080c0fd81830199044e2ba819504e603be255811480df077449f403589ce065c01a8549001e004c0c4404983ba1b2a01ac35d01de0f6c02480a50dca01bc007846f05763fc409b803106e2055401a40ef80920294372846f001e139c1bd85ab032e00047f8813702aa05241b78157001902ae80380888093003c2738049015612ac04440e582823f9a035c42906990056035803d0b2200847cd800107da005201bc001066200dc350401585620052035c02106d613a42c8852f0a1a3e6c0774021801e41542f9806b0476094c01084e900320484031c46d00c50086009802102861c5c36a8705022613c40c640219daa008420c80e50002158c2ab87610e223c8434a40e58e2e047c3b3406b802606840358ed504f20082035d0550342348c2f9800f03e60dbc0d181430daa1d9c3ae87050ef61cfc0e48303069e077c72d8d7f01ca01ac75a414382da050a0d1c0130da21c040b7877883433ce4274801902434154077c0130be603bc00781430daa360c09041438002019c092822c81df17cc00086ff1ada1c12066c001066206b475240c780023ae42b3866307a61b2a02ec253042e017205ec32106d102d6036800f016a01ec063807705e601c406680bd0505033617980bd0fe62292063c3b515362a72036c2131046206c021c4bf0ee9008e011877d0f2e040c3cf4023887a0a5c41640159d5607cc6c48e6518ea005469781ff1d7a008c0358ce680473aac00a8d2f1cca08040ff81a120223af463a8d8903e6008c78780c701de055474140239c6638047dc85ca802b31d47328d891d5607cc29a806d0bba3ddc7ab801519ce008c0fe8ebd2022180c0d185cb018e3c3c70040239b1214d42f18f471cca3d04719401583e6362429a85e31e8e17742e2806d1dc231d47328eab019a005402182b71dca40440fe8e330046050c140827f09223b6c1718ece841b13a42a890e483ef04a433141e5801e08920d4c1250002066a0c6c25d1f023e320b0c33f00cd00160688004828315dc83d4123824a0d72067c129036206340f180cf1ab503ce2a88c4281d316542c385b101e6105c09d85951e72143c0a080e909e903ce003812281af231411e88d28193129c4d940c39fca035a059c1611189028603b889e81231044261402f89d200bc2a880c280af0284592402f850e08c4008822f002608cc02b809106e600bc69b8388805f004c11782330b3a03cc21680570b5a024411a800f08ba103c2f5802f07820a1406480b3129639ec53b40c98da239ec55240b386060e3c54840918026003c2ce84e900ae14bc079842d0b5a08cc22e840f0bd6024427b80110462032449f80b314d903266708cdd05be2c3a059c5eb0419015e00080f3045e015c6de8231179a374c119800f000631cc11580ad016633840fb8ee080af374c118842d00ae03cc009822f0466003c2ce8235019206a458940c996aa03245a14057802608bc1198057001e10b407981e5015a37146e982351a8a01dc88441e59ba603cc0f28cb3001e10b42ce81a883cb004c117823300ae003c2ce80b31ba609bc207844d03c908d645588990606221202bc057104d06a60d48090846708bc0338133045e019c0928001001e10b42ce90b5046608fc7b9822d9ada08b2119c05b18d506a620781a884630044018422f86ca13a4782400d83e63aa45d18eab18c6392c0fa82dd001908b63678f8d0dfd00fe00086b90d36) (ReplayFast.packedGroup 6 0x6740bc409b813600bc000856707820c3c29c8011085a3044004859b03c20f5405d847a813700042b383c1061e155c00a809b016e1d0c1e4800901521d8205bc0150002159c1e0830f0aae0f141e780090e8e02a62868f3917ea0ae473c8167040a0eea04dc015001e00042b383c106f6003409c809b079e0f4c00485b1003641bc84e86671c32198a04dc00d002a01fe357807d0ebd019e00786be80b74034866403b8aea33b200bc58f0602189c1ee83e1002d00de795814f1e5214347428bf4802f005c79483c10b1e00dc3a187f90c0e281a01bc0170b1e00dc628805a806f001400086d680530a1c406858f155a0c0450b8e2d03320f745474017802e003c4ae800520122a3c14780b71019005e8048741002e00a4002828f201200dc260800f0dae1924405803b00ce201c0b985010f11019e002828f1ed500ee260858f0786140a014c005001e198c1e58028806f0014260800f006e00ec45a81b1001e00142608e730d96153c73a86d1089e433c4a1403b800a130401b803b000a0a3c260858f1cea3acc23d88f911ee118c28785f7197d00ee002828f098218ca01bcff311d5005e80480370eb60014260800f002e281c49488cf051e18ca00bc475002e30fc0644017800a003c0d28067002e3c741e0800500760e2a033c005034a019a01dc005034a04a414388f2806f1d6c804803700760014503828f09821f4c1e58e7b10c6043c501807f0dae28442808a148077402423a819d00760322033c287100d00ee00281a5051e3c741e0900908ea0af473d82871126043c11185b306d20a847494037800a003c4a68929034a005e14386ca800b001400b8037157e1cac1f58301155a163c50b9069151e06644064037800a005c01b800920861d7201bc02f006e00ec52889f5148e06f43f140638392013202dcaab142a2a340cc880a807700bc007875d0d921d44085867120ee1d0201bc5b7003300bc00c80150065006602d8236802f1c7c3ad8017006e00642db820d007500663ad8017006e00040078019003604940cd86c8806f400c01b804f0ea900de10b8036802f005c054875b001e018c49a800902de272a031c00f0d92026c03389e300c607444f2406781363e3409280670ea9026e00080e51b3e10ac092812f013502a600780a900121d6c36485b10002164406980e31b3e435447580d11065038e54480d11129034e2758363048503467bd85fa80cb000403240a981521cac76a81d1157102a600c871e80cb257447d8d9f156900160028047000a02a40328277061d0196032803515520c54544406581a2034c0328ebb078a00d44ed40658be60192069c4bf0bf5034625f85fb01ca00240688ebb07820f141e98f1700e20a643fc40d1897e10ac092851300363aec1e083c51e2e16ec0388d4f050a054417a8a8a8153038c3ae400581c603bc00280a91432034404188fc81a323f4557906f01c22262054c0ef000a005e2f9823e800b038c07280d1000a02a400b812501a611ac47a40d3a1863e344f140a9800a23f455b89e9143204a40d88425169638bc4d48abd01521dd200bc0e301ca034400280f32186284c3a989e30002034c6b68ab10526005c55940d38362430c06680d281e723d446484bf013607242dd81df0ace0e142d888ea8137239c00d809b0b750016079800501e627a40e4815d1522077c03d867c81e7049407988fd13d228640d88b4b00262af2068c0e51396360c0718a51001200046b680d1149503be07280e301de294400480f513960724089886f1b6228e47c681250221044e00481b302dd03d60718a51049e0ccc4c340efa00603ba079c1a9000903be3ae80ef000a04940008513084a03cc1298e03042e004c7468e4b099235bc32b81f481e73e34212897681df1d5400086ad1b3e1d72072c00f0d91038e82a90090b1e28e407187e303320a1c52340e3860227d2069caa9093629ea066c2770ac5032e1d78e9881932a240278301152102f6209820a80a701c402940279b62009c74b40b588723bb2055c02f0029028e23a800881370a1414884cb11d501f60f7800100f9024e28d9085087501f62b3800f2136003c0f786ca806f16dc0e08253006d01d606486ca80df2214502810314fd017625480a2806b00d4608841700de139c09d9004806b00340248c1100de402403a805d04ae01f401a86e480fb11bc23882f303ca04646d4806b005a059202ec55300de139c02e407582c601be804806d801a01b411f8595042a01d400d8133001a01bc0364075801a01b411f85950c9e01be024806518223d44189406d80da081c20b8c110092154c1be872f200a1d743bc877b06e203cc06982a51dd21dbc39f828d0c2501b603681bb032a0124007806d0b2a08541bd8175054a15f404483a080db304400681e5001e0464055821d0d350126006824100da0124273855300bb34b478a404986f6154c006805d053a01b4801804880db3044007805d053a04dc006806d00de12ac016406f80da41a4007805d053a0a14006877500de3acc4df8c4d016a129a037ceb30da501b6834805d053a003c1ed800d06f601b44b48821136e071c0ef807100ee4274452406d80da096456181cf158101b612c856507a601b42b1405d801e02f2024c41f006b003c0ec400d809200d4006804706f6154c20f82b900de105c02e8c112009)) (q (ReplayFast.packedGroup 6 0x5e0428005800a012c3864005800a0392005c3d1001100160058021002e19c40148e2d0782163c03280050036181c479401b8042163c00d810f0c9e016c53c40058016008400b858f000a19c400d830d206e23cc327804480cb0084851801a80170084014801b2146008433880291c5a0f042c7800b0c0e2682005c00b003641bc33880211c5a0f042c78d330c0e1bea005c00b002f008400b875480b7066453840458e8629e4403828b0c9100a602280208037006c014875c80370004066801a805b3fbc60b4029850e006e007801b0042000c014801712b100a6010801b1f4a006c0108003002e22544048505134500863ae804b004208fa00dc00f00da01cc02d895d112e279c0148abf1ef62a3c7c68125003601f40328ab5001a00b203ece191a95016e025806d001e016c4e188631252024478b405b80e6016c002808f00fa2262047c07300b6005c2c788951c5a1e241e08199020e41e4443860f10fd016e081800506a6028c02d8fb30881016e1a9810301c2110447e803500b501ce03686fb1126003c3658e49100d01b60368073001e1b2c04d8505100d01b604d807300da012c00780a1011e24a2050c04b011e129c048c0770fa5023e0818f21047600140148f4b06a604f2039c09b0122012c4bf8073134101b6050804b001e026c048823f1352257c55f808f038e23f46d8806d1521028604d80910142269c1998abe8143012c0508a19066625fa050c005014226844d4810301470d4c1e78440814300140508333156e2abc26083530a4206ac0d888fd018a3f4c0c387748143018455781032192356c47e409b912e012c4318893000a0d4c7ff878881231a3c025870d0ea2075c19d8f20811f28640708aae80ff019c048407d879e17b2025c04b06021d7203cc4bb098a1dd2021c4b30085019e2bd85730aa615e42aa8001154242bc04781f08013019c2c78f9b00124024033400980ce003c0048909130a38b41e090750cd5002603c807f0136003c033858f00fa153c3358e2d0782002482b8607094e1d0c0b481d48013019c004866b00061cac007807d0a9e22c40d88d5b203603f436581691075026e00789250e16415c335407f808e002203ec00f0d8601f4383857d00ce028c3928ffd0e56026c03f860104763d2c20e8e2d07820284053903d0cd5029e2ba80671f362622050c0670afa028c3928ffd0e56020c03fc5750afa028c39284bd00ce01fc04dc57d01461c942ba84bd038e026c0ef80a1105e01dc33540a180fa076c2be80a30e4a019c7fe872b038e077c6ad866b03aa322407f409b8afa019c05187251ffa1cac2ba84bd09de38b433583c101362354050908311b502860338c890219026e03380a30e4a15f47fe872b036239b485386f280ff3e6c45e407d80ce088c2ba856b00cd01e618080678e5e008439783330db90186010804b047d013e05086ca8097013c02380210095013e010804f00023cfc3734003801e00bc001801506023e940308e2d075a165c2b480010062023408b80a721a2198c3328d8b094d0186030859709d23e9431383e30ad605546ac90230a8e0aec7ee40619e5213a42cb853700c20ba45fa82ba80c301842748fa5090e151c7ee40619e5213a42cb853705da000c03080150545018627485970a6e0c7c7eb405f9f4e363a02dc3cf07862a4201fc2870e850066055823f0eea006411f86ee803302ac11f803f003206e427482852066123a01fc015015608fc3a74019807e39ec055823f00b6405400c8adf11f9006687480ab047e00bc01f8e7b00b641bc2c8901500322b7c55e405b815608fc56f8d23113100fe00780ab047e2b7c691895e8033071c234865b00c60dd44f440158b2213a450690e9003200bc00a823f076603dc01f80010e5e1d743bc87670e7e0dac181834b1dbd00fe87483b3003200bc00a823f0b2215a4183803e80af0174053818505be0b1402b8b0c8043017c608830f0aae00042b3805f004200343b0807f02da0362010c05b04a6003c02f800d0002159c1878557079e0f4c33580210b6204e400d80e90ced016e007805f001a026c000856707820184184802100f21b4c36583cf00b6019c77688b080f300042b383c100be01840cf816080c3017c00680010ace018400483cf00fd018602f800d001e0dec0008567078204e42d8801b213a01c4063405f8002159c187853d0a72003c03c805f00c200840bd80b706ee1d0a03cc07908a6164c216809b061e04fc05480010ace0f0405e845b044e04940648079001e00042b386630da201f41e68df912a101e6007809b0002159c1e0830f0aae01e409f80c912a60f34331407d8fae02a404d80010ace0f04187800f017601f409f8c6b085a1844229823b09ee02d4064851b115e0d047e5825e816b31ac11d830f216e026c09f80a90002159c1e080b50193184427b851b03360d0409282270c0902d6007830f0a7a1b443008651122901f600085670aba02d403e8178816b026c00081bf0acd01f60008567015201f406880c9016a356a068c55d1412008413340c98002159c3a183cd0ce502ee0008567061e155c19180a9061e155c04d8001027e31ac30890b7047613dc05d86b30a3a18040cd817f0496271205dc00f061e155c45b8601125902de2cc847a815303c404d80010ace15740df805f001e0084030817b2186) (ReplayFast.packedGroup 6 0x11c01a80170237060c08d8111822205fa08dc303023604cc09d870b0522192a08dc3031e8a046c06c801d04ba145c35e411b9e4a05fa08ac16301350426676817881f717a405140f980f61bec07bc3c71cc503be0778f870da5014e862800f02aa431407b805301f203ea029d0c5049e014c05c40fb80a603ea082c42d01ee14ac800803281ef4314007815500a6067480180f681f7078c0a280b281f3014c25340f782d2077a05ccf170185014e862800f00a6055205ac00f02a9014e05a80530102053a05acd67029101de08f8077021d02b65ec82d71685011605a80b90089021614e829e80df000400dc4a102fe103c00d8f01174601bc75583810162112466b8ead07223a9404283f31add01be7808ba3015a03e200dcea900622e8c037801a815b12841cb817f015a335a07ac04d011e0212004c2bf001103ae162800881cf0b0c00440df858e002206bc2d30011031e16f800881570b34004409985a2002204ac2c10011022e16c800880eb0d4c004406f85ba0022034c2e1001101961e1800880c70fbc20d4005880a0012030c40d0009017e204800480af101c002404d86fe001201dc00301bd00e60bf8e3b055500de08190f480570d3c08f4023821a03fc7f584f902f217cc07f81b101523e2c212818304ba049401d81ea803301d403086ca802b129c09740118b7e08ec0374003800600647d28003002a046c0084015800602ac00c4011801e060c07180c301ce0552001c05f0be600dc2c8800f0472152401c85370006056c0ab8f2b18a60052001c01120de400c08a80230be60044837800f1e52000a011c5f3002241bc00780231e56000e0018014804700dc00780390b2214dc11c85490be6356400a8591006e00e429b82390a923564628800f0022400c2f9906f0056027c026828501d6410c00482bb0045013611c8591006e00e429b85491ab200ac04c9043057500e601b8591005617cc0a384e909d60194313803900c614942c283dd05520eac04c4023830a015c0b2802303ee013201cc0110b2201942b5803720de189c275800f02b6056400080310112060417883e90071019627485f3001e005201bc5f3006e00442c8800f000217cc801805f20de019408a806902aa052c09f8151029e071c0ef8103220e30a2034cf0d0c4d017e007805f026d019680185f318a200040088591001e41bc08a806305f2000c00a862707ba362c0458cb3199233a467084cf0ae100560c180e302aa3e2c0a84003801e000c00a815502a20524757814e80c7003c0af81250272000c0aa842502a100e60b580388033259c00c85911e52018c1d2840a80c70064007802b000631440ec8064809b059430e8570807302540a686a880330064628809a8033046c019811b018e00640c180390392013482f80be809b031c01c800f023600ac0bc80110b22144c02680d701ca03a42ad81c9008a3e347368be90212041c07d81f91dd606dc0348616809b0724234804c8073003c08d80c08033031c08d802b02f211a4266800f0b22006407a80b502ea00e200cc015005605e42348591001e0724082855b00c603dc00c4063805605e4234859100c5041603180be81ef03c402283830a89031e08d800f005605e407b80c7019a071c0828183002a006481580c482d307240e380c6820b3e2c06340c181ea03dc05a8d3301f900de0a3802b9e7242fc2c8850d006e069c60380370a1a14cc0078139000200dc015850d00220dac08281810d52038c7948f8304320bb40118402808b02d425380be805700ac01bc1c103563ce411d803704ba04fa015c4eb0a1a0302008c457050e026c0178183002242d4004802b02f212dc6fc402b8136003c0158611000a13dc02283f520c2047c0948120808b002485a8179096e00ac0028c11085a11d4276804502d20a84340418b869600220c4c7430e163c84053406f80de097c08b41118262047c83b8110830f1f5c0bc406180c22a520c1c0610edd013e030804e82ff018433e406f80c201ba03ac06100e902ce03080b281af018406b406b80c201aa0bec061036905ee03081ec82f301843ba417580c225ba0b9c061215102e603080b881b7018406d416f80c23a8200ec06100390276030809c82db0184110416980c20e8a0b3c0610bd50586030910482bb018439f415580c21b520a8c0610ddd053e030869a829701843b3414980c21d3a0a1c0610ef504fe0308716827b01844e3413b80c2287a099c061144d04c60308a76825f01844cc412180c223a208fc0611295045e0308a0482270184543411180c229fa087c06111090436030889e8217018445640ff80c220da07ec061125d03de030892281eb018448940f380c22602078c06111e103be030890681d3018448040e580c2234a071c0610d7103660308ac881a701844d940d180c22762066c0611195032603089ee818f01844bc40c580c22782061c0610e0902fe03088c4817b01844df40bb80c221a205bc06110b902d603088ba8153018442940a780c22242051c061154d0286030874c813701843bc407980f20022048c217049e018400083310e09023e2178004810b0ffc002407d848e001201cc1cd007101ce07e8077018501b67f28eb680cf2cec1f98bae80cb019c20f405b80ce05a2025c06704d101160338d6a8053019c2f3402180ce02fa00dc3d91d55))) (q (q (ReplayFast.packedGroup 6 0x2d40008007029217340bf40018002002c061400d810604f2000c0010186400c003800d002301340478004801b003c0aa80170136004c00a83030022003200ac017001e05540318015030612f42f9800d0032160411b4019802e006400f841d0b1a08ec0c4801b09a2118c6c74019801e006200dc01b050a41742198ade803713c400b800f02aa000c17e801b09f205e200fc003001e03ec32980190e1600dc05340158006003c23a8fcd0235004e00b800f02aa026c2f9801309e2060c0068303215500360068014802717cc04d802900260c0c30884f71e8a02bc00f40138006044c009812e80034324000800f02aa060c0918494803f061c0c1401b817a05ec253400b816a001c005906f03b642c2005c0030016006c05e8007016a05bc253401b816a076c0038167049e038c00580b50036050c0178038803705fc00d813b00e6043200dc00702fe006c07b870a803701ac0bf806d20ee029a005c5f32006006c00580bf0152034c07080f2801702d4003800b016a071c801801b000e009405d810d003e06c40e3825d084a417c11d812503060a6c277806500ea33b403c8092803f02d4801801b038e009408680bb021e0d3c212905f0046049400f8182804b001c6d88148803731ac11d813f0c02038a009c411002500360988081021d002e06d84a6800f000401a8007031e003c80480070306003401286bd013600d400580a500e2060c24080b3094e0552005d0090006002c1a0802b013a105400d40258006002c8048007030600ac006828500a202746798071006a03bc03a80e90d963e2c069400b8056002c0018c1106e1006e27283288017003c005801b1bfd002e019800a803740240038183001a00d400d804480174024007800d03ca37bc6089009000e060c0bf802b006a006c07480e500160aaa00dc12902a9001e015803100560034804802503ca01540bf801b014a0ff4001809d06d20dec003909d004e013c00580011dc9009e5888ce300d23392003c00d201200940f2802b003602941fe8003013a05fc1b48027000e0172013d0090056006c05283fd000602741b483ad075e01f4013803b9dce361c1f98ede804f01f401380ab003b00745a040279dae35f41f98ed2804b40240bf802b003602941fe8003013a0da47548cd5004a0c2c5cf80b10156032c7534025805600c200fcdfb0135006e001803d20120094028801b010e01c4837801e804b006c0439009004e00ec015800d090a0104012808500de1114689402580023aa40f2804b00490106804802b1822027200dd009004e00ac020800100350106804802b001a01441b4809d0422011a00dcf0f00360da404e8ea8804f009c020802b00860e5c09a4043a03e009e0138379005604041b840279822010c013802b201200341b4809d008f079408c806b1b49010e02a8089004f37ec804817f006a003404d8043008e00cc001808700e2009c0604033808600d40068032808f40240158041006a000c1ec817f0062373407181c300b1010e608906e807700ec020c00d013d00ee1ca83990afa00ac0f484868057000c01540399f0e060a015c3db001a0dec18283db2012003c01c8097024a055485e802a8073003c8048049030605e40158071001a00e40b08e2e8073060c0b986d31e9202f2015d00900920f6c1d4835f03060a14007802b02f2119423f8eb302e500ae0068240803b2f1c1f98bd2801b03b400682530121003601580a521a2003401583fd014a05fc00e800f00d600e401d8041009e002c22040418056029408c806b000232ca01dc06b023205fc01d8b01018e32ca01dc0770316013a01cc01d006100ae0078089005642dc837402b801e01c400f40279e2e033437d813d20da032200fc0b902a900761bd800d07b60ea414e800f00810036007801d082a017c20b800d0be604e400f80e3018605740b08687029d007e0a0801d81da055400680e3212a060a009c00f02aa015c00e8013030500760e3802b003e00746d8810e803b007c148805708621094094801d01360c0c827905d0a2a3d1200fc1c7001e00ac2be80a70e16033c21281df1f8205f2009c01f084a04942be80130136009c098830304f60422013c1c706ea03d200fc00f0056028c0bd800f0da600ac08581130aee15f406a8f17050a0a44064818300260bf425380bd04aa00ea00ec0390026060c015801d02de028c0b68f6a803b00ac00e810f0262048477f802701a10076015801f008e00747178178803f03fc7da80f0803b049c095812500561334023817900863acc33f81af0512007405380a100ae072c2d4860d02ee18ec062801f046d011e2be85d88073003c00981830afa00e402385d902f100e608b802b0176004c0c180351f6a1c2a015c57d0826018420b800f0072036420c805b000605fc083802b01fa1b2a083c70b0e86028c08390f481fb05fc01585cd0df503662098417001e106408840398aee107420b85890476003c0018061083203640bf802b1e4a1c2a015c17f0006003c6c280fd005600e206cc4130afa016c09d86fb0d960364300818d01d103d632d8108805700ac369405b80b641ba032c0650291011e072813321c203f200bc017022a011c0c1800102e1005e01a823704a2005c11d8047022a003c001811b00c203d200bc42d006a003c858823704a208ec08a800f0006) (ReplayFast.packedGroup 3 0x401f80150e16040c7aa8000802b0c04000400b811602545de40098012031c04c80eb175900260058bb700122f0a009ced901ce2f52006c00d0026005400b808b0039005e76283f31aed0056063809900cd004e00980c701322ed2009cbd301163b2a006c0ad0d02035c01d400b81ae037c7614001800e02d4000801300a6004c2c98001001a01fc005400d801e00340b3801302fe00542e680b7025a04f200acf1701890036009817f020a05240008593004242cc00185cd01920034066401382fe052400a906f0025005600a817f029201ec7319057078e054c086802d049e04ea00ac17f0292004e2e680f88003)) (q (ReplayFast.packedGroup 2 0x1400a8743002e181c3c34005804241140024001800e0014000841905450006000800f00360372002c01906e200c40108009074e0eac006800480130bdc00480230016004a011cbb11d9a02ac75f4001823a0002010ce2d0001007e2c78000802b0054385401d8ad2000200dc007011900661438000802f) (ReplayFast.packedGroup 0 0x3003e007400880070002008400c83c1003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28231 : (runProg 6 (evenMask 217) (s28231,get4 s28231 0) p28231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h76 h84 h94 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4864 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1375,Z5596,Z1375,Z1375⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R Z6911 u70 70) u101 101),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,⟨Z3501,(R Z7562 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z459,Z5008,Z459,Z459⟩,⟨(R u1 Z1672 1),Z5738,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7048,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R u69 Z4060 69),(R Z7722 u101 101),(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩,⟨⟨Z773,Z5296,Z773,Z773⟩,⟨Z1876,Z6733,Z1876,Z1876⟩,⟨Z2848,(R Z7205 u28 28),Z2848,Z2848⟩,(R u69 Z4408 69)⟩,⟨⟨Z1079,Z5441,Z1079,Z1079⟩,⟨Z2136,(R Z6821 u85 85),Z2136,Z2136⟩,⟨(R u127 Z3246 127),(R (R Z7384 u77 77) u101 101),(R u127 Z3246 127),(R u127 Z3246 127)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4892 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1435 84),Z5641,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2405,(R Z6939 u70 70),Z2405,Z2405⟩,⟨Z3610,Z7598,Z3610,Z3610⟩⟩,⟨⟨Z547,Z5042,Z547,Z547⟩,⟨(R Z1759 u97 97),Z5780,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2651,Z7071,Z2651,Z2651⟩,⟨(R u69 Z4200 69),(R (R Z7755 u28 28) u101 101),(R u69 Z4200 69),(R u69 Z4200 69)⟩⟩,⟨⟨(R u1 Z825 1),Z5335,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1962,Z6755,Z1962,Z1962⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7266 u101 101),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R u69 Z4488 69)⟩,⟨⟨(R u7 Z1141 7),Z5481,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z6845 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3306 126),(R Z7446 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4944,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1556,Z5668,Z1556,Z1556⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6973 u70 70) u85 85),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3752,(R (R Z7641 u85 85) u116 116),Z3752,Z3752⟩⟩,⟨⟨(R Z621 u5 5),Z5215,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1821,Z5838,Z1821,Z1821⟩,⟨Z2678,(R Z7107 u85 85),Z2678,Z2678⟩,⟨Z4265,Z7799,Z4265,Z4265⟩⟩,⟨⟨(R Z942 u20 20),Z5363,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,(R Z6774 u77 77),Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z7302 u77 77),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4560 69)⟩,⟨⟨(R u84 Z1226 84),Z5509,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2242,Z6866,Z2242,Z2242⟩,⟨Z3359,(R Z7481 u116 116),Z3359,Z3359⟩,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4981,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5695,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2506,(R (R Z6996 u28 28) u70 70),Z2506,Z2506⟩,⟨(R (R u69 Z3984 69) u76 76),(R (R (R Z7676 u85 85) u101 101) u116 116),(R (R u69 Z3984 69) u76 76),(R (R u69 Z3984 69) u76 76)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5254,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1838,(R Z6713 u70 70),Z1838,Z1838⟩,⟨(R u126 Z2800 126),(R (R Z7161 u101 101) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R u69 Z4332 69),(R (R Z7838 u101 101) u116 116),(R u69 Z4332 69),(R u69 Z4332 69)⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5398,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2067,(R Z6800 u101 101),Z2067,Z2067⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7344 u77 77),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R u69 Z4656 69)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5549,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2274 107),(R Z6888 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3427,Z7513,Z3427,Z3427⟩,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4877 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1390 u123 123),Z5610,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2380 126),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R Z7570 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z5014,(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨Z1718,Z5762,Z1718,Z1718⟩,⟨(R Z2608 u116 116),(R Z7055 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R u69 Z4076 69),(R (R Z7735 u28 28) u101 101),(R u69 Z4076 69),(R u69 Z4076 69)⟩⟩,⟨⟨Z778,Z5315,Z778,Z778⟩,⟨(R Z1893 u5 5),(R Z6738 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2852,(R Z7227 u85 85),Z2852,Z2852⟩,(R u69 Z4428 69)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5447,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6826 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z7393 u77 77) u116 116),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4901 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1461,Z5653,Z1461,Z1461⟩,⟨(R u107 Z2428 107),(R (R Z6944 u70 70) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3642,(R Z7618 u101 101),Z3642,Z3642⟩⟩,⟨⟨Z553,Z5049,Z553,Z553⟩,⟨(R (R Z1763 u66 66) u97 97),Z5817,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7075,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨(R u69 Z4212 69),(R (R Z7761 u28 28) u116 116),(R u69 Z4212 69),(R u69 Z4212 69)⟩⟩,⟨⟨Z882,Z5344,Z882,Z882⟩,⟨(R (R Z1974 u70 70) u101 101),Z6759,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2914,(R Z7280 u101 101),Z2914,Z2914⟩,(R u69 Z4500 69)⟩,⟨⟨(R u7 Z1148 7),Z5486,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2219 107),(R Z6850 u101 101),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3321,(R (R Z7451 u28 28) u116 116),Z3321,Z3321⟩,(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4950,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1577 u63 63),Z5681,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2489,(R (R Z6978 u70 70) u85 85),Z2489,Z2489⟩,⟨Z3757,(R (R Z7647 u28 28) u85 85),Z3757,Z3757⟩⟩,⟨⟨Z653,Z5227,Z653,Z653⟩,⟨Z1826,Z5850,Z1826,Z1826⟩,⟨(R Z2691 u20 20),(R (R Z7116 u85 85) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R u69 Z4284 69),Z7808,(R u69 Z4284 69),(R u69 Z4284 69)⟩⟩,⟨⟨(R u84 Z997 84),Z5370,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2038,Z6782,Z2038,Z2038⟩,⟨(R u121 Z2962 121),(R Z7309 u77 77),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4576 69)⟩,⟨⟨(R u57 Z1242 57),Z5522,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,(R Z6870 u101 101),Z2256,Z2256⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1639,Z5700,Z1639,Z1639⟩,⟨(R u57 Z2518 57),(R (R Z7010 u70 70) u101 101),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R u69 Z4000 69) u76 76),(R Z7690 u28 28),(R (R u69 Z4000 69) u76 76),(R (R u69 Z4000 69) u76 76)⟩⟩,⟨⟨(R u7 Z713 7),Z5266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1849,(R Z6717 u70 70),Z1849,Z1849⟩,⟨(R u126 Z2809 126),(R Z7172 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R u69 Z4352 69)⟩,⟨⟨Z1027,Z5406,Z1027,Z1027⟩,⟨(R Z2077 u103 103),Z6807,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z3118 u116 116) u123 123),(R (R (R Z7356 u28 28) u77 77) u101 101),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩,(R u69 Z4676 69)⟩,⟨⟨(R Z1336 u94 94),Z5564,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2282,(R Z6893 u70 70),Z2282,Z2282⟩,⟨Z3443,(R Z7522 u28 28),Z3443,Z3443⟩,(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4883 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1421,Z5625,Z1421,Z1421⟩,⟨(R u126 Z2388 126),(R (R Z6924 u70 70) u77 77),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z7578 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),Z5019,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,⟨Z2613,(R Z7059 u77 77),Z2613,Z2613⟩,⟨(R u69 Z4096 69),(R (R Z7742 u28 28) u101 101),(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5322,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1928,Z6743,Z1928,Z1928⟩,⟨(R (R Z2874 u87 87) u103 103),Z7239,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4452 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5451,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2171,(R Z6833 u101 101),Z2171,Z2171⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7417 u101 101),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4927,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5658,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2454,(R (R Z6953 u70 70) u101 101),Z2454,Z2454⟩,⟨Z3649,(R Z7622 u101 101),Z3649,Z3649⟩⟩,⟨⟨Z561,Z5196,Z561,Z561⟩,⟨Z1788,Z5823,Z1788,Z1788⟩,⟨(R Z2665 u123 123),Z7079,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R u69 Z4232 69),(R Z7774 u116 116),(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩,⟨⟨(R u84 Z901 84),Z5352,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1986 7),(R Z6766 u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2926 u116 116),(R Z7293 u77 77),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4516 69)⟩,⟨⟨Z1197,Z5491,Z1197,Z1197⟩,⟨(R u107 Z2226 107),Z6858,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,(R Z7468 u101 101),Z3326,Z3326⟩,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4963,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u127 Z1583 127),Z5685,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2498,(R (R Z6986 u70 70) u101 101),Z2498,Z2498⟩,⟨Z3823,(R Z7660 u85 85),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5240,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1830,Z5858,Z1830,Z1830⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7130 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4300 69),(R Z7815 u116 116),(R u69 Z4300 69),(R u69 Z4300 69)⟩⟩,⟨⟨(R u84 Z1002 84),Z5376,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2046,(R Z6787 u101 101),Z2046,Z2046⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7322 u28 28) u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4624 69)⟩,⟨⟨(R u57 Z1254 57),Z5527,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2260,Z6874,Z2260,Z2260⟩,⟨Z3385,(R (R Z7502 u28 28) u85 85),Z3385,Z3385⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z440,Z4995,Z440,Z440⟩,⟨Z1651,Z5709,Z1651,Z1651⟩,⟨(R u121 Z2544 121),(R (R Z7024 u70 70) u101 101),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R (R u69 Z4020 69) u76 76),(R Z7699 u101 101),(R (R u69 Z4020 69) u76 76),(R (R u69 Z4020 69) u76 76)⟩⟩,⟨⟨(R u7 Z720 7),Z5275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,(R Z6722 u70 70),Z1859,Z1859⟩,⟨(R u126 Z2816 126),(R (R Z7182 u77 77) u101 101),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4372 69)⟩,⟨⟨Z1038,Z5415,Z1038,Z1038⟩,⟨(R (R Z2081 u72 72) u103 103),Z6811,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z3123 u116 116),(R Z7363 u77 77),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R u69 Z4696 69)⟩,⟨⟨(R Z1340 u94 94),Z5587,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2308,(R Z6897 u70 70),Z2308,Z2308⟩,⟨Z3449,(R (R Z7529 u28 28) u116 116),Z3449,Z3449⟩,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4887 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1427,Z5630,Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R (R Z6928 u70 70) u77 77),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,(R Z7589 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z514,Z5034,Z514,Z514⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨Z2622,(R Z7064 u77 77),Z2622,Z2622⟩,⟨(R u69 Z4112 69),(R Z7749 u28 28),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5329,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6751,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2897,(R (R Z7251 u28 28) u101 101),Z2897,Z2897⟩,(R u69 Z4472 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z5462,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2180,(R Z6840 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z7438 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4772 u76 76)⟩⟩,⟨⟨⟨Z264,Z4937,Z264,Z264⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z5664,(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨Z2472,(R Z6962 u70 70),Z2472,Z2472⟩,⟨Z3689,(R Z7635 u85 85),Z3689,Z3689⟩⟩,⟨⟨Z609,Z5205,Z609,Z609⟩,⟨(R u107 Z1799 107),Z5829,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2671,(R Z7085 u28 28),Z2671,Z2671⟩,⟨(R u69 Z4248 69),(R Z7784 u101 101),(R u69 Z4248 69),(R u69 Z4248 69)⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5357,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u7 Z1993 7),(R Z6770 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R (R Z7297 u28 28) u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4536 69)⟩,⟨⟨(R Z1207 u20 20),Z5501,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R u107 Z2238 107) u123 123),Z6862,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3352,(R Z7475 u101 101),Z3352,Z3352⟩,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4968,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1606,Z5690,Z1606,Z1606⟩,⟨Z2502,(R (R Z6992 u28 28) u70 70),Z2502,Z2502⟩,⟨Z3868,(R Z7672 u85 85),Z3868,Z3868⟩⟩,⟨⟨Z691,Z5250,Z691,Z691⟩,⟨Z1834,(R Z6162 u116 116),Z1834,Z1834⟩,⟨(R (R Z2766 u101 101) u125 125),(R Z7146 u101 101),(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,⟨(R u69 Z4320 69),(R Z7825 u116 116),(R u69 Z4320 69),(R u69 Z4320 69)⟩⟩,⟨⟨(R u84 Z1010 84),Z5391,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2052,(R Z6794 u85 85),Z2052,Z2052⟩,⟨(R u57 Z3022 57),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4636 69)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z5540,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u107 Z2269 107),(R Z6881 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3413,(R Z7508 u85 85),Z3413,Z3413⟩,(R Z4834 u76 76)⟩⟩,⟨⟨⟨Z453,Z4999,Z453,Z453⟩,⟨(R Z1656 u94 94),Z5725,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2576,(R Z7041 u85 85),Z2576,Z2576⟩,⟨(R (R u69 Z4036 69) u76 76),(R Z7718 u101 101),(R (R u69 Z4036 69) u76 76),(R (R u69 Z4036 69) u76 76)⟩⟩,⟨⟨Z764,Z5288,Z764,Z764⟩,⟨(R Z1868 u116 116),(R Z6728 u70 70),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2826,Z7197,Z2826,Z2826⟩,(R u69 Z4392 69)⟩,⟨⟨(R Z1047 u5 5),Z5429,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u57 Z2102 57),Z6817,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),(R (R Z7375 u77 77) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R u69 Z4716 69)⟩,⟨⟨(R (R Z1364 u28 28) u155 155),Z5592,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6905 u70 70) u85 85),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R Z7552 u101 101),Z3489,Z3489⟩,(R Z4860 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4865 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1379,Z5600,Z1379,Z1379⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R Z6917 u70 70) u77 77),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,⟨Z3503,(R Z7567 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z461,Z5009,Z461,Z461⟩,⟨(R u1 Z1674 1),Z5741,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,(R Z7051 u116 116),Z2596,Z2596⟩,⟨(R u69 Z4064 69),(R Z7728 u116 116),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩,⟨⟨Z774,Z5301,Z774,Z774⟩,⟨Z1879,Z6735,Z1879,Z1879⟩,⟨(R Z2849 u63 63),(R Z7209 u101 101),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R u69 Z4412 69)⟩,⟨⟨Z1082,Z5443,Z1082,Z1082⟩,⟨Z2140,(R Z6822 u85 85),Z2140,Z2140⟩,⟨(R u127 Z3257 127),(R (R Z7385 u77 77) u101 101),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1438 84),Z5645,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2423 u43 43),(R (R Z6940 u70 70) u101 101),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3611,(R Z7599 u101 101),Z3611,Z3611⟩⟩,⟨⟨Z548,Z5044,Z548,Z548⟩,⟨(R (R Z1760 u66 66) u97 97),Z5781,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2652,(R Z7072 u28 28),Z2652,Z2652⟩,⟨(R u69 Z4204 69),(R (R Z7756 u28 28) u101 101),(R u69 Z4204 69),(R u69 Z4204 69)⟩⟩,⟨⟨(R u1 Z827 1),Z5338,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1971 u101 101),Z6756,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2907,(R Z7272 u101 101),Z2907,Z2907⟩,Z4489⟩,⟨⟨(R u7 Z1143 7),Z5482,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R (R Z6846 u28 28) u116 116),Z2188,Z2188⟩,⟨Z3317,(R (R Z7447 u28 28) u101 101),Z3317,Z3317⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4946,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1564,Z5669,Z1564,Z1564⟩,⟨Z2484,(R (R Z6974 u70 70) u85 85),Z2484,Z2484⟩,⟨Z3753,(R Z7642 u85 85),Z3753,Z3753⟩⟩,⟨⟨(R Z623 u5 5),Z5219,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1822,Z5840,Z1822,Z1822⟩,⟨Z2680,(R (R Z7108 u28 28) u85 85),Z2680,Z2680⟩,⟨(R u69 Z4268 69),(R Z7801 u116 116),(R u69 Z4268 69),(R u69 Z4268 69)⟩⟩,⟨⟨Z943,Z5365,Z943,Z943⟩,⟨Z2031,(R (R Z6777 u77 77) u116 116),Z2031,Z2031⟩,⟨(R u57 Z2947 57),(R Z7303 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4564 69)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5513,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2253,(R Z6867 u116 116),Z2253,Z2253⟩,⟨Z3372,(R Z7484 u116 116),Z3372,Z3372⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4983,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5696,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,(R (R (R Z6999 u28 28) u70 70) u116 116),Z2507,Z2507⟩,⟨(R (R u69 Z3988 69) u76 76),(R (R Z7677 u85 85) u101 101),(R (R u69 Z3988 69) u76 76),(R (R u69 Z3988 69) u76 76)⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z5255,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨Z1845,(R Z6714 u70 70),Z1845,Z1845⟩,⟨(R u126 Z2803 126),Z7163,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R u69 Z4340 69),(R Z7839 u101 101),(R u69 Z4340 69),(R u69 Z4340 69)⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5401,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2068,Z6803,Z2068,Z2068⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7347 u77 77) u101 101),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R u69 Z4660 69)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5560,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2276 107),(R (R Z6889 u70 70) u85 85),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3428,(R Z7516 u101 101),Z3428,Z3428⟩,(R Z4841 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4879 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1391 u123 123),Z5611,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2382 126),(R (R Z6921 u70 70) u77 77),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,(R Z7571 u85 85),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z5015,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨Z1723,Z5763,Z1723,Z1723⟩,⟨(R Z2610 u116 116),(R (R Z7056 u77 77) u85 85),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R u69 Z4080 69),(R Z7737 u28 28),(R u69 Z4080 69),(R u69 Z4080 69)⟩⟩,⟨⟨Z779,Z5316,Z779,Z779⟩,⟨(R Z1894 u5 5),Z6739,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u127 Z2853 127),(R (R Z7228 u28 28) u85 85),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R u69 Z4432 69)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5448,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6828 u85 85),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7405 u101 101),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z163,Z4921,Z163,Z163⟩,⟨Z1464,Z5655,Z1464,Z1464⟩,⟨(R u127 Z2430 127),(R (R Z6947 u70 70) u85 85),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3644,(R Z7619 u101 101),Z3644,Z3644⟩⟩,⟨⟨Z555,Z5052,Z555,Z555⟩,⟨Z1766,Z5819,Z1766,Z1766⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7076 u101 101),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨(R u69 Z4216 69),(R (R Z7764 u28 28) u116 116),(R u69 Z4216 69),(R u69 Z4216 69)⟩⟩,⟨⟨Z884,Z5346,Z884,Z884⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6762 u116 116),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2920,(R (R Z7281 u101 101) u116 116),Z2920,Z2920⟩,(R u69 Z4504 69)⟩,⟨⟨Z1182,Z5488,Z1182,Z1182⟩,⟨(R u107 Z2220 107),Z6851,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3322,Z7454,Z3322,Z3322⟩,(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4954,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1578 u63 63),Z5682,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2490,(R (R (R Z6980 u70 70) u85 85) u116 116),Z2490,Z2490⟩,⟨Z3795,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3795,Z3795⟩⟩,⟨⟨Z654,Z5233,Z654,Z654⟩,⟨Z1827,Z5854,Z1827,Z1827⟩,⟨(R Z2692 u20 20),(R Z7118 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R u69 Z4288 69),Z7809,(R u69 Z4288 69),(R u69 Z4288 69)⟩⟩,⟨⟨(R u84 Z998 84),Z5371,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2041,(R Z6783 u28 28),Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R (R Z7310 u28 28) u77 77),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4580 69)⟩,⟨⟨(R u57 Z1245 57),Z5524,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2257,(R Z6871 u101 101),Z2257,Z2257⟩,⟨Z3378,Z7492,Z3378,Z3378⟩,(R Z4821 u76 76)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4991,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1640,Z5702,Z1640,Z1640⟩,⟨(R u57 Z2521 57),(R (R Z7016 u70 70) u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R (R u69 Z4004 69) u76 76),(R (R Z7691 u28 28) u101 101),(R (R u69 Z4004 69) u76 76),(R (R u69 Z4004 69) u76 76)⟩⟩,⟨⟨(R u7 Z714 7),Z5269,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1851,(R Z6718 u70 70),Z1851,Z1851⟩,⟨(R u126 Z2812 126),(R Z7173 u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R u69 Z4356 69)⟩,⟨⟨Z1028,Z5409,Z1028,Z1028⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6808 u28 28),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R Z7357 u28 28) u77 77),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,(R u69 Z4680 69)⟩,⟨⟨(R Z1337 u94 94),Z5575,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2285,(R Z6894 u70 70),Z2285,Z2285⟩,⟨Z3445,(R Z7524 u28 28),Z3445,Z3445⟩,(R Z4845 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4884 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1422 84),Z5626,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),(R (R Z6925 u70 70) u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z7582 u101 101),Z3545,Z3545⟩⟩,⟨⟨Z493,Z5029,Z493,Z493⟩,⟨Z1731,Z5768,Z1731,Z1731⟩,⟨Z2618,(R Z7061 u77 77),Z2618,Z2618⟩,⟨(R u69 Z4100 69),(R Z7743 u28 28),(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5325,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1931,(R Z6746 u116 116),Z1931,Z1931⟩,⟨Z2878,(R Z7242 u101 101),Z2878,Z2878⟩,(R u69 Z4456 69)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z5452,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2173,Z6834,Z2173,Z2173⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7423 u85 85),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩,(R Z4768 u76 76)⟩⟩,⟨⟨⟨Z261,Z4929,Z261,Z261⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5659,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2459,(R Z6955 u70 70),Z2459,Z2459⟩,⟨Z3651,(R Z7628 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z564,Z5198,Z564,Z564⟩,⟨(R Z1789 u43 43),Z5824,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2667,(R Z7080 u116 116),Z2667,Z2667⟩,⟨(R u69 Z4236 69),(R Z7776 u101 101),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩,⟨⟨(R u84 Z903 84),Z5353,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1987 7),(R (R Z6767 u77 77) u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2927 u116 116),(R Z7294 u77 77),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R u69 Z4524 69)⟩,⟨⟨Z1202,Z5492,Z1202,Z1202⟩,⟨(R u107 Z2230 107),Z6859,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,Z7469,Z3327,Z3327⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4964,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u127 Z1586 127),Z5687,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2499,(R Z6988 u70 70),Z2499,Z2499⟩,⟨Z3824,(R (R Z7665 u85 85) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5245,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1831,Z5860,Z1831,Z1831⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7131 u28 28) u101 101),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4304 69),(R Z7818 u101 101),(R u69 Z4304 69),(R u69 Z4304 69)⟩⟩,⟨⟨(R u84 Z1004 84),Z5377,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2047,Z6788,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7323 u77 77),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4625⟩,⟨⟨(R u121 Z1265 121),Z5528,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,Z6875,Z2261,Z2261⟩,⟨Z3386,(R Z7503 u85 85),Z3386,Z3386⟩,(R Z4830 u76 76)⟩⟩,⟨⟨⟨Z446,Z4996,Z446,Z446⟩,⟨Z1652,Z5712,Z1652,Z1652⟩,⟨(R (R Z2556 u81 81) u97 97),(R (R (R Z7025 u70 70) u101 101) u116 116),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨(R (R u69 Z4024 69) u76 76),(R Z7706 u101 101),(R (R u69 Z4024 69) u76 76),(R (R u69 Z4024 69) u76 76)⟩⟩,⟨⟨(R u7 Z723 7),Z5285,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1862,(R Z6724 u70 70),Z1862,Z1862⟩,⟨(R u126 Z2818 126),(R Z7190 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R u69 Z4376 69)⟩,⟨⟨Z1041,Z5418,Z1041,Z1041⟩,⟨Z2083,(R Z6812 u101 101),Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R (R Z7364 u77 77) u101 101),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R u69 Z4700 69)⟩,⟨⟨Z1341,Z5588,Z1341,Z1341⟩,⟨Z2310,(R (R Z6899 u70 70) u116 116),Z2310,Z2310⟩,⟨Z3470,Z7532,Z3470,Z3470⟩,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4889 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1429 84),Z5632,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2396,(R (R Z6934 u70 70) u85 85),Z2396,Z2396⟩,⟨Z3606,(R (R Z7591 u28 28) u101 101),Z3606,Z3606⟩⟩,⟨⟨(R Z515 u43 43),Z5036,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1750,Z5774,Z1750,Z1750⟩,⟨Z2623,Z7068,Z2623,Z2623⟩,⟨(R u69 Z4116 69),(R Z7750 u28 28),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩,⟨⟨(R u1 Z814 1),Z5330,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6752 u85 85),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7252 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4473⟩,⟨⟨(R u7 Z1132 7),Z5466,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z6841 u28 28),Z2183,Z2183⟩,⟨(R u126 Z3303 126),Z7443,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨Z265,Z4940,Z265,Z265⟩,⟨Z1553,Z5665,Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6965 u70 70) u101 101),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3691,(R Z7636 u85 85),Z3691,Z3691⟩⟩,⟨⟨Z615,Z5206,Z615,Z615⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5830,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2672,(R Z7089 u101 101),Z2672,Z2672⟩,⟨(R u69 Z4256 69),(R (R Z7785 u101 101) u116 116),(R u69 Z4256 69),(R u69 Z4256 69)⟩⟩,⟨⟨Z917,Z5358,Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z6771 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z7298 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4540 69)⟩,⟨⟨(R u84 Z1219 84),Z5503,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6863 u101 101),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3353,(R Z7476 u101 101),Z3353,Z3353⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4969,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1614,Z5691,Z1614,Z1614⟩,⟨Z2503,(R (R Z6993 u28 28) u70 70),Z2503,Z2503⟩,⟨(R u69 Z3914 69),(R (R Z7673 u85 85) u101 101),(R u69 Z3914 69),(R u69 Z3914 69)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5251,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1835,(R (R Z6470 u85 85) u101 101),Z1835,Z1835⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),Z7147,(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,⟨Z4321,(R Z7828 u116 116),Z4321,Z4321⟩⟩,⟨⟨(R u84 Z1013 84),Z5392,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2053,Z6795,Z2053,Z2053⟩,⟨(R u57 Z3033 57),(R (R Z7334 u77 77) u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4640 69)⟩,⟨⟨Z1288,Z5543,Z1288,Z1288⟩,⟨(R u107 Z2270 107),(R (R Z6885 u70 70) u77 77),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3422,(R (R Z7510 u85 85) u116 116),Z3422,Z3422⟩,(R Z4835 u76 76)⟩⟩,⟨⟨⟨Z456,Z5000,Z456,Z456⟩,⟨(R Z1658 u94 94),Z5726,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R u69 Z4040 69) u76 76),(R Z7719 u101 101),(R (R u69 Z4040 69) u76 76),(R (R u69 Z4040 69) u76 76)⟩⟩,⟨⟨Z768,Z5289,Z768,Z768⟩,⟨(R Z1869 u116 116),(R Z6730 u70 70),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2828,(R Z7200 u116 116),Z2828,Z2828⟩,(R u69 Z4396 69)⟩,⟨⟨(R Z1049 u5 5),Z5431,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6818 u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3205 126),(R (R Z7377 u77 77) u101 101),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R u69 Z4724 69)⟩,⟨⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6906 u70 70),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7553 u101 101),Z3491,Z3491⟩,(R Z4861 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4866 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1384,Z5606,Z1384,Z1384⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R Z6918 u70 70) u77 77),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨Z3505,(R (R Z7568 u28 28) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z465,Z5010,Z465,Z465⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨Z2605,(R Z7053 u77 77),Z2605,Z2605⟩,⟨(R u69 Z4068 69),(R Z7733 u28 28),(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩,⟨⟨Z775,Z5305,Z775,Z775⟩,⟨Z1885,(R Z6736 u85 85),Z1885,Z1885⟩,⟨(R Z2850 u63 63),Z7218,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R u69 Z4416 69)⟩,⟨⟨Z1088,Z5444,Z1088,Z1088⟩,⟨Z2151,(R (R Z6823 u85 85) u101 101),Z2151,Z2151⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4896 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1443 u76 76),Z5648,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6941 u70 70),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3613,Z7601,Z3613,Z3613⟩⟩,⟨⟨Z550,Z5045,Z550,Z550⟩,⟨(R (R Z1761 u66 66) u97 97),Z5784,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2655,Z7073,Z2655,Z2655⟩,⟨Z4205,(R (R (R Z7757 u28 28) u101 101) u116 116),Z4205,Z4205⟩⟩,⟨⟨Z864,Z5340,Z864,Z864⟩,⟨(R (R Z1972 u70 70) u101 101),Z6757,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2908,(R Z7278 u101 101),Z2908,Z2908⟩,(R u69 Z4492 69)⟩,⟨⟨(R u7 Z1145 7),Z5484,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2216 107),(R Z6847 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3318,(R Z7448 u28 28),Z3318,Z3318⟩,(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4947,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1565,Z5670,Z1565,Z1565⟩,⟨Z2485,(R (R Z6975 u70 70) u85 85),Z2485,Z2485⟩,⟨Z3754,(R (R Z7645 u28 28) u85 85),Z3754,Z3754⟩⟩,⟨⟨(R Z625 u5 5),Z5220,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1824,Z5841,Z1824,Z1824⟩,⟨Z2683,(R (R Z7112 u85 85) u101 101),Z2683,Z2683⟩,⟨(R u69 Z4272 69),(R Z7803 u101 101),(R u69 Z4272 69),(R u69 Z4272 69)⟩⟩,⟨⟨(R u84 Z952 84),Z5366,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2033,Z6780,Z2033,Z2033⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7305 u77 77) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R u69 Z4568 69)⟩,⟨⟨Z1235,Z5516,Z1235,Z1235⟩,⟨Z2254,Z6868,Z2254,Z2254⟩,⟨Z3373,(R Z7486 u116 116),Z3373,Z3373⟩,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4985,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1637,Z5698,Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z7001 u70 70),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R u69 Z3992 69) u76 76),(R (R Z7683 u85 85) u116 116),(R (R u69 Z3992 69) u76 76),(R (R u69 Z3992 69) u76 76)⟩⟩,⟨⟨(R u7 Z707 7),Z5256,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1846,(R (R Z6715 u70 70) u77 77),Z1846,Z1846⟩,⟨(R u126 Z2806 126),(R Z7165 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R u69 Z4344 69),(R Z7844 u116 116),(R u69 Z4344 69),(R u69 Z4344 69)⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5403,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2070,Z6805,Z2070,Z2070⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7352 u77 77),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R u69 Z4664 69)⟩,⟨⟨Z1322,Z5561,Z1322,Z1322⟩,⟨Z2279,(R (R Z6891 u28 28) u70 70),Z2279,Z2279⟩,⟨Z3430,Z7518,Z3430,Z3430⟩,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4880 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1392 u123 123),Z5612,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2384 126),(R (R (R Z6922 u28 28) u70 70) u77 77),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,(R (R Z7572 u85 85) u101 101),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z5016,(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨Z1724,Z5764,Z1724,Z1724⟩,⟨Z2611,(R Z7057 u77 77),Z2611,Z2611⟩,⟨(R u69 Z4084 69),(R (R Z7739 u28 28) u116 116),(R u69 Z4084 69),(R u69 Z4084 69)⟩⟩,⟨⟨Z780,Z5317,Z780,Z780⟩,⟨Z1924,Z6741,Z1924,Z1924⟩,⟨(R u127 Z2856 127),(R (R Z7232 u85 85) u101 101),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R u69 Z4440 69)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5449,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6830,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7407,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4924,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5656,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z6949 u28 28) u70 70),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3645,(R Z7620 u101 101),Z3645,Z3645⟩⟩,⟨⟨Z557,Z5054,Z557,Z557⟩,⟨Z1771,Z5820,Z1771,Z1771⟩,⟨(R (R Z2663 u116 116) u123 123),Z7077,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨(R u69 Z4224 69),(R (R Z7766 u28 28) u116 116),(R u69 Z4224 69),(R u69 Z4224 69)⟩⟩,⟨⟨(R Z885 u20 20),Z5347,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6764 u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2924,(R Z7282 u101 101),Z2924,Z2924⟩,Z4505⟩,⟨⟨Z1184,Z5489,Z1184,Z1184⟩,⟨(R u107 Z2222 107),Z6856,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3323,(R Z7455 u101 101),Z3323,Z3323⟩,(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4956,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1579 u63 63),Z5683,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2491,(R (R Z6981 u70 70) u85 85),Z2491,Z2491⟩,⟨Z3800,(R Z7653 u85 85),Z3800,Z3800⟩⟩,⟨⟨Z657,Z5235,Z657,Z657⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨Z2719,(R Z7122 u101 101),Z2719,Z2719⟩,⟨(R u69 Z4292 69),(R Z7810 u116 116),(R u69 Z4292 69),(R u69 Z4292 69)⟩⟩,⟨⟨(R u84 Z999 84),Z5374,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2042,Z6784,Z2042,Z2042⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7314 u77 77) u101 101),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4581⟩,⟨⟨(R u57 Z1248 57),Z5525,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,(R (R Z6872 u101 101) u116 116),Z2258,Z2258⟩,⟨Z3382,(R Z7495 u101 101),Z3382,Z3382⟩,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4992,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1642,Z5703,Z1642,Z1642⟩,⟨(R u121 Z2535 121),(R (R Z7022 u70 70) u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R u69 Z4008 69) u76 76),(R (R Z7695 u28 28) u116 116),(R (R u69 Z4008 69) u76 76),(R (R u69 Z4008 69) u76 76)⟩⟩,⟨⟨(R u7 Z716 7),Z5270,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1855,(R (R Z6719 u70 70) u85 85),Z1855,Z1855⟩,⟨(R u126 Z2813 126),(R (R Z7176 u77 77) u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R u69 Z4360 69)⟩,⟨⟨Z1030,Z5410,Z1030,Z1030⟩,⟨(R (R Z2079 u72 72) u103 103),Z6809,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z3120 u123 123),(R (R Z7358 u28 28) u77 77),(R Z3120 u123 123),(R Z3120 u123 123)⟩,(R u69 Z4684 69)⟩,⟨⟨Z1338,Z5579,Z1338,Z1338⟩,⟨(R Z2294 u76 76),(R (R Z6895 u70 70) u101 101),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,(R (R Z7525 u28 28) u101 101),Z3446,Z3446⟩,(R Z4846 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4885 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1424,Z5628,Z1424,Z1424⟩,⟨(R u126 Z2391 126),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z7587,Z3546,Z3546⟩⟩,⟨⟨Z496,Z5030,Z496,Z496⟩,⟨Z1732,Z5769,Z1732,Z1732⟩,⟨Z2619,(R (R Z7062 u77 77) u101 101),Z2619,Z2619⟩,⟨(R u69 Z4104 69),(R (R Z7746 u28 28) u116 116),(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5327,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1937,(R Z6748 u77 77),Z1937,Z1937⟩,⟨Z2884,Z7247,Z2884,Z2884⟩,(R u69 Z4460 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5457,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2175,Z6836,Z2175,Z2175⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7428 u85 85) u101 101),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,(R Z4769 u76 76)⟩⟩,⟨⟨⟨Z262,Z4930,Z262,Z262⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5660,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2461,(R (R Z6957 u70 70) u116 116),Z2461,Z2461⟩,⟨Z3663,(R (R Z7633 u28 28) u85 85),Z3663,Z3663⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5200,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R Z1790 u43 43),Z5825,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2668,(R Z7083 u85 85),Z2668,Z2668⟩,⟨(R u69 Z4240 69),(R Z7782 u101 101),(R u69 Z4240 69),(R u69 Z4240 69)⟩⟩,⟨⟨(R u84 Z905 84),Z5355,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),(R Z6768 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2929 u116 116),(R (R Z7295 u77 77) u85 85),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4528 69)⟩,⟨⟨(R Z1203 u20 20),Z5494,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2233 107),Z6860,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,(R Z7472 u116 116),Z3328,Z3328⟩,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4966,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u127 Z1592 127),Z5688,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2500,(R (R Z6990 u70 70) u116 116),Z2500,Z2500⟩,⟨Z3854,(R (R Z7667 u85 85) u101 101),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5247,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1832,Z5866,Z1832,Z1832⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7132 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4308 69),(R Z7819 u101 101),(R u69 Z4308 69),(R u69 Z4308 69)⟩⟩,⟨⟨(R u84 Z1007 84),Z5380,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2050,(R Z6791 u116 116),Z2050,Z2050⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7326 u77 77) u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4628 69)⟩,⟨⟨(R u121 Z1268 121),Z5529,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2262,(R Z6876 u116 116),Z2262,Z2262⟩,⟨Z3388,(R Z7505 u85 85),Z3388,Z3388⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨Z447,Z4997,Z447,Z447⟩,⟨(R Z1653 u94 94),Z5714,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2560,(R (R Z7032 u70 70) u116 116),Z2560,Z2560⟩,⟨(R (R u69 Z4028 69) u76 76),(R Z7712 u101 101),(R (R u69 Z4028 69) u76 76),(R (R u69 Z4028 69) u76 76)⟩⟩,⟨⟨(R u7 Z725 7),Z5286,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1865 u116 116),(R (R Z6725 u70 70) u101 101),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2821,(R Z7192 u28 28),Z2821,Z2821⟩,(R u69 Z4380 69)⟩,⟨⟨(R Z1044 u5 5),Z5419,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u57 Z2089 57),Z6814,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R (R Z7371 u77 77) u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 Z4704 69)⟩,⟨⟨Z1358,Z5590,Z1358,Z1358⟩,⟨Z2313,(R (R Z6901 u70 70) u77 77),Z2313,Z2313⟩,⟨Z3471,(R Z7533 u101 101),Z3471,Z3471⟩,(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4890 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1431 84),Z5634,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R (R Z6936 u28 28) u70 70),Z2401,Z2401⟩,⟨Z3608,(R Z7593 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z519 u43 43),Z5038,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1752,Z5776,Z1752,Z1752⟩,⟨Z2632,Z7069,Z2632,Z2632⟩,⟨(R u69 Z4192 69),(R (R Z7752 u28 28) u116 116),(R u69 Z4192 69),(R u69 Z4192 69)⟩⟩,⟨⟨(R u1 Z817 1),Z5332,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6753,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7258,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R u69 Z4476 69)⟩,⟨⟨(R u7 Z1135 7),Z5468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R (R Z6842 u28 28) u101 101),Z2185,Z2185⟩,⟨(R u126 Z3304 126),(R Z7444 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z266,Z4941,Z266,Z266⟩,⟨Z1554,Z5666,Z1554,Z1554⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6971 u70 70) u85 85),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3696,(R (R Z7637 u85 85) u101 101),Z3696,Z3696⟩⟩,⟨⟨Z618,Z5210,Z618,Z618⟩,⟨Z1818,Z5833,Z1818,Z1818⟩,⟨Z2674,Z7090,Z2674,Z2674⟩,⟨(R u69 Z4260 69),(R Z7792 u116 116),(R u69 Z4260 69),(R u69 Z4260 69)⟩⟩,⟨⟨(R Z938 u20 20),Z5360,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6772 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z7300 u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4544 69)⟩,⟨⟨(R u84 Z1221 84),Z5504,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u107 Z2240 107) u123 123),Z6864,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3355,(R (R Z7477 u101 101) u116 116),Z3355,Z3355⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4977,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5693,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2504,(R (R Z6994 u28 28) u70 70),Z2504,Z2504⟩,⟨(R u69 Z3966 69),(R (R Z7674 u85 85) u101 101),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5252,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1836,(R (R Z6546 u28 28) u101 101),Z1836,Z1836⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R Z7158 u101 101),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,⟨(R u69 Z4324 69),(R Z7833 u101 101),(R u69 Z4324 69),(R u69 Z4324 69)⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5394,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2055,Z6797,Z2055,Z2055⟩,⟨Z3071,(R (R (R Z7337 u77 77) u85 85) u101 101),Z3071,Z3071⟩,(R u69 Z4644 69)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5544,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2271 107),(R Z6886 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3424,(R Z7511 u85 85),Z3424,Z3424⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨Z457,Z5002,Z457,Z457⟩,⟨(R u1 Z1663 1),Z5730,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7044,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R u69 Z4044 69) u76 76),(R Z7720 u101 101),(R (R u69 Z4044 69) u76 76),(R (R u69 Z4044 69) u76 76)⟩⟩,⟨⟨Z770,Z5290,Z770,Z770⟩,⟨Z1873,Z6731,Z1873,Z1873⟩,⟨Z2829,(R Z7203 u85 85),Z2829,Z2829⟩,(R u69 Z4400 69)⟩,⟨⟨Z1076,Z5433,Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R (R Z6819 u28 28) u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),(R Z7378 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4734 u76 76)⟩,⟨⟨Z1372,Z5594,Z1372,Z1372⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6907 u28 28) u70 70),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R (R Z7555 u101 101) u116 116),Z3498,Z3498⟩,(R Z4862 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4876 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1389 u123 123),Z5609,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2377 126),(R (R Z6919 u70 70) u77 77),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,(R Z7569 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z485,Z5013,Z485,Z485⟩,⟨Z1713,Z5750,Z1713,Z1713⟩,⟨(R Z2607 u116 116),(R Z7054 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R u69 Z4072 69),(R Z7734 u28 28),(R u69 Z4072 69),(R u69 Z4072 69)⟩⟩,⟨⟨Z777,Z5310,Z777,Z777⟩,⟨Z1888,Z6737,Z1888,Z1888⟩,⟨(R Z2851 u63 63),(R Z7221 u101 101),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R u69 Z4424 69)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5446,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6824 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7390 u77 77) u116 116),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4899 u76 76),Z141,Z141⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6942 u70 70),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3632,(R Z7612 u101 101),Z3632,Z3632⟩⟩,⟨⟨Z551,Z5048,Z551,Z551⟩,⟨(R (R Z1762 u66 66) u97 97),Z5786,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2658,Z7074,Z2658,Z2658⟩,⟨(R u69 Z4208 69),(R Z7759 u28 28),(R u69 Z4208 69),(R u69 Z4208 69)⟩⟩,⟨⟨Z873,Z5342,Z873,Z873⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6758 u101 101),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2913,(R Z7279 u101 101),Z2913,Z2913⟩,(R u69 Z4496 69)⟩,⟨⟨(R u7 Z1146 7),Z5485,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2217 107),Z6849,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3319,(R Z7449 u28 28),Z3319,Z3319⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4949,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1574,Z5680,Z1574,Z1574⟩,⟨Z2487,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2487,Z2487⟩,⟨Z3756,(R (R (R Z7646 u28 28) u85 85) u101 101),Z3756,Z3756⟩⟩,⟨⟨Z652,Z5223,Z652,Z652⟩,⟨Z1825,Z5845,Z1825,Z1825⟩,⟨(R Z2688 u20 20),(R Z7113 u85 85),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R u69 Z4276 69),(R (R Z7806 u101 101) u116 116),(R u69 Z4276 69),(R u69 Z4276 69)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5368,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2036,(R Z6781 u85 85),Z2036,Z2036⟩,⟨(R u121 Z2961 121),(R (R Z7308 u77 77) u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4572 69)⟩,⟨⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2255,(R Z6869 u101 101),Z2255,Z2255⟩,⟨Z3375,(R Z7489 u85 85),Z3375,Z3375⟩,(R Z4814 u76 76)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4987,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1638,Z5699,Z1638,Z1638⟩,⟨(R u57 Z2512 57),(R (R Z7003 u70 70) u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R u69 Z3996 69) u76 76),(R Z7688 u28 28),(R (R u69 Z3996 69) u76 76),(R (R u69 Z3996 69) u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5260,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,(R Z6716 u70 70),Z1848,Z1848⟩,⟨(R u126 Z2807 126),(R Z7168 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R u69 Z4348 69),(R Z7846 u116 116),(R u69 Z4348 69),(R u69 Z4348 69)⟩⟩,⟨⟨Z1025,Z5405,Z1025,Z1025⟩,⟨Z2073,(R Z6806 u85 85),Z2073,Z2073⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7354 u28 28) u77 77),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R u69 Z4668 69)⟩,⟨⟨Z1328,Z5563,Z1328,Z1328⟩,⟨Z2280,(R Z6892 u70 70),Z2280,Z2280⟩,⟨Z3441,(R Z7520 u116 116),Z3441,Z3441⟩,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4881 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1393 u123 123),Z5615,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2386 126),(R (R Z6923 u70 70) u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,(R Z7577 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5017,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1726,Z5765,Z1726,Z1726⟩,⟨(R Z2612 u116 116),(R (R Z7058 u28 28) u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R u69 Z4092 69),(R Z7741 u28 28),(R u69 Z4092 69),(R u69 Z4092 69)⟩⟩,⟨⟨Z800,Z5320,Z800,Z800⟩,⟨Z1925,(R Z6742 u101 101),Z1925,Z1925⟩,⟨(R u127 Z2862 127),(R Z7234 u85 85),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R u69 Z4448 69)⟩,⟨⟨Z1115,Z5450,Z1115,Z1115⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6832,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7413 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4925,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5657,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6950 u70 70),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3647,(R (R Z7621 u101 101) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z559,Z5195,Z559,Z559⟩,⟨(R Z1787 u43 43),Z5821,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7078,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨(R u69 Z4228 69),(R Z7770 u101 101),(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩,⟨⟨(R Z887 u20 20),Z5350,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6765 u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2925 u116 116),(R Z7288 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4508 69)⟩,⟨⟨Z1191,Z5490,Z1191,Z1191⟩,⟨(R u107 Z2224 107),(R Z6857 u101 101),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3325,(R Z7466 u116 116),Z3325,Z3325⟩,(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4961,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1580,Z5684,Z1580,Z1580⟩,⟨Z2495,(R Z6983 u70 70),Z2495,Z2495⟩,⟨Z3821,(R (R Z7654 u85 85) u101 101),Z3821,Z3821⟩⟩,⟨⟨Z663,Z5239,Z663,Z663⟩,⟨Z1829,Z5857,Z1829,Z1829⟩,⟨Z2735,(R Z7128 u28 28),Z2735,Z2735⟩,⟨(R u69 Z4296 69),(R Z7813 u116 116),(R u69 Z4296 69),(R u69 Z4296 69)⟩⟩,⟨⟨(R u84 Z1001 84),Z5375,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2044,Z6786,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7320 u77 77) u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4584 69)⟩,⟨⟨(R u57 Z1253 57),Z5526,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,(R Z6873 u101 101),Z2259,Z2259⟩,⟨Z3384,(R Z7501 u85 85),Z3384,Z3384⟩,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4994,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1649,Z5705,Z1649,Z1649⟩,⟨(R u121 Z2538 121),(R (R Z7023 u70 70) u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R (R u69 Z4012 69) u76 76),Z7698,(R (R u69 Z4012 69) u76 76),(R (R u69 Z4012 69) u76 76)⟩⟩,⟨⟨(R u7 Z719 7),Z5274,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1857,(R Z6720 u70 70),Z1857,Z1857⟩,⟨(R u126 Z2815 126),(R (R Z7178 u28 28) u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R u69 Z4364 69)⟩,⟨⟨Z1032,Z5413,Z1032,Z1032⟩,⟨(R (R Z2080 u72 72) u103 103),Z6810,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z3121 u116 116) u123 123),(R (R (R Z7360 u28 28) u77 77) u116 116),(R (R Z3121 u116 116) u123 123),(R (R Z3121 u116 116) u123 123)⟩,(R u69 Z4688 69)⟩,⟨⟨(R Z1339 u94 94),Z5584,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,(R Z6896 u70 70),Z2295,Z2295⟩,⟨Z3447,(R Z7526 u28 28),Z3447,Z3447⟩,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4886 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1425 84),Z5629,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2393 126),(R (R Z6927 u70 70) u77 77),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,(R Z7588 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z499,Z5033,Z499,Z499⟩,⟨Z1734,Z5771,Z1734,Z1734⟩,⟨Z2620,(R Z7063 u77 77),Z2620,Z2620⟩,⟨(R u69 Z4108 69),(R (R Z7748 u28 28) u101 101),(R u69 Z4108 69),(R u69 Z4108 69)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5328,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6749,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2885,(R Z7248 u28 28),Z2885,Z2885⟩,(R u69 Z4464 69)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z5461,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2177,Z6838,Z2177,Z2177⟩,⟨(R u126 Z3301 126),(R Z7430 u85 85),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨Z263,Z4935,Z263,Z263⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z5661,(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨Z2463,(R (R Z6959 u70 70) u85 85),Z2463,Z2463⟩,⟨Z3670,(R Z7634 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z602,Z5203,Z602,Z602⟩,⟨(R Z1791 u43 43),Z5826,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2669,Z7084,Z2669,Z2669⟩,⟨(R u69 Z4244 69),(R Z7783 u101 101),(R u69 Z4244 69),(R u69 Z4244 69)⟩⟩,⟨⟨Z908,Z5356,Z908,Z908⟩,⟨(R u7 Z1992 7),(R (R Z6769 u28 28) u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2930 u116 116),(R Z7296 u77 77),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R u69 Z4532 69)⟩,⟨⟨(R Z1205 u20 20),Z5497,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z6861 u116 116),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3351,(R Z7474 u101 101),Z3351,Z3351⟩,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4967,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5689,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2501,(R Z6991 u70 70),Z2501,Z2501⟩,⟨Z3866,(R Z7668 u85 85),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5248,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1833,Z5869,Z1833,Z1833⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7135 u28 28) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4316 69),Z7824,(R u69 Z4316 69),(R u69 Z4316 69)⟩⟩,⟨⟨(R u84 Z1008 84),Z5390,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2051,Z6793,Z2051,Z2051⟩,⟨(R u57 Z3020 57),(R (R Z7332 u77 77) u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4632 69)⟩,⟨⟨(R u121 Z1274 121),Z5530,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u43 43),(R Z6879 u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3390,(R (R Z7506 u85 85) u101 101),Z3390,Z3390⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨Z452,Z4998,Z452,Z452⟩,⟨(R Z1654 u94 94),Z5715,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2570,(R Z7037 u77 77),Z2570,Z2570⟩,⟨(R (R u69 Z4032 69) u76 76),Z7717,(R (R u69 Z4032 69) u76 76),(R (R u69 Z4032 69) u76 76)⟩⟩,⟨⟨Z758,Z5287,Z758,Z758⟩,⟨(R Z1867 u116 116),(R Z6726 u70 70),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,(R Z7196 u101 101),Z2825,Z2825⟩,(R u69 Z4384 69)⟩,⟨⟨(R Z1046 u5 5),Z5423,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u57 Z2100 57),Z6815,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3202 126),(R Z7372 u77 77),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R u69 Z4712 69)⟩,⟨⟨(R (R Z1363 u28 28) u155 155),Z5591,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6903 u70 70),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3472,(R Z7546 u101 101),Z3472,Z3472⟩,(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4891 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1433,Z5636,Z1433,Z1433⟩,⟨Z2403,(R Z6937 u70 70),Z2403,Z2403⟩,⟨Z3609,(R (R Z7595 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z5040,(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨Z2633,(R Z7070 u85 85),Z2633,Z2633⟩,⟨(R u69 Z4196 69),(R (R Z7754 u28 28) u101 101),(R u69 Z4196 69),(R u69 Z4196 69)⟩⟩,⟨⟨(R u1 Z823 1),Z5334,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1961,(R Z6754 u28 28),Z1961,Z1961⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7259 u101 101),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R u69 Z4484 69)⟩,⟨⟨(R u7 Z1137 7),Z5471,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R Z6843 u28 28),Z2186,Z2186⟩,⟨(R u126 Z3305 126),(R Z7445 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z267,Z4942,Z267,Z267⟩,⟨Z1555,Z5667,Z1555,Z1555⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z6972 u28 28) u70 70) u85 85),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3726,(R Z7639 u85 85),Z3726,Z3726⟩⟩,⟨⟨(R Z620 u5 5),Z5214,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1819,Z5835,Z1819,Z1819⟩,⟨Z2677,(R Z7097 u28 28),Z2677,Z2677⟩,⟨(R u69 Z4264 69),Z7798,(R u69 Z4264 69),(R u69 Z4264 69)⟩⟩,⟨⟨(R Z940 u20 20),Z5361,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z6773 u77 77) u101 101),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R (R Z7301 u77 77) u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4548 69)⟩,⟨⟨Z1223,Z5506,Z1223,Z1223⟩,⟨(R (R u107 Z2241 107) u123 123),Z6865,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3357,(R Z7478 u101 101),Z3357,Z3357⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4979,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5694,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2505,(R (R (R Z6995 u28 28) u70 70) u101 101),Z2505,Z2505⟩,⟨(R (R u69 Z3976 69) u76 76),(R (R Z7675 u85 85) u101 101),(R (R u69 Z3976 69) u76 76),(R (R u69 Z3976 69) u76 76)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5253,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z1837,(R Z6578 u101 101),Z1837,Z1837⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R Z7159 u101 101),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,⟨(R u69 Z4328 69),(R (R Z7835 u101 101) u116 116),(R u69 Z4328 69),(R u69 Z4328 69)⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5395,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2056,Z6799,Z2056,Z2056⟩,⟨Z3079,(R (R Z7343 u28 28) u77 77),Z3079,Z3079⟩,(R u69 Z4652 69)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5546,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2273 107),(R Z6887 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3425,(R Z7512 u28 28),Z3425,Z3425⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨Z458,Z5004,Z458,Z458⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7047 u101 101),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R u69 Z4056 69),(R (R Z7721 u101 101) u116 116),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩,⟨⟨Z771,Z5293,Z771,Z771⟩,⟨Z1874,(R Z6732 u77 77),Z1874,Z1874⟩,⟨Z2832,Z7204,Z2832,Z2832⟩,(R u69 Z4404 69)⟩,⟨⟨Z1077,Z5435,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6820 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z7383 u77 77) u101 101),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,(R Z4736 u76 76)⟩,⟨⟨Z1373,Z5595,Z1373,Z1373⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6909 u70 70),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3500,(R Z7559 u116 116),Z3500,Z3500⟩,(R Z4863 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28231 ok28231)
