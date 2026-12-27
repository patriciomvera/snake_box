import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s12193 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 12684992669) (lf 16040845503) (lf 1053962166686449754)) (node (lf 5570256915) (lf 8634058124478159274122) (lf 3449251) (lf 5570256915)) (node (lf 11476967587) (lf 630813) (lf 1035913683048071196) (lf 11476967587)) (node (lf 3154468903) (lf 16175177901) (lf 131948912312378) (lf 3154468903))) (node (node (lf 13221601413) (lf 5570601027) (lf 3449251) (lf 13221601413)) (node (lf 99516339626131) (lf 132505178595529) (lf 9328918604) (lf 99516339626131)) (node (lf 15369347237) (lf 15772475619) (lf 981879282807242796) (lf 15369347237)) (node (lf 16174686383) (lf 16040911023) (lf 109956800544840) (lf 16174686383))) (node (node (lf 7379382255801213173892) (lf 1630279) (lf 3359031) (lf 7379382255801213173892)) (node (lf 18143619768329) (lf 5704933445) (lf 1026904284635856920) (lf 18143619768329)) (node (lf 8486322024707295297670) (lf 108203214782563847118798918) (lf 98962489573428) (lf 8486322024707295297670)) (node (lf 12148170915) (lf 1859795) (lf 119853210615884) (lf 12148170915))) (node (node (lf 1695889) (lf 44535120437257) (lf 3391845) (lf 1695889)) (node (lf 846764701413228684) (lf 6107586587) (lf 8486367050803601473564) (lf 846764701413228684)) (node (lf 129204361732267) (lf 66527500738633) (lf 1080963973644025910) (lf 129204361732267)) (node (lf 11437512784544503578646) (lf 2023607) (lf 119853210615892) (lf 11437512784544503578646)))) (node (node (node (lf 1204359) (lf 12953575607) (lf 135255903944894) (lf 9127657480)) (node (lf 14161191059) (lf 5436465227) (lf 3187075) (lf 14161191059)) (node (lf 8338730055520019054755) (lf 14967038159) (lf 8855491083462813499420) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 62129856929895) (lf 1035933474257207360) (lf 16040468655))) (node (node (lf 188423) (lf 15235326147) (lf 3277077) (lf 188423)) (node (lf 99516339626117) (lf 131955422724240) (lf 9328918612) (lf 99516339626117)) (node (lf 125906229502117) (lf 15772442787) (lf 1080958476085788716) (lf 125906229502117)) (node (lf 16174686381) (lf 1153054011731837136) (lf 109957605916744) (lf 16174686381))) (node (node (lf 1155211) (lf 127007083520195) (lf 3350935) (lf 1155211)) (node (lf 720660063086346376) (lf 12618104422856248672278) (lf 810733699934355484) (lf 720660063086346376)) (node (lf 96768164659336) (lf 1108016365720846502) (lf 8855401024664405458996) (lf 96768164659336)) (node (lf 819754100241744018) (lf 2040053) (lf 125351037239372) (lf 819754100241744018))) (node (node (lf 927837190414745734) (lf 14027399305) (lf 3391851) (lf 927837190414745734)) (node (lf 2080595991) (lf 122060489244826) (lf 85767544733724) (lf 2080595991)) (node (lf 1053936882281627786) (lf 1630363545429098538) (lf 119852807847994) (lf 1053936882281627786)) (node (lf 1107989974220161174) (lf 2039929) (lf 126450683084884) (lf 1107989974220161174)))) (node (node (node (lf 1597587) (lf 175926223028272) (lf 17249018097) (lf 10067181590)) (node (lf 12013756563) (lf 14966989007) (lf 83572212531224) (lf 12013756563)) (node (lf 10773132750418740527108) (lf 6913040483) (lf 94564442914860) (lf 10773132750418740527108)) (node (lf 12819226791) (lf 132507192058031) (lf 1035933474257272896) (lf 12819226791))) (node (node (lf 1237127) (lf 8338874188302428700867) (lf 3260709) (lf 1237127)) (node (lf 47832447000599) (lf 5839151123) (lf 83567984459800) (lf 47832447000599)) (node (lf 10846928735012479320070) (lf 1603338648727339044) (lf 1080958476085887020) (lf 10846928735012479320070)) (node (lf 16174686353) (lf 1153054011597390000) (lf 117653516222540) (lf 16174686353))) (node (node (lf 1155085) (lf 127008023044291) (lf 3178821) (lf 1155085)) (node (lf 85772310036618) (lf 9076798001593970114710) (lf 819740900531290140) (lf 85772310036618)) (node (lf 11812520072) (lf 9076870067985174806694) (lf 100062001201206) (lf 11812520072)) (node (lf 99517816152213) (lf 8121147479) (lf 136347495694412) (lf 99517816152213))) (node (node (lf 14026940557) (lf 120410416439491) (lf 3457393) (lf 14026940557)) (node (lf 106113677893777) (lf 745557) (lf 1080949679992700956) (lf 106113677893777)) (node (lf 1351104630041640972) (lf 1071986469458690218) (lf 6443139130) (lf 1351104630041640972)) (node (lf 1414164371814629418) (lf 25233924200) (lf 1035953265466703956) (lf 1414164371814629418)))) (node (node (node (lf 4630814725) (lf 1153027620231151776) (lf 3195139) (lf 108864805060676)) (node (lf 46732801155093) (lf 16040714443) (lf 5637767175) (lf 46732801155093)) (node (lf 15369281699) (lf 15504023779) (lf 94563637755948) (lf 15369281699)) (node (lf 62126769446957) (lf 131407411994831) (lf 1035933474257371200) (lf 62126769446957))) (node (node (lf 13490004101) (lf 97926090784102505085681668) (lf 3309867) (lf 13490004101)) (node (lf 819738705199775878) (lf 14430134419) (lf 1035911484024651800) (lf 819738705199775878)) (node (lf 12282355879) (lf 1099004218327990436) (lf 864790090944610356) (lf 12282355879)) (node (lf 3691421747) (lf 2007267) (lf 126450682986572) (lf 3691421747))) (node (node (lf 702640716170477700) (lf 44535120453701) (lf 3277139) (lf 702640716170477700)) (node (lf 88521223397517) (lf 16644751512) (lf 1035913683047759900) (lf 88521223397517)) (node (lf 58827831894059) (lf 66528037642343) (lf 1035927976699134006) (lf 58827831894059)) (node (lf 9002857884217955877012) (lf 2040055) (lf 1080990361923141708) (lf 9002857884217955877012))) (node (node (lf 14027071633) (lf 981897982089117834) (lf 3252619) (lf 14027071633)) (node (lf 2617548835) (lf 794701) (lf 1035913683047972892) (lf 2617548835)) (node (lf 8707655931444491223180) (lf 16175177963) (lf 1080981565829988410) (lf 8707655931444491223180)) (node (lf 12953559213) (lf 2007229) (lf 1080990361923141716) (lf 12953559213))))) (node (node (node (node (lf 1138821) (lf 1564735) (lf 140753999085790) (lf 1035953265466703968)) (node (lf 10134659219) (lf 44535388921925) (lf 3473785) (lf 10134659219)) (node (lf 11476983971) (lf 1826911) (lf 1080949679992864796) (lf 11476983971)) (node (lf 7449468971) (lf 15906676909) (lf 900825484228100160) (lf 7449468971))) (node (node (lf 13221666949) (lf 13356277955) (lf 3482023) (lf 13221666949)) (node (lf 86321931657349) (lf 132505178546321) (lf 117657073008724) (lf 86321931657349)) (node (lf 12148056197) (lf 15504007363) (lf 94564443127852) (lf 12148056197)) (node (lf 132504104607919) (lf 8855513644349823500462) (lf 109957605851208) (lf 132504104607919))) (node (node (lf 221195) (lf 56630687899719) (lf 3522871) (lf 221195)) (node (lf 1261025489527685128) (lf 5704933397) (lf 1080947480969609240) (lf 1261025489527685128)) (node (lf 11879637157) (lf 108203214782563847118798886) (lf 1080962874132234292) (lf 11879637157)) (node (lf 12148170899) (lf 1859763) (lf 1026940568519524428) (lf 12148170899))) (node (node (lf 1433739) (lf 110514274869385) (lf 3457381) (lf 1433739)) (node (lf 846763051944411276) (lf 6107521051) (lf 8855301932278463594524) (lf 846763051944411276)) (node (lf 129204227498147) (lf 66528037642313) (lf 105558753935418) (lf 129204227498147)) (node (lf 11437512780695877238806) (lf 16577781975) (lf 1026940568519524436) (lf 11437512780695877238806)))) (node (node (node (lf 1204363) (lf 12953575599) (lf 2105593) (lf 882780300735184904)) (node (lf 10403111059) (lf 5436465223) (lf 3219847) (lf 10403111059)) (node (lf 1351717) (lf 122610177982670) (lf 810742496564248620) (lf 1351717)) (node (lf 11745452199) (lf 132507192090855) (lf 981890277923520576) (lf 11745452199))) (node (node (lf 319495) (lf 13624729795) (lf 3490073) (lf 319495)) (node (lf 702645114753925252) (lf 1728595) (lf 136348770959444) (lf 702645114753925252)) (node (lf 125905692565637) (lf 8634112179769926238370) (lf 8855401020266358947884) (lf 125905692565637)) (node (lf 106114751766673) (lf 1153054011731837104) (lf 1035937872303784008) (lf 106114751766673))) (node (node (lf 1269899) (lf 118211393167559) (lf 3440961) (lf 1269899)) (node (lf 1269787) (lf 12618104419007622332438) (lf 810733701276532764) (lf 1269787)) (node (lf 11812520100) (lf 1071983720075411622) (lf 1035926877187604532) (lf 11812520100)) (node (lf 169328347856932) (lf 2007269) (lf 126450683084876) (lf 169328347856932))) (node (node (lf 9731940489) (lf 936859236700815496) (lf 3441003) (lf 9731940489)) (node (lf 53330676293657) (lf 122060489179290) (lf 85768350040092) (lf 53330676293657)) (node (lf 1053937981793255562) (lf 1630361895557480490) (lf 6443073594) (lf 1053937981793255562)) (node (lf 1107986125593821334) (lf 206716307161192) (lf 128649974775892) (lf 1107986125593821334)))) (node (node (node (lf 1597603) (lf 175926223028256) (lf 17249018049) (lf 10738270240)) (node (lf 14161240211) (lf 16040730831) (lf 85771235721244) (lf 14161240211)) (node (lf 10773348923200854310916) (lf 7181475939) (lf 864785692092792876) (lf 10773348923200854310916)) (node (lf 16040452263) (lf 16175194319) (lf 1080969471202066496) (lf 16040452263))) (node (node (lf 1368199) (lf 55530236715075) (lf 3309861) (lf 1368199)) (node (lf 100615582834835) (lf 102157552558725185994768402) (lf 864774697781821464) (lf 100615582834835)) (node (lf 10847144907794593103878) (lf 130307497681093) (lf 98961684119604) (lf 10847144907794593103878)) (node (lf 132504104607889) (lf 811059) (lf 119852807913548) (lf 132504104607889))) (node (node (lf 86321394720901) (lf 7896134315035445444742) (lf 3227973) (lf 86321394720901)) (node (lf 119857170497674) (lf 14430052505) (lf 8486322014807327686684) (lf 119857170497674)) (node (lf 11812503688) (lf 62129454243941) (lf 981884780365381686) (lf 11812503688)) (node (lf 1098981675319574692) (lf 8121147447) (lf 1035953265466703948) (lf 1098981675319574692))) (node (node (lf 11879456905) (lf 129206509461699) (lf 3482023) (lf 11879456905)) (node (lf 106113677861009) (lf 745549) (lf 1116978477548535836) (lf 106113677861009)) (node (lf 97318390243469) (lf 1071986469458493610) (lf 125351037141050) (lf 97318390243469)) (node (lf 1414164371814629402) (lf 140754200477940) (lf 1053967664244621396) (lf 1414164371814629402)))) (node (node (node (lf 9463472261) (lf 1153027620096835744) (lf 3260675) (lf 936856481612562500)) (node (lf 46732801187861) (lf 14966972615) (lf 9060384844) (lf 46732801187861)) (node (lf 125905692565667) (lf 15772459235) (lf 94564443062316) (lf 125905692565667)) (node (lf 11879702701) (lf 16040943823) (lf 1080969471202164800) (lf 11879702701))) (node (node (lf 10268844169) (lf 125907571876035) (lf 3391789) (lf 10268844169)) (node (lf 963853893275631750) (lf 14698569923) (lf 981868287690965016) (lf 963853893275631750)) (node (lf 15503581351) (lf 9003074083391570215076) (lf 8412580087702768582708) (lf 15503581351)) (node (lf 3959857203) (lf 2023651) (lf 128649974677580) (lf 3959857203))) (node (node (lf 774698310208405636) (lf 40136939708425) (lf 3342675) (lf 774698310208405636)) (node (lf 88521223348365) (lf 16644636824) (lf 1080949679992553500) (lf 88521223348365)) (node (lf 58827831861283) (lf 62129454243913) (lf 1080963973643927606) (lf 58827831861283)) (node (lf 1098981675319459988) (lf 16712130775) (lf 1117019159478976588) (lf 1098981675319459988))) (node (node (lf 14027202705) (lf 1053955576127045770) (lf 3375481) (lf 14027202705)) (node (lf 2885984291) (lf 794653) (lf 8855401011470265925660) (lf 2885984291)) (node (lf 8707709976289488486540) (lf 15906726117) (lf 119853210615866) (lf 8707709976289488486540)) (node (lf 12953559197) (lf 1941693) (lf 1080992560946430036) (lf 12953559197))))) (node (node (node (node (lf 1204357) (lf 35738356244535) (lf 140753999085758) (lf 1080990361923141728)) (node (lf 10403094675) (lf 5436448843) (lf 3506553) (lf 10403094675)) (node (lf 12013887651) (lf 14967070935) (lf 1116978477548699676) (lf 12013887651)) (node (lf 11879702695) (lf 1080994218402152620) (lf 105558754033728) (lf 11879702695))) (node (node (lf 13221798021) (lf 13624713411) (lf 3514795) (lf 13221798021)) (node (lf 99516339658901) (lf 131955422773448) (lf 119856096297044) (lf 99516339658901)) (node (lf 15369412773) (lf 15504007331) (lf 1026915279752036396) (lf 15369412773)) (node (lf 12953460909) (lf 1657386792662138960) (lf 1035937872303718472) (lf 12953460909))) (node (node (lf 352267) (lf 98530627489893313900199942) (lf 3359035) (lf 352267)) (node (lf 10268893321) (lf 5704818709) (lf 8486276978811053899804) (lf 10268893321)) (node (lf 11879637129) (lf 108203214755541699262988326) (lf 98962489638964) (lf 11879637129)) (node (lf 12282388643) (lf 1728691) (lf 1035947767908483148) (lf 12282388643))) (node (node (lf 1695883) (lf 114912455614601) (lf 3359079) (lf 1695883)) (node (lf 846764701413179532) (lf 122610245066955) (lf 900805692481929244) (lf 846764701413179532)) (node (lf 783720904639398026) (lf 1925227) (lf 105559559241786) (lf 783720904639398026)) (node (lf 855784546461073558) (lf 16577781943) (lf 1035947767908483156) (lf 855784546461073558)))) (node (node (node (lf 1335435) (lf 12819292335) (lf 2105585) (lf 891787499989942280)) (node (lf 12013723795) (lf 14027448523) (lf 3416479) (lf 12013723795)) (node (lf 55528894275619) (lf 6510223393) (lf 94563100737580) (lf 55528894275619)) (node (lf 12819226795) (lf 16175194347) (lf 105559559405632) (lf 12819226795))) (node (node (lf 581639) (lf 14161633475) (lf 3195163) (lf 581639)) (node (lf 810731505810817156) (lf 5839167571) (lf 136348770959456) (lf 810731505810817156)) (node (lf 125906229436549) (lf 1876069) (lf 981879283209945132) (lf 125906229436549)) (node (lf 12953460881) (lf 1085498367919390896) (lf 1080973869248577608) (lf 12953460881))) (node (node (lf 1400971) (lf 127007486189767) (lf 3522881) (lf 1400971)) (node (lf 85232590831888008332066826) (lf 14967038151) (lf 8486313007608072929308) (lf 85232590831888008332066826)) (node (lf 96768164659336) (lf 1108012517094375590) (lf 1080962874132398132) (lf 96768164659336)) (node (lf 169328347856916) (lf 2007221) (lf 128649974775884) (lf 169328347856916))) (node (node (lf 10805715085) (lf 1663051) (lf 3457387) (lf 10805715085)) (node (lf 88521223381137) (lf 120410617757850) (lf 1026906483658948636) (lf 88521223381137)) (node (lf 1417261) (lf 131407411962059) (lf 126450682921018) (lf 1417261)) (node (lf 1107989974220062870) (lf 206716307161192) (lf 131948912312404) (lf 1107989974220062870)))) (node (node (node (lf 7158066364012550996100) (lf 175926222913568) (lf 17248952513) (lf 114360618450986)) (node (lf 7748434236364146507923) (lf 13893198023) (lf 85771235786780) (lf 7748434236364146507923)) (node (lf 11611185315) (lf 6778806339) (lf 864785692898099244) (lf 11611185315)) (node (lf 16040583343) (lf 16175194287) (lf 981890278326222912) (lf 16040583343))) (node (node (lf 1630343) (lf 55530505183301) (lf 3211559) (lf 1630343)) (node (lf 118209782161559) (lf 14698602707) (lf 8412580072309605793816) (lf 118209782161559)) (node (lf 12282290339) (lf 1099008066820260036) (lf 98962489425972) (lf 12282290339)) (node (lf 8855301943827497320592) (lf 1666396739890462770) (lf 6443139148) (lf 8855301943827497320592))) (node (node (lf 95118293082253) (lf 8486430125394151096454) (lf 3293511) (lf 95118293082253)) (node (lf 1286173) (lf 16644751560) (lf 85767544586268) (lf 1286173)) (node (lf 1400875) (lf 66527500755045) (lf 100062001266742) (lf 1400875)) (node (lf 1098981675319574676) (lf 7986798647) (lf 1080989262411497548) (lf 1098981675319574676))) (node (node (lf 14026940553) (lf 129207314800843) (lf 3359091) (lf 14026940553)) (node (lf 88521156264080) (lf 745501) (lf 981870486714220572) (lf 88521156264080)) (node (lf 6936768500368374268044) (lf 1062978719843958954) (lf 126450682986554) (lf 6936768500368374268044)) (node (lf 1414162721943142426) (lf 2105581) (lf 1080989262411497556) (lf 1414162721943142426)))) (node (node (node (lf 10000343173) (lf 4765294659) (lf 3293443) (lf 936857581124190278)) (node (lf 83418980732527781374738436) (lf 16040714439) (lf 9328820300) (lf 83418980732527781374738436)) (node (lf 12148121765) (lf 15369789635) (lf 1026915279751970860) (lf 12148121765)) (node (lf 106114751783085) (lf 16040943791) (lf 8486529200181396406336) (lf 106114751783085))) (node (node (lf 13490069641) (lf 125907571875973) (lf 3391797) (lf 13490069641)) (node (lf 963870385950048390) (lf 14698569875) (lf 1026904284635758616) (lf 963870385950048390)) (node (lf 15503646887) (lf 1099008066820014244) (lf 900818887158333492) (lf 15503646887)) (node (lf 3959873587) (lf 2023635) (lf 131948912214092) (lf 3959873587))) (node (node (lf 1187979) (lf 57729796874311) (lf 3359063) (lf 1187979)) (node (lf 720662262378037388) (lf 1794139) (lf 864776895462899740) (lf 720662262378037388)) (node (lf 90067113590792198824411146) (lf 66527500755017) (lf 981884780768084022) (lf 90067113590792198824411146)) (node (lf 1499191) (lf 2023655) (lf 1117024657037197388) (lf 1499191))) (node (node (lf 5570207763) (lf 1053962173398212746) (lf 3408249) (lf 5570207763)) (node (lf 2886000675) (lf 696397) (lf 981870487116922908) (lf 2886000675)) (node (lf 8707709974640019669132) (lf 15906726061) (lf 125351037239354) (lf 8707709974640019669132)) (node (lf 12685058221) (lf 140753864851644) (lf 1080981565830070358) (lf 12685058221))))) (node (node (node (node (lf 1335429) (lf 35738356244527) (lf 140753998954686) (lf 1080992560946430048)) (node (lf 12013707411) (lf 5167996997) (lf 3539321) (lf 12013707411)) (node (lf 15235113123) (lf 14967070927) (lf 8486529180390187106332) (lf 15235113123)) (node (lf 12819243183) (lf 1957999) (lf 105559559340096) (lf 12819243183))) (node (node (lf 7231862348606289805445) (lf 14161584323) (lf 3547567) (lf 7231862348606289805445)) (node (lf 99516071190661) (lf 114912791167120) (lf 9060483156) (lf 99516071190661)) (node (lf 15369281669) (lf 15772442819) (lf 1035922479140995116) (lf 15369281669)) (node (lf 11879686289) (lf 1657386792662138928) (lf 1080973869248512072) (lf 11879686289))) (node (node (lf 614411) (lf 118210990497987) (lf 3391803) (lf 614411)) (node (lf 10805780629) (lf 1761367) (lf 8855211860285916020764) (lf 10805780629)) (node (lf 11879620745) (lf 1108016365720846534) (lf 1080962874132299828) (lf 11879620745)) (node (lf 12282388627) (lf 1108019663920054450) (lf 1053962166686400588) (lf 12282388627))) (node (node (lf 1695879) (lf 13490495625) (lf 3457383) (lf 1695879)) (node (lf 2214846491) (lf 122060489244874) (lf 900805693824106524) (lf 2214846491)) (node (lf 1053937981860438154) (lf 1630363545429098570) (lf 5637767226) (lf 1053937981860438154)) (node (lf 1107989974220161190) (lf 16577650871) (lf 125351037239380) (lf 1107989974220161190)))) (node (node (node (lf 1335443) (lf 105565935550638) (lf 2105537) (lf 936823496263729160)) (node (lf 14161207443) (lf 14027448519) (lf 3383707) (lf 14161207443)) (node (lf 55528894341157) (lf 1859683) (lf 94563637608492) (lf 55528894341157)) (node (lf 16040452267) (lf 16175194343) (lf 1026926274868314176) (lf 16040452267))) (node (node (lf 1122439) (lf 15235375299) (lf 3277083) (lf 1122439)) (node (lf 1237015) (lf 5839151171) (lf 702645110390882328) (lf 1237015)) (node (lf 1368103) (lf 1603338648727339076) (lf 1026915279752134700) (lf 1368103)) (node (lf 16174817457) (lf 1153054011731607728) (lf 1080973869248675912) (lf 16174817457))) (node (node (lf 1663115) (lf 127008023060679) (lf 3547567) (lf 1663115)) (node (lf 120407060603027) (lf 122609976533143) (lf 819740899725983772) (lf 120407060603027)) (node (lf 11141415048) (lf 1108016365720617126) (lf 100061195894838) (lf 11141415048)) (node (lf 169328347742228) (lf 8121147495) (lf 131948912312396) (lf 169328347742228))) (node (node (lf 11879456909) (lf 99739700883462732043010058) (lf 3285391) (lf 11879456909)) (node (lf 106113677893785) (lf 794715) (lf 1035913683047907356) (lf 106113677893785)) (node (lf 26941055131685) (lf 1071986469458690250) (lf 119852807913530) (lf 26941055131685)) (node (lf 9076653868811560468630) (lf 25233924214) (lf 136347495694420) (lf 9076653868811560468630)))) (node (node (node (lf 2483200005) (lf 1153027620231151792) (lf 3162371) (lf 11409358890)) (node (lf 1220629) (lf 14966972619) (lf 100064886947894) (lf 1220629)) (node (lf 12148056227) (lf 7181492323) (lf 900814489111822380) (lf 12148056227)) (node (lf 1450033) (lf 16040943847) (lf 8412697187890150195264) (lf 1450033))) (node (node (lf 1122313) (lf 55531042054213) (lf 3260715) (lf 1122313)) (node (lf 118209782145171) (lf 14430134467) (lf 981868287690899480) (lf 118209782145171)) (node (lf 15503515811) (lf 1099008066820260004) (lf 864790090139303988) (lf 15503515811)) (node (lf 1466419) (lf 2023669) (lf 125351037141068) (lf 1466419))) (node (node (lf 95118293049477) (lf 1646665) (lf 3244363) (lf 95118293049477)) (node (lf 2214830107) (lf 14362935448) (lf 85768349892636) (lf 2214830107)) (node (lf 58827831877675) (lf 57731273498697) (lf 1026920777310175286) (lf 58827831877675)) (node (lf 1098977826827436180) (lf 7986667575) (lf 1117018059967332428) (lf 1098977826827436180))) (node (node (lf 11879587985) (lf 129207314768067) (lf 3391859) (lf 11879587985)) (node (lf 105563922038928) (lf 794709) (lf 85768350105628) (lf 105563922038928)) (node (lf 8707709976289488486564) (lf 1071985919098699946) (lf 131948912214074) (lf 8707709976289488486564)) (node (lf 12953559221) (lf 2105533) (lf 1053968763756265556) (lf 12953559221)))) (node (node (node (lf 11074084997) (lf 5033730115) (lf 3326211) (lf 11074084997)) (node (lf 99516071190675) (lf 16040845519) (lf 9060483148) (lf 99516071190675)) (node (lf 11611185285) (lf 15369789603) (lf 1035922479140929580) (lf 11611185285)) (node (lf 12953460911) (lf 16040911055) (lf 8855464081656258527296) (lf 12953460911))) (node (node (lf 13490135177) (lf 109964384813188) (lf 3473717) (lf 13490135177)) (node (lf 1253401) (lf 981902380672499858) (lf 1080947480969510936) (lf 1253401)) (node (lf 127005875298467) (lf 1892455) (lf 98961684267060) (lf 127005875298467)) (node (lf 12282405043) (lf 2023603) (lf 136347495596108) (lf 12282405043))) (node (node (lf 1433745) (lf 44535120453641) (lf 3318163) (lf 1433745)) (node (lf 846764701413228692) (lf 6107586635) (lf 864776896805077020) (lf 846764701413228692)) (node (lf 90068884478223274941366282) (lf 66528037642341) (lf 1035927976699232310) (lf 90068884478223274941366282)) (node (lf 11437512784544503578662) (lf 2023639) (lf 1080981565829988436) (lf 11437512784544503578662))) (node (node (lf 1812127763) (lf 1053962173196812426) (lf 3424633) (lf 1812127763)) (node (lf 11208532131) (lf 696349) (lf 1026906483659112476) (lf 11208532131)) (node (lf 8707709976289488437388) (lf 16175177957) (lf 126450683084858) (lf 8707709976289488437388)) (node (lf 12685058205) (lf 16577847487) (lf 8855491115348650704982) (lf 12685058205))))))
set_option maxRecDepth 524288 in
private def p12193 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ae0d5817e8c071864311444f86ba180a0c5c1210679040e081818b02d509be091844e843f087c13742ad87a20ab232dc1ff0cb504a60fe81288ceb029432f462b881a19d2022c18b0c55010e021804508d51a1e1b583ee89770f0c1a644b786360dec19b42cb860a195a156c2ad059512be25782f105fa12da257c4bb05ea12ba037c06f02e606d2167c3e7059e07aa342c325002903fe07f81408d0703bc0fd840f043104c624183f081f303e4098468182ae1882099c1810265186623e843d0a39115e1f583b508f50d3e18c8336839f10f40e7434b869e0eec1a5420784ae0b52019c3dd006507c610381f088a70dfc19a426184be098430c43d987060ff2019c03500660e3c1a743c9806a00cc144c319069901ae1ec83c88037006c035804084df0a24141826f0472114c22b467f86420dda239c40d08e519f61cc8321068d19ee1f08404875f08bc1e343ad875a0fd41d7436d81d6084c1f8429985320db4117827a806300c405d800b00d119d61c783dd080512b61e783ea89570f9c1e344a5846e128e189832e84ab02d41f382d304a912861f082090ce9095615a82e704aa0b4224bc23506c20cba24ac389062e0d9a249c23b047a0052094c049009a0e0c094817c882704740ed40b18162104c25682f70955110e1ee84428923080c202441387b20fce20983f285d70bfc180849c816302c41754463892a0bf4249430386f2118a175c4a905570bf425040b185f6125c027804b0cfa19ec17b82ef09221294311866f05d60bb423d84a306060aac1eb80b08cfb0bdc24a467b8092012c07045dd8132177233cc0490096038a24bc2f7092d19de18983308943128417b849c8ceb103c203467383fa19ca0bdc1f9009201340bd442783c2109c1f64463809e0134231417b834a05ea339c11d02f919c61e981e107de109e21384868c9f0f34327466f809e012c15a82ec81c307ec07780e08cdb03bc10c466b8092012c0704105820a041c1e3401f803e0102314c3130c5119a631383ec8ccf0e9c21184828ccb084c311466384f20dda330c32307ca0f1a05ec08b0179095614a82548cbf06fc0ff81d480b701bc02d465d86220cc232dc0a503a9196608e81d28caf0ad417442558456095232ac37f0761194e09481d88ca307dc09281da8c9f07dc1fe464d837e075a325c415035e086a323c47d07dd11fe20a83fc88970c7c18e80148427112c109446b837607d2023c047008a01c21b5c47f08d50a460d2821680e30c4c1b5405980e2008402c407980f20a42247c32106dd123615a82e68917022c068409181220342244c3290c9511d60ff81d288e70e4c201446f837e074a236c39b0805119e18d833488cb0de4231c38d06e5117e0188068843b061c323402d843a00b2147c28f054d113e0508117002906560ca820e848b02742148418832b0654201417987be100a0bac17907f605d2114c06d00b507b61148227078d07960f283bf03d904c6015813082bf01140af40cd80860332016c02d048909be023826e8877123421d440b8912102a226c44f0899116e239846c88b311cc233444988e6118a1dac48f076910ce247846485671124159441f88be10ca20ec46f0839105e2458416876b11d41da42b388b60aca20ec4590565000620f80008837107400044198836000220bc4190001102e20b80008553013415443c98792102a132c03504c909e60278278866f0f2c19b41d7879a075a0ecc3cd03b109ee027827a84ff013c13f4141806605020b5c04d02d50596026816482cf01340b3462b809a18aa0b4c04d02d1095601a8254817b00c405e4041805e010205dc03101750cd61e58334867b0f2c19e433987960ce219dc3cb067507561e681d483b70f340ed41d3879a074a1f9c3c907e5034602580d084a700d4129461f8066187a325c327002902e601880b8886f006c0358058885f10dc217464981660252316c04d0c59191e03d8291852201a2322c1a100d110a6237842880ef01dc034447980660614034427d809e0a5c13e4477891a11dc1da443988be10e2229c47908a51206225821482bb01140ae4447891a111a21bc46f086d112e225847f890211fa321c1bb039904e609c81e68c83050c0f345db8bb6072a31fc1bb039518f61aa86288c77176c1f64133805603f4099428d809e0a34034405b8092016a02cc04900b110b6245842c88e301342384469891a11a2238c18d02cd034e025808b01a5108e21184708c7304942eb46378096034a221c40d071e1012213c4270885117605a81ea888b1174222462f837617761f781cd0bb711f421ec48d0879108623f842108960842208c3c908220fca2ecc0eb0425110624784408a3b06e40e6442b8a5e0be428e4425884a10aa22ec48f08f50f5e247845c8593003c008832a81630f5c05882c887730ee431742a9831a0592152c23900021144244841680c30a9403082a88817102c1f94281809e0a5411582808baf0f340fb81d28ba7174c1a9c5d706a60d7c2ed45d78bba0d542ec45d38bae17541ac85d286170a6c167830a8c6b103c0fc83fc81eb018407a406780ca019c00a463380ee06d2318c3cd024a0cf2132c28f04ca094a317c1fb07f918b60c781668c57040c0b2462987da0cc4313c47d08c31234230462587a20fba311c3d307dd18860de820503e1187e081818b0281) (ReplayFast.packedGroup 6 0x1c640a842ab855612a417c849c888b188c222862088c70124026867285d70bac231472b809201341fa83f702f91c6608e81b48cff013c026867e8c770efc1e1834689af04f40a844d580c602c410744bb877e12ea1a6c13d069a0f0c0f344a587ba0c8438c4451823a1a72176c2ed09ae0bdc26a42ed85f60bfc2b840d181a20bb2205c36109490ece0fe811d02ed05e6182817885e709b436942b387a618ec27542398766072a000c2210816000422882b305e608e2394c2b30001084e1e982128e4f0c24239472585f216e2391c395075516de2db85e68e430a8c1d8471f87ca07ba34dc1bb02ae07d2108c2050c4208440aa869a8e3b01540bf471b810e0052148c40f03f20824148449184220e1c2484719872e0d1a38bc3e905b51c56090829f87060cda03bc29f00ed19a61ee83970691129633484a48db30ef436c43a387460a7c2034713831e05aa216c13d029507ce21680cc820b04140b241e3820a0aa2015c1bd03e500a6014802b03c50d161aa83448037006c0a4470186fe1c02388c10b0bb5146617b85188e1f1b8400a809f03a91a9e35385188d6b0c8c128834c85d3022c168422f87820ba4176822f0d6909e614b82788e1b07dc23744a7824a11ba224c3130892116c25383308e170094112448d860a1232083c16702ca041c1b74709871a0eaa32ec38d06e1186e1f482d8893f06ec0f9425b84b6186a24dc49f05ee0be424d462783760ed2256c65d0c4e12b2360c40d0cf5077e0de820503bd129e360810b02aa05da24fc49f05fa129a36dc10502d51a760ff86da8c9707dc325412d83fe04b227ec2ff0d390bd627e82f48e0f0e0c0c5411b8706046a382c32304a519660fe86588e070f741d084048e031b2422146ff866a13b4249421384260fb203bc18900ed171e10580688793071c0e283e507920c6436684930b8e0a9a0cec17f02fa06740b541ab80aa06aa37ec04b009e0bb237dc0b303d50e460d0839107591be61e183bb03d11bde09a81088deb15142a545a18b420bdc17e85a282370c7c08d8336815b008c05646f3863e1bba378c16f04211bbe1bf8336844b013c11246ed85ee0be42c246d5819e1b52255c2b509551bae08081688117022c05c4225844a005213dc18d02d508b6116827880cf0af406780670d6a0bb2033c2e705d209ec067806685270ec414983aa8dd30f9415383c68dcf088c370408f811e0f1a372c33707860c7418f81d90dc7028400a46e18382070c00a42a7838a1b82149c293054d1b860e380148dbf0f9c15c81c7078d1b7631b80e28db702940ed46d9878a079a043c08701120f1a36bc1c703cd03b607680688dab0af417440038016000a24bc313092d02f605e80de8da70c4c1b34619870a193a098c10f0c320ecc09845518d9e074a001c003015a19e2140c55505fa154213ec27d0501153e17b82f90a9d1b461f183c70d0b0c8c34246b1864a1ac2098c13106611a9620a86a48d9f045c09180148d9b0f9409e832304920d3222ec3e708b9198615b86608d871b0c2f346cb85ee16da210c35f08411b26206838f0c560eac10e83a88263112409843a7874e05bc36046c58d8a0fc2323c3d30c8d1b1e0d882a307591b1631386768d870bf42e441cd837202640e6421583320852290c2ef05ee1482360c31306d116de17c85b68d7f0e141fe44f789ee17aa35ec2b70d1d1aee0928338825b02a409681d88d73099c0a740218452008407146b783320e9a2f7c23d0671174617e85ce8a8b0bdc17c853e8a83151417e85408b7f174417b82f90b7d17462f782fd0ba11ad614b827a8b770be42dd46b387260a841d446b1826e0d32357c319067117061f285c08d5b0dfc1a746ab86fe0cf22e0c24f0699085607582148453037c11480e28b67001c009823e8b5317042d945a18b420be42d4466b824e0cf2210c1990841157617882f70ab9178618b838906d1150e17c854281ef017407b866a85030a0427f406d81be038c03680f68b8f049c19c455387ea1012296c3e5027a0c641a4429d869a0d2414e82528a0b14b4179851a887710ec23e44ff81720b4227bc2f905de171a279c387075513b618f8119066d137e26f84f305f2141226fc30105f61742265c4cb05f20bec27644dd89ba161c18084de89bb0be417d84dc8997172418084fe899313242a083010995132617c82fb099113d62a982ef0aa90bd627a82ef05ea13da27ac5e105f613d2210c42107d917962f282f30b7116d633484a28b6716cc17982ef0b691aa62dc82f90bd116ce2d982f90bc1178e2f182ef0bcd13f617f84fc8b870bc417e85c28c030bc417b860089fb0bc417b84fc8c8f06e423b86468b830bc417e82f70b811a9e17b851a89a30bdc2684433886611ea31ec311079e18f21eac1b907aa0ed2352c1af042d1a8e1f281ea8d43043c2edc5db0c4519160d88644894b0d84252469f821e13ae0dc81ca875f08b41d744e989d61a7427482f909ed1a7617d83010b6913ae17e82f705fe13aa34dc19702ed1a661aa84ac8d2f06a4348432b845e0caa34ac203042110de0a9843702fd1a4e115829504f51a4609081768bb706e42ed468f87be0f1a0e7c1cf07dd1996102866488d7032c235448189020fba346c13d06951a2e207840288af0c5c1e784568d0f0f3c34384948d130d6425646198bb60fc20e7c1cf08f9)) (q (ReplayFast.packedGroup 6 0x7940a7403784de0d7c075806f097e17b42ef85470b26189423e84870aee10f4226863f0bb2042c101803680df01bc17b854c80df0bdc2fe858109860f442f0402584de0d7c01284fb07a20f9409e81c705561b3401f814f023e131c28184d70616065c13c80d10a121bac26d84e3036a055c240807b061a1852012c07704de0f9409e81c705561b3401f814f023e135c185819700de06d4319807b04f20d7c012859305ee166a012c35f004a18942ef82f70bf900960e382ab007e053c08f8649021611f4243843d089a02bc0db82a7004a072c2a340af8d2a079a012c47b07ae11f422380a3004a032406e826b015e032c12082ad0a5615242ff869b0af10c2e1f28187031217d20e3c1c70df509be36586c2812b033c04a40eb87ca19d40ff81bf0556197c004846f027a09bc0f586b5017501de0fd82ab00ed030e1f482f90ba500de3128485084a0f44366813d055603ac2408197029a00dc01c80c3054e02bc38f41e583ca1b3409e83e5007200f415381e703d6083422f41e5849a0e7c34640d1827a0f9410484a1069a079436c86d706161a4c06845a3827a170209ac135022e053a283c1230e5d123e2f882ff0a0d101617b85ac810b0214055439983ee1a92171c27706dd0a561cc867d052a123a0c6c40d071a0de40c68698843b0b8c038418d831a08721d1c3a308091396079825a8603139418082fb0b45139e1af836689cb139c17c84e489ab082426a85c68dc30f7c18486e68da307ec03b449b829e052c03980408117022c0364431829610c40a7425b8936096a15dc49b05750a1e24d8286823f126c08f412b893604aa367c49b0e25101e24d84068c8b126c32244538936114a342c49b0d091b2624d86d08d7b126c39a428d89360a32344c49b0e151a0e24d86e88897126c225467b89361c022e3c49b0b8d19ae24d870e8cc7126c33540ed893603b20cec49b0339089624d82248cbb126c37042a789360a9a324c49b0d9d124e24d849280f3126c03c426f893609ba034c49b00d1005624d801488db0e040194409864e1af21dec0cb05950eee085867686770e1c19d42cd87c2102213cc13d0cd108b6166834a831b0634083822d03c5087623282790cb9023e24d8379071a10341d483290606023c1b7821d07761a62172c49b07c219ec10e840280ef126c1f08076845b0ef411682e508d918be1ee83970aa6152a2d3c2fd0b4d122624d84888aa3126c2a8461d8936045c3678327057509e6193827886530de4194460f84121a0a306c49b01521b8a046c08d0175178604c862e8b9f0e2435b426186b20982278c125096d0f3e170872886230814378862084c30f3c1c4831084bb0e241d2425b8b8e101a0c7c25d0c1e096c30e410586de0dd40c7810484bb098412e860c8127024c114428387120a0c1d240098022002432f826f08dd104e345820e85cb0b9414b822c86d3092431d42bb878e0a1e15e82bb002906061f6847d08d20c440b7836882bf118423484a3050e125207ec0fd0302057a1fcc1fd08250d9e1fc84f105f6173a04ac2bd01290a0e141836686d71a241b585e0805f00bc00e871a8c830c9c13b837687ef01ac16c40778942082403b4329881a1c22095c3830256046c2494163821618fa0a4c16306521bda01dc03b0291062e0e3864880b30fdc1fd81a9024212dc1d5820107ee0fec090818b0caa046c02c454b872e123a048c09104020bd2266c2f909dd016602c864082570cd4225812b0679047e08a811f002902461008090868b0f3c1a243f985f20c04281402b840a00aa173c54b05f61332048c2b507f20fdc182817901220a641734091856a0b2c048868e8917122c32b428b871a05e212fc3970cc5097612e825e800b003c00241ab83f606aa019c033088500b6145802c8d33103437f43e387c61a62334c3210cd11ad61f186b48cbb0de432e446786f6119a0fcc3df0e4d06760ff86e480cf07e40ce4005800a019a019c0330d911ace20686b28d2f0e0c34b410182020aa2390c737088519b60d680f10435101e207840688e70dfc3904307860e11ca333c1fb0cd90f6609f81088623199c1f6425984b20c420f2c13d03c90d5e1e583d886230c441ab83408d230e0c0fc81a50d211c4e034830707361a2a320c71302e911de0c8814088130824320440780ee101a19dc203081103ce079873886630dec19d4255837a11da11cc30504a9043e0878461087a08e419845f5893a0d222eac5d505fa17d239cc1ad0435114e1e181c7038a124c22946e7873e100a03bc40f0432085c03b8404806b00d43734007800e003c05547378322083a39ac0a901421a120cac195080d1cce0ab85e08e4700fc0a946ff871a10120d0c40d03421c8a335c6ff09da112c249866a8e6307dc0ed45ef863217ba397c1bf014e075a396c0a903b11c66127868c8d330c8c12883468ce707f408e846e8c8307dc0df870d0c82085a2e2c2fd0b89194e1fa83fb042d182e0fe81c30142194a1adc38906b60e92254c37d06dd02f605e80c8893b0f0c1dd81e688ff0e0c090834e886707ec23f433b86360cea047c40307760dba016c25900590236046808e886300bc03980688763080402a80e480eb06c41d8807502a50ece1c081a907650d1634c843306220d12214c4290861097e12f82590c15018e17f83010b710176031805d029e) (ReplayFast.packedGroup 6 0x59c30081570185059e27b81570ade0bbc2b840e9849e035c07481198aba13d2074c3dd0d6200dc1e983eb08fa120c2238469084601d407482f70c020bc406186810b2903a60ff80f7006e13dc2f180e9021604641c383a6823307fc08c40e987a600dc31484f681af0f7412782b501d1003e32e800e80b3016417a84dd05da0f4c16e8205037a0fb4109847d08f6111c22086210056035c0ef4109802a192409b81090c5a0d22049c3c7010e024a099c3dd081e1a2c203821b073e06b426a4037804a00dc0c3406383f603bc05e4037806e018c1af85b706be049e17e82f70b9100de0998037044e08b423f84e9024e0f4c1f786030bb611f404b810b088e0d3c1fd82290196059c17b82fd0b9a146c34d856a82cf059c0e5c5bb0bd5059e0b382f90d4e1a6c2b341678a461a6c2b84133806e089c23f8319055604940b986bb069e08ec1fd81d90396183409b81090266059a113c22700c504ce1ee813281670bf405984b883970aac01b8173024a075c1e5806306b2072c18c8127069e0fec0ec80ab07ba021a007c66b001e15420f9c40f07be13920ebc12502e6075c0e9809f0481018e03180ae82e70f0c0e081c309261aea02dc17300b5029e09180a70e6104ce1d08348824f049c2f740e9860a0ba432b40d78266078407480d700fe07cc21a41b78296187c0bb415185420e4c1d6406380c60dfc0a884e8832b170c2f141938b520c140ca41918ae6155c2f985250d02163a0a8c0370556198c00882ac81ff09a41d6406380c6080c1aa826e818f06bc0a9815101fe064c0c881b680c718ac15585a9060a0f741838025030e13a41c7803700c6191439083ad018e09241328005029a042c32485db045909361bf83cb086508b62a28540830f153c14041798276048c08b80ea82870ad436a84fe827707fc23a81db0152197208cc3e30c7618340ec40eb83fe183432e81d4818f0aac1a583ad027603aa04dc443071e0f74390820f06920d2c0c383910646093c132815080c70e3c22182ab035e082c07583ac80b3050c0bc4037823200dc031809b00b20932031c119006e0d8c18040378b4200dc1558063018e0dfc092819d0dde0f0c09640c7823209e2031c35d0232018c13584f880ef147c2c4811f0ad901661ac85a6806f168408c836306ba00dc03b811900b2031c100838106ba0d8411685f0818f08041c080c7045b10340d481210e3a0a4a063c11904a5016603b8119004a08b402c81a902421a5c30f814a80ef01dc2d0409b8b560d642d6407786ba046404d82790dea0d741b18119006e009408c840d06ba0a7430185db02161bbc18782e5018e01da172c6ef06fe0ee214ec55905ee157a13cc35d06c217c4129c2f704a5026e1ae811905ce0464116835d06c6009413c8037053a01dc1e986030bb60fbc04d847d090e131426c84e1088e11341884077823217dc2c88077023e15d214ec37f09da06bc2ed810b029606840a042798ab20bfc269422d86ba0d842474223824a1a7210cc22d0af907a6294811f0aed079617b81b18c0e166c2b08531023e160208cc5a106c6046405741798aaa0bec267411982320aac33d414385fe134208cc11900f5047e0ab8444823316841b183610baa10341c781790b5102ce1e980b2818f0b0c32340b383721772056c0c70431009605683e9004a0b6203bc51706ba149a03ac5210a0900960128077036201d4093811903f20f84155837f081a114c0f280b3038e07a40a1811f0ca901d603b802500ea07e20d8c3e9015a0b5203ac37f03620e4c151840d055601d40344077804a01dc08c812705560c641f083cb04460f2413c42238556009433d85a106c602ba03bc02507c204f405686af00ee088a144c0870155088e18c828904460a720d8c40d05560ea417283aa815b06c405681f9844e02ba0d8c30b004a0aac20681f9054601a40d884728533123414c8178861702b41f482db047216a2151c20d072a1b02056c02507c202b409e82890d2612342d4424187f6198a113c3590407090410140af815e041617b85d0815b0f9c1e582ab06360dec25b846705461c5427680ad0d12089c082430186ba00da056c12702320052044c089015900de01b85f880c70c041ae806285e7183432f42ad800a16a2151c3cb06361b7a13cc2bb0b510796155849308960cd20e5c1cb03c909ae17e84ee849b0bf42d24025849a1b0c126802506aa080a129c361089d0936365802506aa090617b8724845b0bdc2b942038b960bf42f441e58a020bfc2f441cb85f613320dbc4150ca60eaa08fc20d01d70a84151806881bb06fc05d808303a903461a5834905361c12061c2f105ee15ea012c025018604f41c7822d0c55030e0618024819309341a540c3827a0f94155838f0c56110c106834906960c8c14d82530d8e01a203dc3e905a90096137802506aa0d7c30283e905f20d4a01bc2f70c09009601284e704dd0096137835f06c200942d7826f06c20d7c202402581d609bc1af807b04de0d7c09e8025049e12ec22e8719070e168c1908037015f17b417c85bc806f09bc1af8025006e026405782f70b0102be321843f05ee16a422d860705e6123201bc35f05ee130a012c26f06aa0d7c01280c30c09009613783610b420094137835f05f60bfc2f64025804a09bc27382ab0da200da03dc5430a9901de09e82ab00df))) (q (q (ReplayFast.packedGroup 6 0x6c1f4803505b5006e00d8071006e0f4c01683eb08fa111c21e861b010200dc0454081825a0314343836b04da12340614071806e0f4c01683eb08fa00040388031010211a404881e505ee14542cc87330ac9024628985930b221ccc2b14081824a035a03dc0d105b501c601b83d307d611f421e811905ee01c429c401b806e0f4c01683eb09061164000812108fe04441e9801a80e30734259402d87d2186c0008037005a0dfc27681690c2e0dfc06182db060a1b543378662805b048423f809100e10006016807b0002186c0598081006e0bdc260812b0af902062cf808100621674343826d05e212342cb40b3805a01ec00080b30c46120c211847d006e0f4c2da831301d200c417b81b1058209542bf80f18b9e1442074c62308fa00dc1e985b500b20c4c17b82c104aa14d2059c02d00f600041e980b300620bdc18980370d8a06c42cc851507120602059c3d3006e0fac17b847d087a02ca03dc07b0c3502ee17b8586816714e434f8514805b00b40938000805b186c0008037016600c431183d300b216d43148313090602440b6812f0406188c241842308b20f4c163810500320e241b5825d068203ec074802c80b3188c23d83d300b102ce311847d07a6102c21e85a1006a022e059822c810300dc1e983eb08fa10f425a81cd0a7501c60d48381036d01660dc80f08003022c311847d088e064430d80010062022c038803707a618a42da80190c4611f423480470626120c211844708c20b1c09680ff0b42016404080ba81ff095c01b86290b6a006403d80ff018904b629386810ae903fe2e7868704ba148c177821e80f70f7c206819280e3163c01b83d307d611f423484470a26158c0ab807100f6059a045c001006200dc09680ff0b4204cc3118487089a120c211845908fa111c230811d03fa0f4c2da84970b72022c2de8381042202ea07fc037000200c409680ff026712f42f3836d040a15ca07fc2570c46120c211803107a600dc31485b5003203fc2d486a9015e0b74343821f04b903fe07f8482825f06a41c0840d09e61122096c3d30b1e164418983eb08fa120c23084690846128c2c284970b0603fc141859281ff04740fe81a907660e04224861f070e03fc0a640818c4611ec220847d088e0f4c0de802b088a056c12a802901020f3a095c11f040a0db4297400187a6186c01b83eb08fa10f422380010256064401b83d307d611ec220847d08d2111c21e8461058e128c33b81290a161a0429941298d3e04a2095c58f0a261a7c29b407b84da1232000c0370c36046400085b7058e0f4c1f5847d08c219dc251816d08f611042348447087a01ec094c019008e0c4c1e981b90a3a04343238029044201f420d84190872107416f82e10da601c4015818302b900062db825707a60fac23d844108fa11a421e8461058e0c4c02384a30cee08b400c83d3037214740868647005201f400041198b0a0be42c640d782520e0c19b83c301ad02ce0dc851d01660b0c22b401b815e006c101407b80f614f2088c47f02420804383838302361ae40db8109830a0502074c111083e115206bc12d03390346094860b0255026e1c48495050a0e9200dc31706d60e2413081550686065c0ba812f0035022e1c4825906b500260ff8008810f103414540058022001203dc497081614fa02cc233062a0cba018c03100b21144274407982fe05f40cd816a80b31c5c01886730c3600d606b85a8806300c401a822309d101461cf825a806b00c4092834f07f6129c18c86bb079a0f7402886510c7202c40438023006a03a405540518e2e0f7401883190d7608ec092834f07f6129c19f803700b216a407b8173011500c603c83e5027a014401886750a0e071c1c7834905d61a12018c1bf07ca04f40f5838f0c560a8c1a582cf05360344363803080f3014403c8051071e0f743158721013601ec068407983ee02c40d7864b0d4a0e3c315820b00f20eb205dc237046a159a045c1ff01160f0415e86490e5a042203dc38f08861c84107834b00be0e44127828e80a301ec05d867500a20d9a05ec30903e502ee03d83e5037e04f40f3820900f606fc1f2813d03d6014408c80bb002202f208cc1bf079a198405ec0bd06cd03c618985b505820ed203dc07b00a203b60d882f7018b164c2ad81e90bf502de33782b50d9102d60df83e5027a07ac1e680b70cc2192204ac3bb0d39022e0ff80f7079a0f1c19186bd03b2022c04a864880bb0f3435f405180ba01440df813d08ba02d205ec1ff01ee05e203dc40f0c310146028805d80ba01ea030c487089a120c211819909221ada028c0b500a207dc058840f0dc207ca028c05d016a0f742d0833f006e01640ff865b014a1a741e281c1038619e4085812302f20944028848d060a08941688061018a063a028c03701861b7408c807500a20f4c0b8843b07d502d638b805d817a06fc1f2813d03ce1b3410480b5007e141c0e3813500ba005205ac61b017a06fc1f2813d03ce1c64200813d037e0f940f585a3064a02d40f382090d9a03b40ff80f705e503b60df83e5027a07ac24582f4817b13a40ff80bd016205e4191824901d30f742038347041610041cf806901e204ca05ec4e903fe0f74074803f014a196c1e182d30cf205e41248347073e0e8407680bc81d313a4074861a82cf06f4340815703ea08742c540c380ea) (ReplayFast.packedGroup 6 0x4ec1fc80a90d3a0704005801d048e0164008400b800e13a41f4811d0d3a0b62003c0070026002c25383fb0c61002e00983e1000e049432681bf08ea0f3401181ed001608fc17581d68017004c0df8007094e0f341f081ed024a1934011801f00c611d41fd8025001e08fc14480ab010a002c041822f04ce054c01886b30c8900c63198041095d007e27880068027001c092800f096e0002003c01f000e00c41c583790cfe00ca003c013022e001c02f81bf079a00d402e85a8806b017c1f484e90cea0b62009c05f037e11d427440118b520a1c01e4009806a013424482e30029001e00f837900be06fc1e683e10606001c08b812300a200242744007803e017c0df864d08ea004c1f0840d071a100c18182a3000e0594232829700d21b1c00840138c9a0f8434c8303071a0a8c1bc81bf079a141c04f803500a201140f181070026117401d82be80bf019400f800f000210341c683cd00bd019600f800f00020fa41c68379081a0ea416a86c7011e0684146403b860609d4322803b00d1018e1f0820d027101462448015075e0dbc1ba839d02c9007e00f81bf079a13a433a81ff08ea01441f2813d0d4600c40f380dd0642040405a86610956019412f405180a2007c0df84e908ea042c0128063095a0652031c5e505e21712028c01f07c206fc2748475022e197c05480a10cea0fa41e6805105b20176255832b0919014623a81ff001e0f3407b861c803f003c00084e9003e003c1ee8397064219fc031817906a2004c1158051055218ba00fc00f09d2035400083650b5202bc0c3826f03f2080c16e83f10c7a11f423d848700e2042c2238441089a017434e801e80c70c841cb83dd008a0dc439b855280c302ec2c2405f87be021c0c6840280bb0f4c33281bd088a081401581df0ce2108402dc0e700fe033421780fc803f007c17c802f85fa15c200fc50d0ad60854258401d805e126c00f801c80b3099c017404f809e08ac0bc403f831206d201ec277046100be0a98109029d007e02f814080230b5c16d83db0821003e20782cd007e07dc20780b100b6003c336801f035e1a940a885c6801f00440fb83dd005e047400781250162016c1e6803d018e103c35f401180220fda00fc1f7081e00bc08e800f024a0172008c0b1005e003c08b8123024a01ac1e68011002a03ac32e82b90d1e01d4164401183ee02c4207805b0022091c15b80b905a2007c182866d05e9003e058840f03ee016405380f3001e018c1df865903aa01bc009806080df103c0564063864e004c12d8063073609cc2544063880e096c154806280b301641fb403d881e00f40a380770b8e085a030c3ff055201842e3406387360186139805080b302c40fb805907be101c10580bd03e60e6c2094059805e13a408e83df03ee02c420381170552048c02d83cd02f200442048247056e02e40e882d10802016201fc05b007e13a405282d300c5016632086370451014619383768083182430980c10c2100be02d81f7079a1c340ed85d701620efc1e181c100a200bc02081af0732052c23b838f06d101061e681f703b6175c1df81c10e1a02c4028805b007a05cc1e28059081e101c105825b043601dc06d864f00c20aa4020838480b3175c1df83f305b2016402d85d700a20f340fb81db077e0f0c0e0870d016200bc0cf8145078a091c133823100de10c202cc05b0bae01441e681f703b60efc1e181c10e1a02c4017819f007a0fcc16c83c3078a016c123805904ce08c2028c1530e1a067c0fb805b0bae02c4274813b00a201ea037c27100dd01460d683bf0492014431d40758062137a020c3c3077e0e6c345829706ed007e12d824b06120b4200ec01f008200740ed406182ea05fc1be86da80b7016c27481f700c203bc03a405b80b613a432d806180c20b6c1ed83f280b702040e883bf09d207dc09183f305b603bc02d80e4810313a423a83bf0d3a0fcc16d407b8bae053c0e0814080ef03d403ac40f043501be13e801104fd018603582d480b309cc034403586e20dcc0278488805305640f8401b827a01ba000c1870052000400d82fd005300040e54019809a01240be400189d2000403a8018800300640388001005213a401b803500ed00a6274800108a2006627480d500b2006419683d300e200dc1f68001017e01ec11680af0566042c0408203069e0f741fa806100520bdc045c2fd0a3502061e983ed08fa10f428e8483084611ec18b85cf07aa0b0c014407b840200641c1805908fe04840db819704060984057405980b213a2014c0290a1d0166116801900e200dc159810b0d5a0f4c1f6847d087a147406a832d08f6000405f8203062e0f5416180290ae2011e17c856680530acc1e983ed08fa10f428e8017037211ec2208447023e0814015844503c201fc07d81130852027200cc029099200a40388037000202fc26584fd003100a613780d500e200dc00080bf045a00661e986290b6a00641f6847d08d2011c189847b0882111c21e81b90a3a04343238059005204a415782b1048901de10c811f085501d6111800080e31bb42c682fd0b0d00d61e983eb08fa118404a4001830e0004016c1cb05fa006e17b85cc800313a401b861b000200b4038801b006200d41e983eb0906108c23e844701da020417e82f700ee047c01583bd00e901de0788076806b0fa403d401b8c36)) (q (ReplayFast.packedGroup 5 0x560c580088023071408a81488017001c005801100160d7c057400b89d2103c00f81a5008208b401083f108fa13a41f4818707a600542d4800b05b10056013856709620bc404c8569039e042c00a4027887a18fc08580150b510086116801f07e211f4230843d05fa069427483e9004218fc08585a905f200542f584a3001a011439182d8802b07ec1be803d0029008617c8570803f0fc423e822d003e043c353401f845a0fc423e82fd021e0be4291401d803e022c2914011802200da00ac37d035618d40bd83b70d9d0046207808f06520e341bc81a303660a341d4400d846a1682002c00508fe000e0088003000a1ab4216813d0a5a053c039803e800b001438384e9003a08f400883e1000a080425b829f078208ec1c1800d054e046c010400587d2000c00e80310d560cc427480110b52001419e833907ea0f041e1831f063a0a6437e801500720b6439180a300c606d40298026806300d40018031096e0fc423e848308d2108c057802d0406026c03085cf0d4d00c600883e1003a08f427484b70dde1bcc1e083c3004316a41e580050dfa00ca00ec01107d216a416d83e904720b52006c00d009201e2001c011000e12dc00e84e903f600c418c86af0bde0d3c1f2829f004211c401d804d009601240708002809b08ec1e582a70126124a020c1fb01de086a010c3f504760f9418c81fb0796199c0018683054e022404980210c6e124c05b808d027e07ba018c4b7002201040188690808300441048011009a13a40fd801d096e001c352804f033e0102027c1fb02a6194c01c83370006198c37c80050106034c1144041881e0102026c4e90c1e0042020c3e1074500ee0e283d88063040c14f811b04f6127200ec3e9002213a430782da8023061c2d4801109d212dc002800104020d5c3958041053d00462d48035000e12dc27480110d5e00041268030802300d400384b709d20004126800501620044249801d00630f4c1f6847d090610f42348423045a13ac057802d040609841b5803b02de007a00ec01d07ba04dc01886b100d2098c0d6814c807709841b5809b00750116169800a8023001c25b84e9000200140fd83cb07d216cc0e4840f07fa0ccc00882d480830e0c18f844b00ae019a01ec16102ed00ee0b7851a806b12dc01b403388960aea018c39f0191008e1ce839b00d1007e17c851880170f7c246830500150076207820b0e05004e1e981bd084d004615a868e800f01ac003400f80d616fa005c6930285001e2df800703fa0474007867300020df4005854b07ba118c33484a5052a013c21b81a708f1002e0038673001e00041be81fd023a074c1e1846309d2) (q (ReplayFast.packedGroup 4 0x40b683e90022007c098847d04de10f40b18002800b1c4400140018002007403585bf0522002c0104001803e01ac00e8001004e004423e8009005a11a4223843d0b5216fc00383e1045a18fc085800504de0034165848d060a032c136849f06761b4a006c06b003a009c000801108fa002421e8007045a18fc08584e90402190c04b867908c200b42df800504de128c0868071088e06ec0148043090607740098203002a006c0064015800201ac2df8007003a009c008847d087a08b431f810b000a00240168643088e010c137810d08c2128c1628313002e11ec24c85b107a2189c03e8221040e0a92009c4610216001413784a3058a005c22b807d0442004c24c85b1054a105c121843501f20d12009c4e90402057c09780ae80230fc42df400986fa16a42748201087a111c0048007045a18fc321810b012e0064008801302fa038c0aa846a80270df4100805700aa0364143806d00460052004c43d06fa16a42748201000e08b431f86430216025c00c80df01ca0ec406780570022008c00440018b520b74038806b0b7e007401384e901aa00040c3836507a60fb423e847b088e110400f82050026188401581df00b6084a013c5bf004e0086010826e804f0aac1aa835f040611b4057401f803e00bc2b540218242001200fc2f7008d) (ReplayFast.packedGroup 1 0x1c1168003030e0004002826f00d61a842df4005800e08b40018187000205b403580050b7d000e0018025001d000e003822d001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12193 : (runProg 5 (evenMask 217) (s12193,get4 s12193 0) p12193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h84 h92 h93 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s12193 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z1546 126),(R u127 Z3257 127),(R Z5819 u112 112)⟩,⟨(R u1 Z405 1),Z1923,Z3861,(R u1 Z405 1)⟩,⟨(R u65 Z843 65),(R u62 (R u46 Z2368 46) 62),(R Z5037 u112 112),(R u65 Z843 65)⟩,⟨(R u7 Z1141 7),(R u126 Z2813 126),(R (R Z5569 u93 93) u112 112),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z68 65),(R u1 Z1668 1),Z3333,(R u65 Z68 65)⟩,⟨Z472,Z2062,(R (R Z4528 u102 102) u112 112),Z472⟩,⟨(R u84 Z903 84),(R u121 Z2544 121),(R Z5269 u106 106),(R u84 Z903 84)⟩,⟨(R u84 Z1215 84),(R u127 Z2869 127),(R (R Z5653 u102 102) u106 106),(R u84 Z1215 84)⟩⟩,⟨⟨Z189,Z1765,Z3572,Z189⟩,⟨Z551,(R u46 Z2141 46),(R Z4883 u112 112),Z551⟩,⟨Z969,Z2634,(R (R Z5366 u102 102) u112 112),Z969⟩,⟨(R u121 Z1270 121),(R u121 Z2961 121),(R (R Z5725 u102 102) u112 112),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1831,Z3776,(R u71 Z322 71)⟩,⟨(R Z702 u110 110),(R u46 Z2302 46),Z4986,(R Z702 u110 110)⟩,⟨Z1053,Z2680,(R Z5491 u112 112),Z1053⟩,⟨(R Z1364 u28 28),(R u127 (R u121 Z3057 121) 127),(R (R Z5761 u106 106) u112 112),(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z1586 127),(R u127 (R Z3263 u125 125) 127),(R (R (R Z6846 u28 28) u92 92) u116 116)⟩,⟨(R u65 Z422 65),(R u7 Z1981 7),Z3866,(R u65 Z422 65)⟩,⟨Z859,(R u127 Z2444 127),Z5051,Z859⟩,⟨(R u71 Z1165 71),Z2826,(R Z5603 u102 102),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u65 Z1695 65),Z3417,(R u7 (R u1 Z99 1) 7)⟩,⟨Z483,(R (R Z2082 u102 102) u112 112),(R (R Z4564 u106 106) u112 112),Z483⟩,⟨Z908,(R u121 Z2551 121),(R Z5274 u106 106),Z908⟩,⟨(R u84 Z1221 84),(R Z2925 u116 116),(R (R Z5665 u106 106) u112 112),(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1794,Z3613,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z593 u92 92),(R Z2212 u44 44),(R Z4941 u102 102),(R Z593 u92 92)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2661 u116 116),Z5387,(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1282 u93 93),(R u126 (R u121 Z2992 121) 126),(R (R Z5732 u102 102) u112 112),(R Z1282 u93 93)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R u108 Z1862 108),Z3803,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z716 7),(R (R Z2344 u110 110) u125 125),(R (R Z5002 u102 102) u106 106),(R u7 Z716 7)⟩,⟨(R Z1074 u93 93),(R (R Z2741 u54 54) u61 61),(R (R Z5534 u93 93) u102 102),(R Z1074 u93 93)⟩,⟨(R Z1390 u92 92),Z3071,(R (R Z5769 u106 106) u112 112),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3301 126),(R (R (R Z7255 u28 28) u92 92) u116 116)⟩,⟨(R u65 Z430 65),(R u71 Z2012 71),(R Z4012 u106 106),(R u65 Z430 65)⟩,⟨(R Z885 u20 20),(R u57 Z2509 57),(R (R Z5228 u93 93) u112 112),(R Z885 u20 20)⟩,⟨(R u71 Z1172 71),Z2858,(R Z5612 u106 106),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1706,Z3493,(R u71 (R u65 Z125 65) 71)⟩,⟨Z503,(R u57 Z2099 57),(R (R Z4815 u93 93) u102 102),Z503⟩,⟨(R Z938 u20 20),(R (R Z2582 u54 54) u58 58),(R Z5295 u112 112),(R Z938 u20 20)⟩,⟨(R u84 Z1227 84),(R Z2930 u116 116),(R (R Z5708 u102 102) u106 106),(R u84 Z1227 84)⟩⟩,⟨⟨Z247,Z1805,Z3632,Z247⟩,⟨(R (R Z646 u79 79) u93 93),Z2241,(R Z4959 u112 112),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2665,(R (R Z5457 u102 102) u112 112),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1322,(R u57 Z3021 57),(R (R Z5736 u102 102) u112 112),Z1322⟩⟩,⟨⟨(R u71 Z364 71),Z1908,Z3829,(R u71 Z364 71)⟩,⟨Z798,(R u62 (R u46 Z2354 46) 62),(R Z5009 u102 102),Z798⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z2767 u125 125),(R (R (R Z5544 u93 93) u106 106) u112 112),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5774 u106 106),(R (R Z1469 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1655 u92 92),Z3319,(R (R Z7741 u28 28) u92 92)⟩,⟨Z456,(R u71 Z2019 71),(R (R Z4513 u102 102) u106 106),Z456⟩,⟨(R u84 Z894 84),(R u121 Z2535 121),(R (R Z5258 u102 102) u106 106),(R u84 Z894 84)⟩,⟨Z1197,Z2863,(R Z5633 u112 112),Z1197⟩⟩,⟨⟨(R u84 Z183 84),Z1734,Z3524,(R u84 Z183 84)⟩,⟨(R Z540 u79 79),(R u121 Z2125 121),(R Z4854 u102 102),(R Z540 u79 79)⟩,⟨(R u84 Z948 84),(R Z2610 u116 116),(R Z5345 u112 112),(R u84 Z948 84)⟩,⟨(R u57 Z1239 57),(R u121 Z2951 121),(R (R Z5712 u102 102) u106 106),(R u57 Z1239 57)⟩⟩,⟨⟨(R Z295 u102 102),Z1819,Z3703,(R Z295 u102 102)⟩,⟨Z680,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z4974 u93 93),Z680⟩,⟨Z1038,Z2671,(R Z5468 u106 106),Z1038⟩,⟨Z1339,(R u127 (R u121 Z3045 121) 127),(R Z5744 u102 102),Z1339⟩⟩,⟨⟨(R u71 Z369 71),(R Z1919 u102 102),Z3854,(R u71 Z369 71)⟩,⟨(R u1 Z814 1),(R u62 (R u46 Z2362 46) 62),(R Z5016 u106 106),(R u1 Z814 1)⟩,⟨Z1125,(R u126 Z2800 126),(R Z5556 u93 93),Z1125⟩,⟨(R u126 Z1541 126),(R u126 Z3206 126),(R Z5780 u106 106),(R u126 Z1541 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1553,(R u127 (R Z3258 u125 125) 127),(R Z5838 u112 112)⟩,⟨(R u65 Z415 65),Z1925,Z3862,(R u65 Z415 65)⟩,⟨(R u65 Z849 65),Z2401,(R Z5039 u112 112),(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),(R u126 Z2816 126),(R Z5588 u106 106),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1689 65),Z3335,(R u65 Z70 65)⟩,⟨Z477,Z2075,(R Z4556 u106 106),Z477⟩,⟨(R u84 Z904 84),(R u121 Z2547 121),(R (R Z5270 u106 106) u112 112),(R u84 Z904 84)⟩,⟨Z1217,Z2874,(R (R Z5656 u102 102) u112 112),Z1217⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1773,Z3579,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z571 u28 28) u44 44),(R u46 Z2143 46),(R Z4886 u112 112),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z997 84),Z2635,(R Z5370 u102 102),(R u84 Z997 84)⟩,⟨(R u121 Z1271 121),(R u121 Z2962 121),(R Z5726 u102 102),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z325 71),Z1848,Z3780,(R u71 Z325 71)⟩,⟨(R Z703 u110 110),(R u46 Z2304 46),Z4988,(R Z703 u110 110)⟩,⟨Z1056,Z2683,(R (R Z5511 u93 93) u106 106),Z1056⟩,⟨(R Z1365 u28 28),(R u121 Z3058 121),(R Z5762 u106 106),(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z1588 127),(R u127 (R u126 Z3291 126) 127),(R Z6861 u116 116)⟩,⟨(R u65 Z424 65),(R u7 Z1984 7),Z3868,(R u65 Z424 65)⟩,⟨Z864,(R (R Z2449 u79 79) u112 112),(R Z5198 u106 106),Z864⟩,⟨(R u71 Z1167 71),Z2852,(R Z5609 u106 106),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u65 Z1698 65),Z3437,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z488 u106 106),Z2083,(R Z4584 u106 106),(R Z488 u106 106)⟩,⟨Z909,Z2556,Z5282,Z909⟩,⟨Z1222,(R Z2926 u116 116),(R Z5667 u106 106),Z1222⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1796,Z3616,(R u71 (R u65 Z231 65) 71)⟩,⟨Z599,(R Z2213 u44 44),(R Z4945 u112 112),Z599⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z2662 u116 116),(R Z5398 u112 112),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 (R u121 Z2996 121) 126),(R (R Z5733 u102 102) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1867 u116 116),Z3805,(R u71 Z361 71)⟩,⟨Z777,(R (R Z2345 u110 110) u125 125),(R (R Z5005 u102 102) u112 112),Z777⟩,⟨(R Z1075 u93 93),(R (R Z2744 u54 54) u61 61),(R (R (R Z5535 u93 93) u102 102) u112 112),(R Z1075 u93 93)⟩,⟨(R Z1391 u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5770 u106 106) u112 112),(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3303 126),(R (R (R Z7451 u28 28) u92 92) u116 116)⟩,⟨(R u65 Z431 65),(R u71 Z2013 71),(R Z4080 u102 102),(R u65 Z431 65)⟩,⟨(R Z887 u20 20),(R u57 Z2512 57),(R Z5237 u106 106),(R Z887 u20 20)⟩,⟨(R u71 Z1174 71),(R u127 Z2859 127),(R Z5614 u106 106),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1715,Z3495,(R u71 (R u65 Z126 65) 71)⟩,⟨Z522,Z2105,(R Z4831 u112 112),Z522⟩,⟨(R Z940 u20 20),Z2592,(R (R Z5330 u93 93) u106 106),(R Z940 u20 20)⟩,⟨Z1228,(R u57 Z2946 57),(R (R Z5709 u102 102) u106 106),Z1228⟩⟩,⟨⟨Z284,Z1813,Z3635,Z284⟩,⟨(R (R Z651 u79 79) u93 93),(R u108 Z2277 108),Z4961,(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2667,(R Z5465 u106 106),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z1336 u92 92),(R u57 Z3022 57),(R Z5738 u102 102),(R Z1336 u92 92)⟩⟩,⟨⟨(R u71 Z366 71),Z1909,Z3830,(R u71 Z366 71)⟩,⟨Z801,(R u62 (R u46 Z2356 46) 62),(R Z5010 u102 102),Z801⟩,⟨Z1114,(R Z2769 u125 125),(R (R Z5545 u93 93) u106 106),Z1114⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z3119 u92 92) u116 116),(R Z5775 u106 106),(R (R Z1470 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1658 u92 92),Z3323,(R Z7810 u116 116)⟩,⟨Z459,(R u71 Z2021 71),(R (R Z4514 u102 102) u106 106),Z459⟩,⟨Z897,(R u121 Z2538 121),(R (R Z5261 u102 102) u112 112),Z897⟩,⟨(R u84 Z1209 84),(R u127 Z2865 127),(R Z5635 u112 112),(R u84 Z1209 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1741,Z3528,(R u84 Z184 84)⟩,⟨(R Z541 u79 79),(R u121 Z2126 121),(R Z4860 u106 106),(R Z541 u79 79)⟩,⟨(R u84 Z950 84),Z2611,Z5346,(R u84 Z950 84)⟩,⟨(R u57 Z1242 57),(R u121 Z2955 121),(R (R Z5713 u102 102) u106 106),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z296 u102 102),Z1822,Z3706,(R Z296 u102 102)⟩,⟨Z689,(R (R u108 (R Z2294 u106 106) 108) u112 112),(R Z4976 u93 93),Z689⟩,⟨Z1041,Z2672,(R Z5470 u106 106),Z1041⟩,⟨(R Z1340 u92 92),(R u121 Z3047 121),(R Z5745 u102 102),(R Z1340 u92 92)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1920 u102 102),Z3858,(R u71 Z370 71)⟩,⟨(R u1 Z817 1),(R u62 (R u46 Z2364 46) 62),Z5026,(R u1 Z817 1)⟩,⟨Z1126,(R u126 Z2803 126),(R (R Z5559 u93 93) u112 112),Z1126⟩,⟨(R u126 Z1542 126),(R u126 Z3208 126),(R Z5783 u106 106),(R u126 Z1542 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1554,(R u127 (R Z3259 u125 125) 127),(R Z5844 u112 112)⟩,⟨(R u65 Z418 65),(R u46 Z1926 46),Z3863,(R u65 Z418 65)⟩,⟨(R u65 Z854 65),(R u127 Z2439 127),(R Z5040 u112 112),(R u65 Z854 65)⟩,⟨(R u71 Z1161 71),(R Z2821 u102 102),(R (R Z5598 u102 102) u106 106),(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1692 65),Z3337,(R u65 Z71 65)⟩,⟨Z478,(R (R Z2077 u102 102) u112 112),(R Z4560 u106 106),Z478⟩,⟨(R u84 Z905 84),(R u121 Z2548 121),(R Z5271 u106 106),(R u84 Z905 84)⟩,⟨(R u84 Z1219 84),(R (R Z2899 u54 54) u64 64),(R Z5658 u102 102),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1787,Z3589,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u108 Z581 108),(R u46 Z2154 46),Z4932,(R u108 Z581 108)⟩,⟨(R u84 Z1002 84),Z2637,(R (R Z5375 u106 106) u112 112),(R u84 Z1002 84)⟩,⟨(R u121 Z1276 121),(R u121 Z2963 121),(R Z5727 u102 102),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z326 71),Z1851,Z3784,(R u71 Z326 71)⟩,⟨(R Z704 u110 110),Z2332,(R Z4991 u102 102),(R Z704 u110 110)⟩,⟨(R Z1070 u93 93),Z2719,(R (R Z5514 u93 93) u112 112),(R Z1070 u93 93)⟩,⟨(R Z1388 u92 92),(R u121 Z3059 121),(R Z5763 u106 106),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z1597 127),(R u127 (R u126 Z3292 126) 127),(R Z6867 u116 116)⟩,⟨(R u65 Z427 65),(R u71 Z2007 71),Z3875,(R u65 Z427 65)⟩,⟨Z873,(R u46 Z2469 46),(R (R Z5224 u93 93) u102 102),Z873⟩,⟨(R u71 Z1169 71),(R u127 Z2853 127),(R (R Z5610 u106 106) u112 112),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u65 Z1703 65),Z3443,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z490 u106 106),(R u57 Z2086 57),(R Z4668 u112 112),(R Z490 u106 106)⟩,⟨Z910,Z2560,(R Z5285 u112 112),Z910⟩,⟨(R u84 Z1225 84),(R Z2927 u116 116),(R Z5669 u106 106),(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1797,Z3619,(R u71 (R u65 Z232 65) 71)⟩,⟨Z621,(R u108 Z2220 108),Z4947,Z621⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2663 u116 116),(R Z5400 u112 112),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 (R u121 Z2998 121) 126),(R (R Z5734 u102 102) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z1871,Z3806,(R u71 Z362 71)⟩,⟨Z795,(R (R Z2346 u110 110) u125 125),(R Z5006 u102 102),Z795⟩,⟨Z1076,Z2757,(R (R Z5537 u93 93) u102 102),Z1076⟩,⟨(R Z1392 u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5771 u106 106) u112 112),(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3305 126),(R (R Z7647 u28 28) u92 92)⟩,⟨Z436,(R u71 Z2016 71),(R Z4084 u106 106),Z436⟩,⟨(R u84 Z891 84),(R u57 Z2515 57),(R Z5240 u112 112),(R u84 Z891 84)⟩,⟨(R u71 Z1175 71),(R u127 Z2860 127),(R Z5625 u112 112),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1724,Z3500,(R u71 (R u65 Z127 65) 71)⟩,⟨Z529,(R u121 Z2121 121),Z4832,Z529⟩,⟨(R u84 Z945 84),(R Z2607 u116 116),(R (R Z5333 u93 93) u112 112),(R u84 Z945 84)⟩,⟨Z1232,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5710 u102 102) u106 106) u112 112),Z1232⟩⟩,⟨⟨Z287,Z1814,Z3649,Z287⟩,⟨Z652,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R Z4969 u93 93) u106 106),Z652⟩,⟨Z1023,Z2668,(R (R Z5466 u106 106) u112 112),Z1023⟩,⟨(R Z1337 u92 92),(R u57 Z3033 57),(R Z5740 u102 102),(R Z1337 u92 92)⟩⟩,⟨⟨(R u71 Z367 71),Z1911,Z3833,(R u71 Z367 71)⟩,⟨(R (R Z806 u79 79) u112 112),(R u62 (R u46 Z2358 46) 62),(R Z5013 u106 106),(R (R Z806 u79 79) u112 112)⟩,⟨Z1123,(R Z2770 u125 125),(R (R Z5546 u93 93) u106 106),Z1123⟩,⟨(R (R Z1472 u30 30) u61 61),(R u126 Z3201 126),(R Z5776 u106 106),(R (R Z1472 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u1 Z1663 1),Z3325,(R Z7825 u116 116)⟩,⟨Z462,(R u71 Z2022 71),(R (R Z4516 u102 102) u106 106),Z462⟩,⟨(R u84 Z901 84),(R u121 Z2541 121),(R Z5262 u102 102),(R u84 Z901 84)⟩,⟨Z1210,(R u127 Z2866 127),Z5638,Z1210⟩⟩,⟨⟨(R u84 Z186 84),Z1754,Z3564,(R u84 Z186 84)⟩,⟨(R Z545 u79 79),(R u121 Z2128 121),(R Z4862 u106 106),(R Z545 u79 79)⟩,⟨(R u84 Z952 84),(R Z2612 u116 116),(R Z5353 u106 106),(R u84 Z952 84)⟩,⟨(R u57 Z1248 57),(R u121 Z2956 121),(R (R Z5714 u102 102) u106 106),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z318 71),Z1824,Z3716,(R u71 Z318 71)⟩,⟨(R Z700 u110 110),Z2295,(R Z4980 u102 102),(R Z700 u110 110)⟩,⟨Z1044,Z2674,(R Z5481 u112 112),Z1044⟩,⟨Z1341,(R u127 (R u121 Z3055 121) 127),(R Z5750 u102 102),Z1341⟩⟩,⟨⟨(R u1 Z396 1),(R Z1921 u102 102),Z3859,(R u1 Z396 1)⟩,⟨(R u1 Z823 1),(R u62 (R u46 Z2365 46) 62),(R Z5029 u112 112),(R u1 Z823 1)⟩,⟨Z1127,(R u126 Z2807 126),(R (R Z5566 u93 93) u112 112),Z1127⟩,⟨(R u126 Z1544 126),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z5799 u112 112),(R u126 Z1544 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1555,(R u127 (R Z3260 u125 125) 127),(R Z5847 u112 112)⟩,⟨(R u65 Z421 65),(R u46 Z1929 46),Z3864,(R u65 Z421 65)⟩,⟨(R u65 Z856 65),(R u127 Z2441 127),Z5042,(R u65 Z856 65)⟩,⟨(R u71 Z1163 71),Z2825,(R (R Z5601 u102 102) u112 112),(R u71 Z1163 71)⟩⟩,⟨⟨Z87,(R u65 Z1694 65),Z3339,Z87⟩,⟨Z480,(R (R Z2078 u102 102) u112 112),(R (R Z4562 u106 106) u112 112),Z480⟩,⟨(R u84 Z906 84),(R u121 Z2550 121),(R Z5272 u106 106),(R u84 Z906 84)⟩,⟨(R u84 Z1220 84),(R (R Z2900 u54 54) u64 64),(R Z5660 u102 102),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1793,Z3591,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u108 Z585 108),Z2189,Z4934,(R u108 Z585 108)⟩,⟨(R u84 Z1008 84),(R Z2660 u116 116),(R Z5379 u106 106),(R u84 Z1008 84)⟩,⟨(R u121 Z1277 121),(R (R u121 Z2964 121) u125 125),(R Z5728 u102 102),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z329 71),(R u108 Z1859 108),Z3789,(R u71 Z329 71)⟩,⟨(R u7 Z707 7),(R (R Z2342 u110 110) u125 125),(R Z4995 u112 112),(R u7 Z707 7)⟩,⟨(R Z1073 u93 93),(R (R Z2740 u54 54) u61 61),(R (R (R Z5532 u93 93) u102 102) u106 106),(R Z1073 u93 93)⟩,⟨(R Z1389 u92 92),(R u121 Z3060 121),(R (R Z5768 u106 106) u112 112),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1600 u79 79) u93 93),(R u127 (R u126 Z3294 126) 127),(R Z6876 u116 116)⟩,⟨(R u65 Z428 65),(R u71 Z2010 71),Z3881,(R u65 Z428 65)⟩,⟨Z882,Z2507,(R (R Z5225 u93 93) u106 106),Z882⟩,⟨(R u71 Z1171 71),(R u127 Z2856 127),(R Z5611 u106 106),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u65 Z1704 65),Z3446,(R u71 (R u65 Z115 65) 71)⟩,⟨Z493,(R u57 Z2097 57),(R Z4741 u106 106),Z493⟩,⟨Z917,(R (R Z2581 u54 54) u58 58),(R Z5292 u112 112),Z917⟩,⟨(R u84 Z1226 84),(R Z2929 u116 116),(R Z5690 u112 112),(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1799,Z3620,(R u71 (R u65 Z233 65) 71)⟩,⟨Z632,Z2233,(R Z4956 u106 106),Z632⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z2664 u116 116),(R (R Z5454 u102 102) u106 106),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z3020 57),(R (R Z5735 u102 102) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z1893,Z3823,(R u71 Z363 71)⟩,⟨Z796,(R u62 (R u46 Z2351 46) 62),(R Z5007 u102 102),Z796⟩,⟨Z1077,(R Z2766 u125 125),(R (R Z5543 u93 93) u106 106),Z1077⟩,⟨Z1393,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5772 u106 106) u112 112),Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1654 u92 92),Z3317,(R (R (R Z7650 u28 28) u92 92) u116 116)⟩,⟨Z440,(R u71 Z2018 71),(R Z4332 u106 106),Z440⟩,⟨(R u84 Z892 84),(R u57 Z2518 57),(R Z5248 u106 106),(R u84 Z892 84)⟩,⟨Z1182,(R u127 Z2862 127),Z5626,Z1182⟩⟩,⟨⟨Z141,Z1726,Z3522,Z141⟩,⟨Z535,(R u121 Z2123 121),(R Z4851 u102 102),Z535⟩,⟨(R u84 Z947 84),(R Z2608 u116 116),(R Z5342 u106 106),(R u84 Z947 84)⟩,⟨Z1235,(R u121 Z2949 121),(R (R Z5711 u102 102) u106 106),Z1235⟩⟩,⟨⟨Z290,Z1818,Z3665,Z290⟩,⟨(R u46 Z656 46),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R Z4972 u93 93) u112 112),(R u46 Z656 46)⟩,⟨Z1032,Z2669,(R Z5467 u106 106),Z1032⟩,⟨(R Z1338 u92 92),(R u57 Z3034 57),(R Z5741 u102 102),(R Z1338 u92 92)⟩⟩,⟨⟨(R u71 Z368 71),Z1914,Z3835,(R u71 Z368 71)⟩,⟨(R (R Z809 u79 79) u112 112),(R u62 (R u46 Z2360 46) 62),(R (R Z5014 u106 106) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1124,(R Z2771 u125 125),(R (R Z5548 u93 93) u106 106),Z1124⟩,⟨(R u126 Z1539 126),(R u126 Z3203 126),(R Z5779 u106 106),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u1 Z1666 1),Z3327,(R u65 Z64 65)⟩,⟨Z469,(R u71 Z2023 71),(R (R Z4526 u102 102) u112 112),Z469⟩,⟨(R u84 Z902 84),(R u121 Z2542 121),(R Z5263 u102 102),(R u84 Z902 84)⟩,⟨(R u84 Z1213 84),(R u127 Z2868 127),Z5640,(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1760 u102 102) u106 106),Z3568,(R u84 Z187 84)⟩,⟨Z546,(R Z2131 u106 106),(R Z4865 u106 106),Z546⟩,⟨Z958,Z2613,(R (R Z5363 u102 102) u106 106),Z958⟩,⟨(R u121 Z1265 121),(R u121 Z2957 121),(R (R Z5715 u102 102) u106 106),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1825,Z3756,(R u71 Z321 71)⟩,⟨(R Z701 u110 110),(R u46 Z2300 46),(R Z4984 u112 112),(R Z701 u110 110)⟩,⟨Z1046,Z2677,(R Z5489 u112 112),Z1046⟩,⟨(R Z1363 u28 28),(R u127 (R u121 Z3056 121) 127),(R Z5758 u106 106),(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1922 u102 102),Z3860,(R u1 Z398 1)⟩,⟨(R u65 Z840 65),(R u62 (R u46 Z2367 46) 62),(R Z5036 u112 112),(R u65 Z840 65)⟩,⟨Z1128,(R u126 Z2809 126),(R (R Z5567 u93 93) u112 112),Z1128⟩,⟨(R u126 Z1545 126),(R u127 Z3255 127),Z5811,(R u126 Z1545 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12193 ok12193)
