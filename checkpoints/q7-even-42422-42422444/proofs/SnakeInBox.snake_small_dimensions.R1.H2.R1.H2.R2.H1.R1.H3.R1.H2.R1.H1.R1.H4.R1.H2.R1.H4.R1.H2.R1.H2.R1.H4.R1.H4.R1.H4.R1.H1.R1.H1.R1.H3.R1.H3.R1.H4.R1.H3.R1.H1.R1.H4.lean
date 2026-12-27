import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s25719 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83569326866456) (lf 90117) (lf 90117)) (node (lf 11879620745) (lf 981894675969966152) (lf 11879620745) (lf 11879620745)) (node (lf 5436448837) (lf 7674701299961603538964) (lf 5436448837) (lf 5436448837)) (lf 17249067257)) (node (node (lf 11544002701) (lf 1026906483658948636) (lf 11544002701) (lf 11544002701)) (node (lf 3557187603) (lf 1144039658134208588) (lf 3557187603) (lf 3557187603)) (node (lf 745549) (lf 8191147092427720228900) (lf 745549) (lf 745549)) (lf 3260711)) (node (node (lf 1261025489527685128) (lf 819754094670823476) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819259563) (lf 9372063007504822370404) (lf 12819259563) (lf 12819259563)) (lf 1108012517094375590) (lf 3391845)) (node (node (lf 10805813401) (lf 1035927976699068470) (lf 10805813401) (lf 10805813401)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (lf 7584210993) (lf 125351037075463))) (node (node (node (lf 1597603) (lf 8486529178191163850776) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8855419050058031251528) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 882806692101259286) (lf 62128917192781) (lf 62128917192781)) (lf 3482023)) (node (node (lf 1204243) (lf 1026906483659112476) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 125351037239382) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510338129) (lf 1071957877524906022) (lf 6510338129) (lf 6510338129)) (lf 3375413)) (node (node (lf 1270030489893355530) (lf 9371846808334429126708) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12685058221) (lf 7305577260705321746440) (lf 12685058221) (lf 12685058221)) (lf 1925227) (lf 3539313)) (node (node (lf 11476983971) (lf 1116992771199860790) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 828744804203675660) (lf 56630687899719) (lf 56630687899719)) (lf 811091) (lf 131948912312331))) (node (node (node (lf 13221568645) (lf 810733699934355484) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 9371981927318366765128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 7674737332057157451802) (lf 1728707) (lf 1728707)) (lf 3162383)) (node (node (lf 10182728842672787832836) (lf 810742497369554988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544503480342) (lf 1144034160576036954) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15504007331) (lf 8781541988576371720240) (lf 15504007331) (lf 15504007331)) (lf 3473729)) (node (node (lf 18143888187405) (lf 8412697181293080428596) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 6493992579054663139336) (lf 17114325175) (lf 17114325175)) (lf 1071986469458493610) (lf 3441023)) (node (node (lf 125905692565667) (lf 105558888251456) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528713) (lf 828753600296828940) (lf 4899528713) (lf 4899528713)) (lf 8523800663) (lf 810731502253277208))) (node (node (node (lf 9740205143287027277830) (lf 864776896805077020) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 1026940568519524428) (lf 1450033) (lf 1450033)) (node (lf 1646745) (lf 1071957877122252832) (lf 1646745) (lf 1646745)) (lf 3162395)) (node (node (lf 47832447000599) (lf 1053936877918847020) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 1053968763756265568) (lf 12953526455) (lf 12953526455)) (node (lf 129757741613220) (lf 1071978769453793374) (lf 129757741613220) (lf 129757741613220)) (lf 3244363)) (node (node (lf 1826977) (lf 9371981916323250487348) (lf 1826977) (lf 1826977)) (node (lf 9445602263833815416992) (lf 7674701293364533772296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69826438324327) (lf 98962489376779)) (node (node (lf 10847144907794593103878) (lf 8855419045659984740416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 7305604288900155785236) (lf 1663051) (lf 1663051)) (lf 2105581) (lf 900803493458673688)))) (node (node (node (node (lf 155659) (lf 1116976278525362200) (lf 155659) (lf 155659)) (node (lf 96768164659336) (lf 1053952271081635912) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 8191291198819703324692) (lf 5436465223) (lf 5436465223)) (lf 17249018049)) (node (node (lf 647215) (lf 1144000075715411996) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 1080992560946430028) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 8191246171619522560036) (lf 630813) (lf 630813)) (lf 3195179)) (node (node (lf 10268893321) (lf 7379562419573154644020) (lf 10268893321) (lf 10268893321)) (node (lf 104466222563498) (lf 9372063008604333998182) (lf 104466222563498) (lf 104466222563498)) (lf 6913040457) (lf 3309929)) (node (node (lf 105563922071704) (lf 981884780365398070) (lf 105563922071704) (lf 105563922071704)) (node (lf 11953940559313576148996) (lf 7010429357724455305228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507192107217) (lf 136347495530507))) (node (node (node (lf 1409359877) (lf 8855473066865280729112) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1035937872303882312) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 1071957876451164182) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3178761)) (node (node (lf 5570224147) (lf 1116978477548699676) (lf 5570224147) (lf 5570224147)) (node (lf 846777897163571364) (lf 139646433230934) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1585320401457250336) (lf 8781650069469870669862) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506485)) (node (node (lf 1286299) (lf 1035926877187440692) (lf 1286299) (lf 1286299)) (node (lf 35738356211759) (lf 7305586267904576503816) (lf 35738356211759) (lf 35738356211759)) (lf 1630363545429098538) (lf 3375481)) (node (node (lf 15235113123) (lf 8855473083357955145782) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 6272586616372495335436) (lf 127007083520195) (lf 127007083520195)) (lf 2023635) (lf 6715317487938654404632))) (node (node (node (lf 11074183301) (lf 8486313007608072929308) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 9150666034429723279432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728709) (lf 828753601639006240) (lf 1728709) (lf 1728709)) (lf 3293455)) (node (node (lf 12147925139) (lf 819749696624312364) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 9371972930014716657754) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 999903583229689918) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 88521223397525) (lf 1026919677798645812) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 7305658325498614562824) (lf 35738356162593) (lf 35738356162593)) (lf 15906726117) (lf 83567984181259)) (node (node (lf 15369347237) (lf 1035933474257207360) (lf 15369347237) (lf 15369347237)) (node (lf 5436416009) (lf 882806691430170636) (lf 5436416009) (lf 5436416009)) (lf 17114800375) (lf 819738700165857304))) (node (node (node (lf 106507) (lf 9150449837458353291292) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 1117012562409111628) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 7674737335355692335136) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 10256777044238822162438) (lf 981879282807259180) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 1080992560946430048) (lf 16711622839) (lf 16711622839)) (node (lf 6912794663) (lf 8781541996272953114686) (lf 6912794663) (lf 6912794663)) (lf 3211601)) (node (node (lf 1564823) (lf 864791189114060854) (lf 1564823) (lf 1564823)) (node (lf 5033746499) (lf 7453367386077380771848) (lf 5033746499) (lf 5033746499)) (lf 110621361578709332299202606) (lf 981884780365135883)) (node (node (lf 12282290339) (lf 1080969471202164800) (lf 12282290339) (lf 12282290339)) (node (lf 129207314768067) (lf 7305631310497920057364) (lf 129207314768067) (lf 129207314768067)) (lf 2089087) (lf 9150485864056349065240)))) (node (node (node (node (lf 548883) (lf 8486484142194890063896) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 981894675970048072) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 7674566193072293806102) (lf 6375989323) (lf 6375989323)) (lf 3187075)) (node (node (lf 3288473613) (lf 1080949679992782876) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 1144050653250650188) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 828759099599880230) (lf 69825498701911) (lf 69825498701911)) (lf 3375405)) (node (node (lf 10268876937) (lf 8855301945472603127860) (lf 10268876937) (lf 10268876937)) (node (lf 104465551409306) (lf 5460866824533992112136) (lf 104465551409306) (lf 104465551409306)) (lf 8121098341) (lf 3457387)) (node (node (lf 6644080675) (lf 8412697182392592056374) (lf 6644080675) (lf 6644080675)) (node (lf 15369543875) (lf 7674512144379207122956) (lf 15369543875) (lf 15369543875)) (lf 141303419117745) (lf 119853210615815))) (node (node (node (lf 2483134469) (lf 9150666008041444212760) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 1144024264971386952) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16107839688) (lf 7674755344256643710998) (lf 16107839688) (lf 16107839688)) (lf 3293449)) (node (node (lf 14161191059) (lf 8855473069064303984668) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163456660) (lf 1080992560946430038) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7181492323) (lf 936849888971980842) (lf 7181492323) (lf 7181492323)) (lf 3424567)) (node (node (lf 1269907) (lf 1144013269854945332) (lf 1269907) (lf 1269907)) (node (lf 1432179870104207406) (lf 7305604282303086018568) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 131407546245291) (lf 3506553)) (node (node (lf 55528894341157) (lf 9372026953419035902006) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436677319) (lf 7453178237092054122508) (lf 15436677319) (lf 15436677319)) (lf 1728691) (lf 8486204919017992585240))) (node (node (node (lf 188423) (lf 819740899189112860) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 6443155532) (lf 4228259887) (lf 4228259887)) (node (lf 14094467220) (lf 7305703374689027883040) (lf 14094467220) (lf 14094467220)) (lf 3162391)) (node (node (lf 10268876933) (lf 900814489917128748) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 9150666044325327929434) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 130307497681093) (lf 999906881764573252) (lf 130307497681093) (lf 130307497681093)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 1116991671688233012) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 7305676339897124077576) (lf 175926222913568) (lf 175926222913568)) (lf 15906676909) (lf 1026906483658555403)) (node (node (lf 99517413499013) (lf 1144019866924712000) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 8191210129628363997196) (lf 14027399367) (lf 14027399367)) (lf 17114783927) (lf 9371765728147973521432))) (node (node (node (lf 1155085) (lf 900805693824106524) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 128649974775884) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 828753601907441700) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244321)) (node (node (lf 100065759912082) (lf 8486484153190006341676) (lf 100065759912082) (lf 100065759912082)) (node (lf 16711622837) (lf 1144046255204073568) (lf 16711622837) (lf 16711622837)) (node (lf 131407143526567) (lf 7674755369545411149892) (lf 131407143526567) (lf 131407143526567)) (lf 3359063)) (node (node (lf 35736342732825) (lf 900819987475267638) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 8191246156226359771144) (lf 14161584323) (lf 14161584323)) (lf 140203773485287) (lf 105559559241739)) (node (node (lf 126456052375714) (lf 9150611986836148224064) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491845314) (lf 7674593213570546450452) (lf 128657491845314) (lf 128657491845314)) (lf 1720444884563509310) (lf 83569326784536)))) (node (node (node (node (lf 1335429) (lf 1035911484024815640) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 1080973869248593992) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 828753600967917590) (lf 7449862223) (lf 7449862223)) (lf 3293443)) (node (node (lf 5435957257) (lf 8486484144393913319452) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856916) (lf 1053962166686400598) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418639) (lf 891813892429758502) (lf 69825364418639) (lf 69825364418639)) (lf 3178801)) (node (node (lf 12416458905) (lf 8412616116499787612212) (lf 12416458905) (lf 12416458905)) (node (lf 1548445) (lf 7231754255613330292744) (lf 1548445) (lf 1548445)) (lf 1621361844068073572) (lf 3375473)) (node (node (lf 11208532131) (lf 9150566945342316298294) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 5903633720499123699724) (lf 15369543813) (lf 15369543813)) (lf 1153054011731607728) (lf 1117012562409111559))) (node (node (node (lf 4630814725) (lf 7379472334386467536924) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 9371972920119112007752) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 828753601236353050) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 9150666010240467468316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 1035947767908532314) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15369789635) (lf 1071957878195994672) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 18143888236565) (lf 1035926877187522612) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 7305631303900850290696) (lf 12953575607) (lf 12953575607)) (lf 131407411765419) (lf 3416479)) (node (node (lf 11611185315) (lf 900825485033406528) (lf 11611185315) (lf 11611185315)) (node (lf 4899528773) (lf 7674566187574735667212) (lf 4899528773) (lf 4899528773)) (lf 8121147495) (lf 774702703892070424))) (node (node (node (lf 9739988966106397196292) (lf 7379562406379015110684) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 131948912230476) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 891813892027105312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293463)) (node (node (lf 12147990677) (lf 981879282807177260) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719541) (lf 1053967664244621408) (lf 106115288719541) (lf 106115288719541)) (node (lf 129757741859012) (lf 1071965575314260038) (lf 129757741859012) (lf 129757741859012)) (lf 3342663)) (node (node (lf 846764701413179532) (lf 9150611980239078457396) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595545776) (lf 936849886690279432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69826572574827) (lf 94563100622859)) (node (node (lf 1368103) (lf 1053947873035206720) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 828744804740546580) (lf 114912455598217) (lf 114912455598217)) (lf 25233924214) (lf 8412580072309605793816))) (node (node (node (lf 95118293049477) (lf 9150485866255372320796) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685164) (lf 1035953265466703948) (lf 131954281685164) (lf 131954281685164)) (node (lf 122060489244826) (lf 7674611236765148987428) (lf 122060489244826) (lf 122060489244826)) (lf 3309861)) (node (node (lf 18143619768329) (lf 1144008871808598060) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 9371981942711529554020) (lf 16711622809) (lf 16711622809)) (node (lf 135805189808295) (lf 8191291226307494019142) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)) (node (node (lf 53330676293657) (lf 9371846809433940754486) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 5534689831825006821388) (lf 15235342531) (lf 15235342531)) (lf 139654084813030) (lf 1026930672914726923)) (node (node (lf 12416589991) (lf 9371981922920320254016) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 882806691967041556) (lf 44535388921869) (lf 44535388921869)) (lf 1153061708850118846) (lf 1080947480969445400))))) (node (node (node (node (node (lf 155653) (lf 1026904284635775000) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 109957605851208) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 7674728321559367811092) (lf 44535388872717) (lf 44535388872717)) (lf 17249067249)) (node (node (lf 94568470126724) (lf 1035913683047907356) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282405043) (lf 1080990361923141708) (lf 12282405043) (lf 12282405043)) (node (lf 745501) (lf 936849888569327652) (lf 745501) (lf 745501)) (lf 3309863)) (node (node (lf 1261025489527668744) (lf 8412535051706494795828) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819259547) (lf 9150639029324633423974) (lf 12819259547) (lf 12819259547)) (lf 1108016365720617126) (lf 3457381)) (node (node (lf 12953329821) (lf 1053942375476985910) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 6272559594774731063308) (lf 55530505183301) (lf 55530505183301)) (lf 62129856716849) (lf 125351037075467))) (node (node (node (lf 106663500726404) (lf 8855464059666025971736) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 9150566955237920948296) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 891813891356016662) (lf 62128917192777) (lf 62128917192777)) (lf 3514795)) (node (node (lf 1543675923) (lf 1035913683048071196) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 126450683084886) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338081) (lf 7305766428382346068006) (lf 6510338081) (lf 6510338081)) (lf 3391797)) (node (node (lf 10404368996933625331722) (lf 981883680853688372) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685058205) (lf 7674512142180183867400) (lf 12685058205) (lf 12685058205)) (lf 61030076801099) (lf 3359091)) (node (node (lf 12013854883) (lf 1144014369366736950) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 7231799293808627335180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 136347495694347))) (node (node (node (lf 10000375941) (lf 810733700605444124) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 8855491107652069310536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 6272631663363885400096) (lf 1728659) (lf 1728659)) (lf 3211535)) (node (node (lf 10268876947) (lf 9150395803058917769260) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 8486529214475047567450) (lf 105015777091763) (lf 105015777091763)) (node (lf 15772442819) (lf 8191291214212866113584) (lf 15772442819) (lf 15772442819)) (lf 3522881)) (node (node (lf 2214830101) (lf 8486484157588052852788) (lf 2214830101) (lf 2214830101)) (node (lf 2089151) (lf 7305649318299359805448) (lf 2089151) (lf 2089151)) (lf 1062978719843958954) (lf 3473791)) (node (node (lf 125906229436579) (lf 981890277923455040) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 7305676342096147333132) (lf 5436416069) (lf 5436416069)) (lf 8523800631) (lf 8412526029114077249560))) (node (node (node (lf 13490004101) (lf 8412580074508629049372) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622125) (lf 1035947767908483148) (lf 35737416622125) (lf 35737416622125)) (node (lf 2039961) (lf 7305793446681575456800) (lf 2039961) (lf 2039961)) (lf 3195163)) (node (node (lf 47832446984211) (lf 1080958476085723180) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 1080990361923141728) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892455) (lf 8191237178713918963774) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 1269911) (lf 9150666023434607001652) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 8191210127429340741640) (lf 1597507) (lf 1597507)) (lf 69826438324303) (lf 864791188308672523)) (node (node (lf 10847144912192639614982) (lf 9150566950839874437184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 7674539170375017906196) (lf 58829979623499) (lf 58829979623499)) (lf 2105533) (lf 900803494800850968)))) (node (node (node (node (lf 286731) (lf 1143997876692238360) (lf 286731) (lf 286731)) (node (lf 101166211170440) (lf 1080973869248512072) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376005711) (lf 8781587009179482718228) (lf 6376005711) (lf 6376005711)) (lf 17248952513)) (node (node (lf 9961593105863934033926) (lf 981870486714236956) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1499315) (lf 1117021358502264908) (lf 1499315) (lf 1499315)) (node (lf 1826911) (lf 8191264186018032074788) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 12416393367) (lf 864790090944610356) (lf 12416393367) (lf 12416393367)) (node (lf 104466222563482) (lf 9150666053121420951658) (lf 104466222563482) (lf 104466222563482)) (lf 8121098343) (lf 3342697)) (node (node (lf 1335331) (lf 100062001283126) (lf 1335331) (lf 1335331)) (node (lf 11953940561512800755716) (lf 7231790286609372577804) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 141303419363537) (lf 139646433067019))) (node (node (node (lf 2483101701) (lf 9150620972045170425880) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 1053952271081799752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 7453367393773962166294) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211529)) (node (node (lf 10134659219) (lf 1144000075715575836) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163571348) (lf 1035953265466703958) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1859683) (lf 7231916403891613597738) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 10537361555) (lf 1053941275965358132) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956087) (lf 7674521149379438624776) (lf 69823350956087) (lf 69823350956087)) (lf 1630363545428901930) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 9150620988537844842550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13423403202) (lf 828747003226963980) (lf 13423403202) (lf 13423403202)) (lf 2023603) (lf 702645110525100056))) (node (node (node (lf 13221666949) (lf 9150395794262824747036) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 9372026963314640552008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728661) (lf 7305658338692754096160) (lf 1728661) (lf 1728661)) (lf 3178773)) (node (node (lf 99516339658901) (lf 864785691555921964) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 8855473103149164445786) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778806309) (lf 891820490707484740) (lf 6778806309) (lf 6778806309)) (lf 3227973)) (node (node (lf 88521223397517) (lf 1035926877187604532) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 8191102041038283653128) (lf 175926223028272) (lf 175926223028272)) (lf 15906726061) (lf 83569326358539)) (node (node (lf 12148056197) (lf 1053947873035124800) (lf 12148056197) (lf 12148056197)) (node (lf 12101424440460528091144) (lf 909828289194442764) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16712130791) (lf 819738701508034584))) (node (node (node (lf 221195) (lf 9371810766343270563868) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 1144034160575987788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087635) (lf 8781541979780278698016) (lf 6376087635) (lf 6376087635)) (lf 3326235)) (node (node (lf 10268893331) (lf 94564443144236) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 1117021358502264928) (lf 12953526453) (lf 12953526453)) (node (lf 61029808365607) (lf 8191291221909447508030) (lf 61029808365607) (lf 61029808365607)) (lf 3244369)) (node (node (lf 1826967) (lf 8412580088802280210486) (lf 1826967) (lf 1826967)) (node (lf 6644359235) (lf 7674728314962298044424) (lf 6644359235) (lf 6644359235)) (lf 132507192090855) (lf 100062001020939)) (node (node (lf 15503515811) (lf 1116998268757999680) (lf 15503515811) (lf 15503515811)) (node (lf 14631395522) (lf 7674566191972782178324) (lf 14631395522) (lf 14631395522)) (lf 69826438225983) (lf 9371846792941266337816)))) (node (node (node (node (lf 548899) (lf 8855419023669752184856) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 109957605933128) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 6272631657866327261206) (lf 7449731147) (lf 7449731147)) (lf 3195139)) (node (node (lf 5435957261) (lf 1144000075715493916) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 119853210615894) (lf 1466515) (lf 1466515)) (node (lf 52232909938767) (lf 8781442903887011250214) (lf 52232909938767) (lf 52232909938767)) (lf 3391789)) (node (node (lf 12416393365) (lf 900818886621462580) (lf 12416393365) (lf 12416393365)) (node (lf 1581245) (lf 6051162634893771505672) (lf 1581245) (lf 1581245)) (lf 7584129097) (lf 3285391)) (node (node (lf 2886000675) (lf 8486484158687564480566) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 8191020978444014092300) (lf 15369576645) (lf 15369576645)) (lf 1153054011731837136) (lf 119853210615819))) (node (node (node (lf 4630618117) (lf 9372026936926361485336) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 8486529204579442917448) (lf 97318390292645) (lf 97318390292645)) (node (lf 1966289) (lf 828750302701420570) (lf 1966289) (lf 1966289)) (lf 3326217)) (node (node (lf 10403111059) (lf 9150620974244193681436) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1144046255204073558) (lf 1499191) (lf 1499191)) (node (lf 7181459523) (lf 7674737340853250474026) (lf 7181459523) (lf 7181459523)) (lf 3473719)) (node (node (lf 1794203) (lf 981883680853770292) (lf 1794203) (lf 1794203)) (node (lf 12953575607) (lf 7674539163777948139528) (lf 12953575607) (lf 12953575607)) (lf 130307900137643) (lf 3539321)) (node (node (lf 55528894275589) (lf 900825483691229248) (lf 55528894275589) (lf 55528894275589)) (node (lf 15436669122) (lf 828750301761896460) (lf 15436669122) (lf 15436669122)) (lf 135255098540210) (lf 8855139800492854706200))) (node (node (node (lf 319495) (lf 819740900531290140) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 125351037157452) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 7674638256163890004000) (lf 52232641470487) (lf 52232641470487)) (lf 3211543)) (node (node (lf 12147957909) (lf 9150485875051465343020) (lf 12147957909) (lf 12147957909)) (node (lf 9076626847213796245654) (lf 9372026973210245202010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307497681061) (lf 1071964475802632260) (lf 130307497681061) (lf 130307497681061)) (lf 3227975)) (node (node (lf 846764701413228692) (lf 1144013269855109172) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421873) (lf 855785093397463048) (lf 106115691421873) (lf 106115691421873)) (lf 1080994218402152620) (lf 819749693805658123)) (node (node (lf 125905692565637) (lf 981890277923536960) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 8191237151226128269324) (lf 114912455614601) (lf 114912455614601)) (lf 16577781943) (lf 7379562404179991855128))) (node (node (node (lf 80999653353768227677749252) (lf 8412616103305648078876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 131948912312396) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 7010528450110397169700) (lf 122610245066955) (lf 122610245066955)) (lf 3277089)) (node (node (lf 1253401) (lf 8855419034664868462636) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 1144050653250650208) (lf 136901614280857) (lf 136901614280857)) (node (lf 127008828350631) (lf 8191291225207982391364) (lf 127008828350631) (lf 127008828350631)) (lf 3424599)) (node (node (lf 53328528777241) (lf 8412616117599299239990) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 8781541966586139164680) (lf 15235326147) (lf 15235326147)) (lf 1144046262788374758) (lf 1026926274868150283)) (node (node (lf 11879637157) (lf 9371972915721065496640) (lf 11879637157) (lf 11879637157)) (node (lf 128657491845314) (lf 7674611227969055965204) (lf 128657491845314) (lf 128657491845314)) (lf 1720444884026638398) (lf 1026904284635693080)))) (node (node (node (node (lf 1597573) (lf 1080947480969609240) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 1144024264971305032) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 6494019608349008805910) (lf 1712209) (lf 1712209)) (lf 3318163)) (node (node (lf 3288604689) (lf 8855419025868775440412) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 1080983764853276758) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913288357932669026382) (lf 909828290939273254) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3211569)) (node (node (lf 12416393353) (lf 8486403092794760036404) (lf 12416393353) (lf 12416393353)) (node (lf 12953559221) (lf 7453115184498247565320) (lf 12953559221) (lf 12953559221)) (lf 1621357445350457416) (lf 3408241)) (node (node (lf 11476967587) (lf 1026920777310273590) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 6051207673089068548108) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1153054011597390000) (lf 125351037239303))) (node (node (node (lf 9463472261) (lf 774704902915325980) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 8634112164368642523208) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 7453250302382673575962) (lf 5839151171) (lf 5839151171)) (lf 3260685)) (node (node (lf 1220629) (lf 9372062967922403770396) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1053962166686449754) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 8191210149419573297200) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 18143888236557) (lf 1116991671688151092) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117047) (lf 7674566185375712411656) (lf 140200686117047) (lf 140200686117047)) (lf 129207851638955) (lf 3359103)) (node (node (lf 12148056227) (lf 8486403099391829803072) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 8191075021639542636556) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479) (lf 774702705234247704))) (node (node (node (lf 79791760533807327459983364) (lf 864776895462899740) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 136347495612492) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 909828290536620064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326231)) (node (node (lf 12147925125) (lf 94564443062316) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 1080989262411497568) (lf 12416639157) (lf 12416639157)) (node (lf 129757741858980) (lf 936859785516154954) (lf 129757741858980) (lf 129757741858980)) (lf 3457353)) (node (node (lf 1319067) (lf 9371972909123995729972) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 999900281473581064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 62129856929871) (lf 94564442800139)) (node (node (lf 56628540137507) (lf 981890278326222912) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495625) (lf 7674521155976508391444) (lf 13490495625) (lf 13490495625)) (lf 16712130745) (lf 8486367048604578218008))) (node (node (node (lf 94568470126724) (lf 9371846795140289593372) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466419) (lf 1053967664244621388) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 7231916400593078714404) (lf 122060489179290) (lf 122060489179290)) (lf 3162407)) (node (node (lf 18143619751945) (lf 9150611975841031946284) (lf 18143619751945) (lf 18143619751945)) (node (lf 9150449853405433594008) (lf 9150639028225121796196) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1108016365720846534) (lf 8781650087062056714310) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163)) (node (node (lf 53330676293649) (lf 981884780365316150) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 5682263784414951669772) (lf 14161633475) (lf 14161633475)) (lf 139654017663206) (lf 5771984907)) (node (node (lf 11879637129) (lf 9150666030031676768320) (lf 11879637129) (lf 11879637129)) (node (lf 5167996997) (lf 891813891221798932) (lf 5167996997) (lf 5167996997)) (lf 1153061708849987774) (lf 1116976278525280280))))) (node (node (node (node (node (lf 286725) (lf 1035911484024733720) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 1026930672914759752) (lf 12416589961) (lf 12416589961)) (node (lf 5436448781) (lf 7674737328758622568468) (lf 5436448781) (lf 5436448781)) (lf 17249067201)) (node (node (lf 385041) (lf 1080949679992700956) (lf 385041) (lf 385041)) (node (lf 1482931) (lf 1117019159478976588) (lf 1482931) (lf 1482931)) (node (lf 794701) (lf 999900283352629284) (lf 794701) (lf 794701)) (lf 3326247)) (node (node (lf 10268893333) (lf 8486322028001467220020) (lf 10268893333) (lf 10268893333)) (node (lf 12819194011) (lf 9150666050922397696102) (lf 12819194011) (lf 12819194011)) (lf 7584145509) (lf 3539301)) (node (node (lf 12953329817) (lf 1080963973643862070) (lf 12953329817) (lf 12953329817)) (node (lf 11953832472922519257092) (lf 6493920523659648335884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7583965233) (lf 128649974611979))) (node (node (node (lf 1089541) (lf 9150611964845915668504) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 9371927884122838220872) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 936849887629803542) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3547567)) (node (node (lf 1812111379) (lf 1053928081825988636) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 131948912312406) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332689952801) (lf 8191246172719034187814) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 1270064574753816586) (lf 98962489573428) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12684992669) (lf 8191020976244990836744) (lf 12684992669) (lf 12684992669)) (lf 61030076604459) (lf 3391859)) (node (node (lf 15235080355) (lf 9150611981338590085174) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 7453160222693544607756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1666396739890462770) (lf 139646433230859))) (node (node (node (lf 11074117765) (lf 810733701276532764) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 9150639012831959007304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 7305649331493499338784) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 99516339626131) (lf 819749695282135084) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 8855464095949909688410) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772442787) (lf 882809992917844030) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 2214830093) (lf 8855419039062914973748) (lf 2214830093) (lf 2214830093)) (node (lf 17114325175) (lf 8191093033839028895752) (lf 17114325175) (lf 17114325175)) (lf 1071985919098699946) (lf 3506559)) (node (node (lf 12148121765) (lf 105559559340096) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 828759097855049740) (lf 44535120437257) (lf 44535120437257)) (lf 7986798679) (lf 8486313005409049673752))) (node (node (node (lf 13490135177) (lf 8486367050803601473564) (lf 13490135177) (lf 13490135177)) (node (lf 35737416605713) (lf 1053962166686400588) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711753881) (lf 7674728328156437577760) (lf 16711753881) (lf 16711753881)) (lf 3244315)) (node (node (lf 10256632912558071889926) (lf 1116987273641558060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136902151184567) (lf 1117019159478976608) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449927751) (lf 7674737351848366751806) (lf 7449927751) (lf 7449927751)) (lf 3342667)) (node (node (lf 1564827) (lf 9372026952319524274228) (lf 1564827) (lf 1564827)) (node (lf 4765294659) (lf 8781505937789120135176) (lf 4765294659) (lf 4765294659)) (lf 69826438291535) (lf 100060658843659)) (node (node (lf 10847144912193109417990) (lf 1026926274868412480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 828750302298767380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941693) (lf 8412616101106624823320)))) (node (node (node (node (lf 548875) (lf 981868288093667352) (lf 548875) (lf 548875)) (node (lf 101166882275464) (lf 1117002666804346952) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 6272586621870053474326) (lf 7449747535) (lf 7449747535)) (lf 1157564758855909568)) (node (node (lf 1140957193) (lf 85768350122012) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1117024657037197388) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 8191291207615796346916) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 88520954912905) (lf 8412580087702768582708) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466222497946) (lf 9372063010803357253738) (lf 104466222497946) (lf 104466222497946)) (lf 7584145481) (lf 3359083)) (node (node (lf 2617548835) (lf 1144014369366655030) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 7305577262904345001996) (lf 13490495683) (lf 13490495683)) (lf 132507191877809) (lf 6443155467))) (node (node (node (lf 4630585349) (lf 9371981900930087698456) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 1080973869248675912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16107839688) (lf 7674728322658879438870) (lf 16107839688) (lf 16107839688)) (lf 3227913)) (node (node (lf 10403094675) (lf 8486529180390187106332) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 1144039658134208598) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6913040483) (lf 7305703380186586021930) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 120407060603027) (lf 1080962874132234292) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 8191029983444245594120) (lf 69823350956079) (lf 69823350956079)) (lf 1630361895557480490) (lf 3424633)) (node (node (lf 1351717) (lf 9371981917422762115126) (lf 1351717) (lf 1351717)) (node (lf 126457260597442) (lf 7231817308207136849932) (lf 126457260597442) (lf 126457260597442)) (lf 1859795) (lf 702645111196188696))) (node (node (node (lf 13221798021) (lf 9371756723147742019612) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 9372062992111659581512) (lf 3288719403) (lf 3288719403)) (node (lf 14161584277) (lf 7674593220167616217120) (lf 14161584277) (lf 14161584277)) (lf 3195157)) (node (node (lf 10537345173) (lf 864785692898099244) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 9371981937213971415130) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778560549) (lf 909834889216999492) (lf 6778560549) (lf 6778560549)) (lf 3342661)) (node (node (lf 86322065875085) (lf 1053941275965521972) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 8781397851398063046664) (lf 175926223028256) (lf 175926223028256)) (lf 16175177957) (lf 85767007469579)) (node (node (lf 15369412773) (lf 1080969471202000960) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614661) (lf 936849886958714892) (lf 114912455614661) (lf 114912455614661)) (lf 16712130743) (lf 8412535036313332006936))) (node (node (node (lf 352267) (lf 900805692481929244) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 125351037239372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087627) (lf 7674755349754201849888) (lf 6376087627) (lf 6376087627)) (lf 3178785)) (node (node (lf 100615582834835) (lf 981879283209945132) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184565) (lf 1144042956669141088) (lf 136902151184565) (lf 136902151184565)) (node (lf 56631493189671) (lf 8781650082664010203198) (lf 56631493189671) (lf 56631493189671)) (lf 3260753)) (node (node (lf 1827007) (lf 9371810780636921724982) (lf 1827007) (lf 1827007)) (node (lf 13356277955) (lf 8191237149027105013768) (lf 13356277955) (lf 13356277955)) (lf 140203907735787) (lf 105558217064459)) (node (node (lf 15503646887) (lf 1144019866924875840) (lf 15503646887) (lf 15503646887)) (node (lf 15705137346) (lf 7674584206371291693076) (lf 15705137346) (lf 15705137346)) (lf 1720444884563640414) (lf 83568655695896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371927857734559154200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1026930672914841672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 6493992586751244533782) (lf 6375989319) (lf 6375989319)) (lf 3227907)) (node (node (lf 2214731785) (lf 981870487116922908) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 1026940568519524438) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 855785095410728998) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 101715631349897) (lf 900818887292551220) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548469) (lf 6272523563778688778248) (lf 1548469) (lf 1548469)) (lf 8121000009) (lf 3309935)) (node (node (lf 3422871587) (lf 8634058111277509328950) (lf 3422871587) (lf 3422871587)) (node (lf 13490495621) (lf 8781316788803793485836) (lf 13490495621) (lf 13490495621)) (lf 1153054011731837104) (lf 1026940568519524359))) (node (node (node (lf 2483200005) (lf 9372062965723380514840) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 8855464086054305038408) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107839688) (lf 7231844337501482516506) (lf 16107839688) (lf 16107839688)) (lf 3178765)) (node (node (lf 12013723795) (lf 9371981903129110954012) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 1144050653250650198) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 8191291210914331230250) (lf 15504023779) (lf 15504023779)) (lf 3522871)) (node (node (lf 14698111123) (lf 98962489655348) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 828750301493461000) (lf 1581247) (lf 1581247)) (lf 131407411962059) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 900825484362317888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 7231844329804901122060) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 9371648634557661675544))) (node (node (node (lf 581639) (lf 8412535038512355262492) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 126450683002956) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 855785095008075808) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 99516339626117) (lf 9371846803936382615596) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 9372063002007264231514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125909316706469) (lf 936857586492899398) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 846764701413228684) (lf 8486529193584326639668) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744801) (lf 882806691161735176) (lf 141300197744801) (lf 141300197744801)) (lf 1957999) (lf 864785690750451723)) (node (node (lf 125906229436549) (lf 105559559422016) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 7674737324360576057356) (lf 13490512009) (lf 13490512009)) (lf 1144050661371723958) (lf 864774697110732824))) (node (node (node (lf 81000833945388945089052676) (lf 8486403079600620503068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 136347495694412) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245001371) (lf 7231889378995314442276) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 18143619768341) (lf 9150566939844758159404) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 8855473108646722584676) (lf 12953526425) (lf 12953526425)) (node (lf 135805726941351) (lf 7674755370644922777670) (lf 135805726941351) (lf 135805726941351)) (lf 3490135)) (node (node (lf 53330676293661) (lf 8486403093894271664182) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 7674755336560062316552) (lf 13624729795) (lf 13624729795)) (lf 131957436268774) (lf 109956263641099)) (node (node (lf 12416508069) (lf 8855473088855513284672) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 7674638249566820237332) (lf 44535388921925) (lf 44535388921925)) (lf 14093884494345342271550) (lf 1035911484024651800)))) (node (node (node (node (lf 1335443) (lf 1116976278525444120) (lf 1335443) (lf 1335443)) (node (lf 15771984035) (lf 981894676372734024) (lf 15771984035) (lf 15771984035)) (node (lf 53331750395977) (lf 7674611229068567592982) (lf 53331750395977) (lf 53331750395977)) (lf 3326211)) (node (node (lf 5436088337) (lf 9150566931048665137180) (lf 5436088337) (lf 5436088337)) (node (lf 169328347742228) (lf 1117012562409111638) (lf 169328347742228) (lf 169328347742228)) (node (lf 17114587355) (lf 936849888703545382) (lf 17114587355) (lf 17114587355)) (lf 3244337)) (node (node (lf 6789122479188201341064) (lf 8855337974269622157364) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 7674476113383164837896) (lf 12953559213) (lf 12953559213)) (lf 1621361843396968520) (lf 3457393)) (node (node (lf 12013838499) (lf 1035927976699232310) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 6272568601973985820684) (lf 1630279) (lf 1630279)) (lf 974947) (lf 125351037239307))) (node (node (node (lf 10000343173) (lf 774704904257503260) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511141) (lf 8855473093253559795784) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 936849887898239002) (lf 5839151123) (lf 5839151123)) (lf 3293453)) (node (node (lf 29138736029715) (lf 810742496027377708) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578646) (lf 1080983764853325914) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772475619) (lf 8191237171017337569328) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 2214830107) (lf 1144013269855027252) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 8191075019440519381000) (lf 17114341567) (lf 17114341567)) (lf 1071986469458690250) (lf 3383707)) (node (node (lf 15369281699) (lf 9150485886046581620800) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 7305649320498383061004) (lf 5436416071) (lf 5436416071)) (lf 8121147447) (lf 7379508360984463310872))) (node (node (node (lf 9740205138888510980100) (lf 864776896133988380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 139646433149004) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248573974) (lf 936849888300892192) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3408153)) (node (node (lf 6641530511650192507012) (lf 1026915279751970860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 1117018059967332448) (lf 101717107974297) (lf 101717107974297)) (node (lf 125909249589412) (lf 999913478834339920) (lf 125909249589412) (lf 125909249589412)) (lf 3162443)) (node (node (lf 1319063) (lf 8855473082258443518004) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595480224) (lf 1071957875511640072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69826572574823) (lf 864790088797028363)) (node (node (lf 56628540203047) (lf 8412697187890150195264) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 828747003763834900) (lf 14027399305) (lf 14027399305)) (lf 17249018041) (lf 8855301930079440338968))) (node (node (node (lf 10470137988) (lf 981870486714155036) (lf 10470137988) (lf 10470137988)) (node (lf 3691421747) (lf 1080989262411497548) (lf 3691421747) (lf 3691421747)) (node (lf 120410617757850) (lf 7305703376888051138596) (lf 120410617757850) (lf 120410617757850)) (lf 3211559)) (node (node (lf 1261025489527685140) (lf 9150666019036560490540) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819341483) (lf 9150666049822886068324) (lf 12819341483) (lf 12819341483)) (node (lf 1108016365720846502) (lf 8191291228506517274698) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490145)) (node (node (lf 10625612834976674545680) (lf 100062001201206) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15235375299) (lf 5903624713299868942348) (lf 15235375299) (lf 15235375299)) (lf 1974385) (lf 119852807847947)) (node (node (lf 12416508041) (lf 9372026958916594040896) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 936849887495585812) (lf 42336231399437) (lf 42336231399437)) (lf 1153061708313116862) (lf 1143997876692156440))))) (node (node (node (node (node (lf 548869) (lf 1080947480969527320) (lf 548869) (lf 548869)) (node (lf 101166882275492) (lf 1035937872303718472) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 7674755343157132083220) (lf 5436465227) (lf 5436465227)) (lf 17249018097)) (node (node (lf 647185) (lf 1116978477548535836) (lf 647185) (lf 647185)) (node (lf 12148170915) (lf 1144040757645852748) (lf 12148170915) (lf 12148170915)) (node (lf 794653) (lf 8191237164420267802660) (lf 794653) (lf 794653)) (lf 3162411)) (node (node (lf 10805780631) (lf 9150404814656219037748) (lf 10805780631) (lf 10805780631)) (node (lf 12013887643) (lf 9372026979807314968678) (lf 12013887643) (lf 12013887643)) (lf 8121016421) (lf 3178857)) (node (node (lf 106113677893785) (lf 1116992771199696950) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681079912863791333380) (lf 828743704692031500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1657386792661942320) (lf 131948912148491))) (node (node (node (lf 872488965) (lf 9371972893730832941080) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1026930672914923592) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 999900282413105174) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3383707)) (node (node (lf 1812127763) (lf 1080949679992864796) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 136347495694422) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223393) (lf 8191291208715307974694) (lf 6510223393) (lf 6510223393)) (lf 3473717)) (node (node (lf 10537361555) (lf 1026919677798481972) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 828744803935240200) (lf 1564735) (lf 1564735)) (lf 1630363545429098570) (lf 3252619)) (node (node (lf 12013887651) (lf 9371972910223507357750) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 7674521151578461880332) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023651) (lf 6346382606463792283672))) (node (node (node (lf 13221601413) (lf 8412526031313100505116) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 9371999941716876279880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 7674584212968361459744) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 10537312403) (lf 8043600165833586163756) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 9150612001129799385178) (lf 101717107859607) (lf 101717107859607)) (node (lf 8634112179769926238370) (lf 936853188446388286) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178821)) (node (node (lf 1946329101) (lf 9371927873127721943092) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 828753600028393480) (lf 1581121) (lf 1581121)) (lf 16175177963) (lf 3539327)) (node (node (lf 11611185285) (lf 1026926274868248640) (lf 11611185285) (lf 11611185285)) (node (lf 4899512329) (lf 7305703363693911605260) (lf 4899512329) (lf 4899512329)) (lf 7986667575) (lf 9150395792063801491480))) (node (node (node (lf 109961364447364) (lf 8855301932278463594524) (lf 109961364447364) (lf 109961364447364)) (node (lf 62126769446957) (lf 1080983764853276748) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644636824) (lf 7453376406470775062560) (lf 16644636824) (lf 16644636824)) (lf 3277083)) (node (node (lf 10256777027746147745798) (lf 1144008871808434220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 1144040757645852768) (lf 12416639129) (lf 12416639129)) (node (lf 7449927719) (lf 8191246185913173721150) (lf 7449927719) (lf 7449927719)) (lf 3178833)) (node (node (lf 1826971) (lf 7379562420672666271798) (lf 1826971) (lf 1826971)) (node (lf 5033730115) (lf 7305793433487435923464) (lf 5033730115) (lf 5033730115)) (lf 110620845065368920025317422) (lf 100061329932299)) (node (node (lf 88859811120685952352403462) (lf 1053947873035288640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 7231844334202947633172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17181802684) (lf 8855337958876459368472)))) (node (node (node (node (lf 286739) (lf 8412697165899917639704) (lf 286739) (lf 286739)) (node (lf 101166882259080) (lf 1144024264971223112) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 828750302432985110) (lf 5302214727) (lf 5302214727)) (lf 3162371)) (node (node (lf 2214731789) (lf 1026906483659030556) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1144046255204073548) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 828755801064947750) (lf 69825498701915) (lf 69825498701915)) (lf 3309867)) (node (node (lf 10805780629) (lf 8486367063997741006900) (lf 10805780629) (lf 10805780629)) (node (lf 103366039781530) (lf 9372063014101892137072) (lf 103366039781530) (lf 103366039781530)) (lf 8121016393) (lf 3391851)) (node (node (lf 2885984291) (lf 981884780768084022) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 7453151215494289850380) (lf 125907571876035) (lf 125907571876035)) (lf 132507057660081) (lf 125351037157387))) (node (node (node (lf 1409392645) (lf 9150638986443679940632) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 1117002666804510792) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712328) (lf 7674737329858134196246) (lf 1712328) (lf 1712328)) (lf 3260681)) (node (node (lf 12013707411) (lf 8855464061865049227292) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 1144040757645852758) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7181475939) (lf 7674638261661448142890) (lf 7181475939) (lf 7181475939)) (lf 3408183)) (node (node (lf 14698127515) (lf 1116991671688069172) (lf 14698127515) (lf 14698127515)) (node (lf 69823216672815) (lf 7231817306008113594376) (lf 69823216672815) (lf 69823216672815)) (lf 131407546245323) (lf 3449251)) (node (node (lf 55528894275619) (lf 9150666024534118629430) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457260597442) (lf 7305604284502109274124) (lf 126457260597442) (lf 126457260597442)) (lf 1859763) (lf 8412417942723020161048))) (node (node (node (lf 73735) (lf 7379517370382741323804) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 119852807929932) (lf 3288719399) (lf 3288719399)) (node (lf 1613973) (lf 7305676353091263610912) (lf 1613973) (lf 1613973)) (lf 3227925)) (node (node (lf 99516071190661) (lf 900814488574951468) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 9150639022727563657306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603336999258325028) (lf 936856486981271620) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439)) (node (node (lf 88521223348365) (lf 1080962874132398132) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 6494019600652427411464) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16175177901) (lf 85768349646859)) (node (node (lf 15369281669) (lf 1116998268757835840) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 999900281742016524) (lf 13490512069) (lf 13490512069)) (lf 17114783975) (lf 8486322012608304431128))) (node (node (node (lf 614411) (lf 8043681221830785957916) (lf 614411) (lf 614411)) (node (lf 11216124835161333678096) (lf 126450683084876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 6272640672762163413028) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 12282175639) (lf 8412697176895033917484) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 1117024657037197408) (lf 12416622745) (lf 12416622745)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 1318945) (lf 900819986133090358) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 7674737322161552801800) (lf 13624713411) (lf 13624713411)) (lf 140203907735783) (lf 981890277923356683)) (node (node (lf 127005875298467) (lf 8486529200181396406336) (lf 127005875298467) (lf 127005875298467)) (node (lf 15705260235) (lf 828753600833699860) (lf 15705260235) (lf 15705260235)) (lf 1720444884563640382) (lf 981868287690899480)))) (node (node (node (node (lf 1204357) (lf 1026904284635856920) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 1035937872303800392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 828752501456273430) (lf 7449731143) (lf 7449731143)) (lf 3252619)) (node (node (lf 3288473609) (lf 8412697168098940895260) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 1035947767908483158) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451407) (lf 882806693175001126) (lf 69825364451407) (lf 69825364451407)) (lf 3457325)) (node (node (lf 10805780617) (lf 900818887963639860) (lf 10805780617) (lf 10805780617)) (node (lf 1548461) (lf 6493884492663606050824) (lf 1548461) (lf 1548461)) (lf 8121098313) (lf 3342703)) (node (node (lf 6644097059) (lf 8855419040162426601526) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 5682272791614206427148) (lf 125907571875973) (lf 125907571875973)) (lf 1085498367919390896) (lf 1026940568519524363))) (node (node (node (lf 4630683653) (lf 7084324429206577840156) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 9150611991234194735176) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 7305631313796454940698) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 14161207443) (lf 9150638988642703196188) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1026940568519573594) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772459235) (lf 936849889374634032) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 1286173) (lf 1026919677798563892) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 7231844327605877866504) (lf 17114341567) (lf 17114341567)) (lf 131407411962027) (lf 3219847)) (node (node (lf 10773348927598900822020) (lf 8043681241621995257920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 7305631306099873546252) (lf 44535120453701) (lf 44535120453701)) (lf 8523817079) (lf 7084324427007554584600))) (node (node (node (lf 1122313) (lf 9150404801462079504412) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 128649974693964) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 882806692772347936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277079)) (node (node (lf 10537312389) (lf 94563771973676) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1035953265466703968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307497435301) (lf 999907981276201030) (lf 130307497435301) (lf 130307497435301)) (lf 3293511)) (node (node (lf 846763051944411276) (lf 8855464075059188760628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7121298999747529801888) (lf 891813890416492552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129856929895) (lf 94563100622855)) (node (node (lf 8412526040113556504708) (lf 1026926274868330560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 8191246158425383026700) (lf 14027399365) (lf 14027399365)) (lf 2039929) (lf 864774697781821464))) (node (node (node (lf 81000834017446539126980612) (lf 8855337961075482624028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817457) (lf 139646433230924) (lf 16174817457) (lf 16174817457)) (node (lf 122060489244874) (lf 7305676355290286866468) (lf 122060489244874) (lf 122060489244874)) (lf 3227941)) (node (node (lf 13745439023113) (lf 1080958476085887020) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 8191264204709729747014) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 35736342700049) (lf 9150485880549023481910) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 8191291192222633558024) (lf 14161600707) (lf 14161600707)) (lf 139654084813034) (lf 109957605818379)) (node (node (lf 11208532105) (lf 9150620994035402981440) (lf 11208532105) (lf 11208532105)) (node (lf 5436448843) (lf 855785094202769428) (lf 5436448843) (lf 5436448843)) (lf 1153061708850118878) (lf 1053925882802569240)))) (node (node (node (node (lf 1597587) (lf 1143997876692320280) (lf 1597587) (lf 1597587)) (node (lf 128654404575394) (lf 8486484168583169130568) (lf 128654404575394) (lf 128654404575394)) (node (lf 62127843418185) (lf 855785094336987158) (lf 62127843418185) (lf 62127843418185)) (lf 3449251)) (node (node (lf 5436219409) (lf 9371927859933582409756) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 1144034160575987798) (lf 101716973740197) (lf 101716973740197)) (node (lf 17047478490) (lf 999900283486847014) (lf 17047478490) (lf 17047478490)) (lf 3309873)) (node (node (lf 1269787) (lf 9150485879449511854132) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 828743704423596040) (lf 12953559197) (lf 12953559197)) (lf 1621361844068057160) (lf 3482023)) (node (node (lf 15235063971) (lf 1080963973644025910) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 6493929530858903093260) (lf 47833655337027) (lf 47833655337027)) (lf 974899) (lf 128649974775819))) (node (node (node (lf 11074084997) (lf 7379508363183486566428) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 9150620998433449492552) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 7674728324857902694426) (lf 1794259) (lf 1794259)) (lf 3326221)) (node (node (lf 29139004497941) (lf 8043591158634331406380) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 1117012562409160794) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 8191246178216592326704) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 15944730714125) (lf 981883681256456244) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 6272631650169745866760) (lf 1564855) (lf 1564855)) (lf 1071986469458690218) (lf 3408255)) (node (node (lf 99517413499043) (lf 9371846814931498893376) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453641) (lf 8781388846397831544844) (lf 44535120453641) (lf 44535120453641)) (lf 8523800679) (lf 810731500911099928))) (node (node (node (lf 9740205143286557491204) (lf 8043645193033766928412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449600047) (lf 119853210615884) (lf 7449600047) (lf 7449600047)) (node (lf 2040009) (lf 999900283084193824) (lf 2040009) (lf 2040009)) (lf 3490073)) (node (node (lf 1237015) (lf 1035922479140929580) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 1144039658134208608) (lf 136901614297269) (lf 136901614297269)) (node (lf 1062975421309026468) (lf 1071971072872398928) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195211)) (node (node (lf 1564833) (lf 9150620987438333214772) (lf 1564833) (lf 1564833)) (node (lf 9445602264933327044768) (lf 7305766411889671651336) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129856897071) (lf 98961147199499)) (node (node (lf 10846928735012479320070) (lf 8486484164185122619456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936859236700815496) (lf 7231817312605183361044) (lf 936859236700815496) (lf 936859236700815496)) (lf 140754200477880) (lf 9371810764144247308312))) (node (node (node (lf 11543879812) (lf 85768350040092) (lf 11543879812) (lf 11543879812)) (node (lf 3557187619) (lf 1117018059967332428) (lf 3557187619) (lf 3557187619)) (node (lf 794715) (lf 7674638258362913259556) (lf 794715) (lf 794715)) (lf 3227943)) (node (node (lf 1261021641035644936) (lf 7379517383576880857140) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685041819) (lf 9372026978707803340900) (lf 12685041819) (lf 12685041819)) (node (lf 1071983720075411622) (lf 8781650092559614853200) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795)) (node (node (lf 10625756950164750401552) (lf 1026920777310109750) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 6051198665889813790732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211025) (lf 6443073547)) (node (node (lf 12416589989) (lf 109956934762568) (lf 12416589989) (lf 12416589989)) (node (lf 5167996941) (lf 999900282278887444) (lf 5167996941) (lf 5167996941)) (lf 1148553160883421374) (lf 981868287690981400))))))
set_option maxRecDepth 524288 in
private def p25719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c12347358d860d321b8c37306e216ca397c0591afe379a393c6a50d411c8e07c8de685ab010c6f142cd859a16ac16a471f83ca366c1d2471780a635d2369c0530da5184602a86108ccf095c333471581323732389c2511b691c4612d8dca8dff09546c5405d809e017202cc04f00b1017e027805e80b7013c02d412180d604820efc05303bd01de0348076842b01b410a412380d6048a092c06b02490e9602a83a480e701a403943e780de0f9a1d1c05507450e9e02a83a683c7014c0f141e780a6079a0f2c05303c903a602880e881cf014407343e580de0f9203ac06900e9085e03682168de71cbc37946b18e5e1ac2349c7390d25185639386148c9f1c9c32746dd8e6a3702307c7350c1d1b1639a86dc8d871b1436146ab8d8a1aaa37ec6ff0df91c3638f87108db71c7c36d47038e3e1c0a2d2c73d0b491c2e39e870c8d731ae438b47098d721c2a377c6b90ddd1b3635c86cc8df71bec38a46f98df61c2233cc6fb0cf11b2638986f88ce71c4c33946138e6e184a33ac7370d91187639b86748b4b1c8c2d240158c3a005230cc6190029185630a80148c27184c00a460f8c1e00526f3c0a701cb01440724d4d862a3532697c0491a5d37961ba83aa9a3f010468f4de3829e01f26f0c06b014a04e40904ddf8986008a6eec22f1bb71a9c34bc71f0d2d1a2e021807c8d130c7412141e180a61a2c0f086889b5b094404d834904d5199e03686670241369e02982b71b591b9601d807c8d6f0f4421a46678cce085a346c56d0bfb180c2fe46678d1a199a1afc6fb0d6d0d5e1af85e306ad1a6e24888e88cff1ae437246618e6a198233bc069012208a4018807283c31c9c39b86770cfe1a6c0da81e10a0a09b2341c0151b4e1a0a6ecc0a301ea03921ecc04107b1375e4c989970a0a2642323c05303c1022e323808a9bab08846e9c03b00fd05f61a4817c9ba31b3c3144dcf85ce0b3a369c6d301151b7e39b86de8c83013c04586410e6a18a402e80051ae936460458d9101cd37361e284249b9701ac6e54d81856e36026e5c0a7056e364a373c6e7084d372604586410e6a18a402e4dc7809e03e40734dc5894a10aa6e1c62d0dd5185e02786169b8319040454d759aea07826dfc0d908a11c9639c87250b4936ee0278dba9b7b18b434e4061809e0182089c11302a536ee01580589b73013c6b74db7809e00b41e3805a9b6b0d241374d81809e365c37d868303be003c0028d809b2f013c31886591b2d1b4e36981e49b6719543324d83802a022c6c186128d1f1bec34746cb8e4e1b2a36cc6b90db1190e321808a9b0b022c6c281209a3b022c68e84248857022c2158d1d9a3a19026d8cda906a136be31686389b5b029c072421380da084a346c7130d1936ae37786b90c7d18f634786fb0c7936a639686be9b4f1bec30c46f78e721bda3a2c55509f91cb6397872c8c93192404546f58dea1bfc3a24d659aca0a5a6d2c5c1092217c26d1c6ab0d8a36863998d069b3f0a5c35586c50e66176239dc73d0e7635a2343c7350d0d3666393867e8c5b1c9c3164d9380a2022c6c880e89b1f1a246c9826c821b00f408646378e6e18da6b8cd7104d9362e03680530326366410a867d0e6e1a22369cd8f0cfd19ee048822904d9186e01d807a8c2319ec34186110c3618a436b8d8a8c8b191404546178116190432286110c2e18a43698d8b9b1601726cec7270da5366e34186fb0dad36660c981e09b2f016400180e49b2b18dc6c9c7370d3536366c6808a8cab1c9c32a4d918caa363e39386449b1b191c69180e48d3f186c34f4d8b800e0e92328c7350ca135be02c808b1ade18a26c4c7130ccd35f66be867a9b0f1cd433d46638e6e198a367c7350d9d36163318d838e6e190a32bc6570e261a026c0c0e500b235fe3288d7d8e6a18a26bdc66f0c9b1cdc3264d21807634826bcc61b0d0535de39f870f8e721c3a6bac6830116186c3244d7384d635c604586991adf1cd4320471d85d2177a310c6210e3935b60e68d2a8d6b180c2b785f88c4b189435a4d6b834606942d946278c4e1cea6b4c5b70be1359e2ec82991acb1cac351c7390d451bc637886278c4e1ca42ec4d6384c20d2a6b0c2830555357e05d82989abb181c2ef4d5b8b6e17626acc19d0045355e2e185f085e70c6406582f29aab05e41a64d53857a1ab635d86a58e7a1ab2179c28505e60aaa30fc6a5069a187c35f4d518e761cf43504d4f84fa0a626a6c28501a60aaa6a5c0e10579197e2e485f88c47188c32f4d498c3e1ac415e4d478e7a1bc26a2c30b061a350e148821e9a831cbc3524d3f803a007c2634d3d8352087a69dc5c704d3038422c417784d205dc1a84d398c02177a69bc5c306560aea69ac30f1a67066c10f4d31866e0c2a697c2a3015e0372696c37507d534ae175831b055134a66948d2b0a0a14445424d2b951a141c5414d2994fe29f42858a789a4f09b433d87350d31349618b830e821b04340334d238e26195a0cfc315050a0aa20cec19d033e16ca690c11707ba019a68fc11707b6019a68ec7350dcd346e0e684e09a330dbc1f54d17879a34561b683ac87a70f4c1d643d987b2019a689c1d50386008a688c3250bcd1c0639c87009a1f13dc6814d0d8bde1ca4685c73d0e7534262dd85d89a0f16f42ec4d058882110c0114d03834207c2115c2670455340620f842314e9) (q (ReplayFast.packedGroup 6 0x28d45194f2d87ba19a2795c18d04b6077a794c43f08f13c9e2d983711e4b13040114f2386ce0fd41f24f218342087a78fc039078613341c34f1d833207c278dc21b048510ae128809f0b0a10aa78cc47907e5189e31385ec9e2f050c0bf435f8ad613fa198c35f06613c5630185e69e2719e40da435586aa3ada788c45501cd3c3e13383509e030f1c7804f0d83fe136a378c5bb0de2115a785c141011e01d2784c0c10c9e199261bc02f011e30da783c4d91e0b16b42284f039dea2d9c1e18b6e9deb0ef477a4f01879233ba77fc315055d3bf60a5807c9df715741958e889df3064c38b46e189ce1b8258ecb7507fa2c7277bc12f05160c2a0cbc72b0d46353a0cac197032a169277ac3b916d53bce25a84da9b03096c6c04ef18c163ada281c6a3053913fe28185a709fd3bbe61080f918ad37b61dd8cce986f05046f64baf975e30dc09f8bb6975f050409c8bae9ddb16dc2f64eeb831a363a774c3370bf13b9e1b483e49bdb01d46f680c09dcb3b745ab4e13802600147094ee38a9a1362770c02d00b60e1c76fc6750c553b761df83c519953b6e2e682e51ca53b661de83c916e13b5e2a885e69bc709f46f14ed59b160a5a136cdbd04d93b4e19382d69da319d41c24def8a0237bc2814b2781ea2c9a767cecf01f203ec5ec4ecf97ca03dc6074ecd83ce195c0744ecb965603d45914ca981f2317a5ffcb5b184e03dc5ff4ca59d9632942728ca89d9713a42738cfa9d930cac6ab8ec786963b1636187469d8703e407d8bda9a73172469c4ec18aa2138275fc4b50a013af631786d5077e0e8c003805a8a7714e429d84fa9b1f093c38b46118c22191a371c31706151b860c6825d0c8d1a3e2128d8f0dd519a601d80668c7b101c1fa83e5070a159e36586e084270f9c2b386fb0dc5048611282130242000c007863c842719a46c4868f0c76084c002807280f738cc03d463d849a18f2324c0510c9116661be85b28b2f165c2f085989b67029c09c80f51b653aee29a8eb986fa0fb2734c3131cd13ade18985e69d6b15bc2e785f69d3b174419d8e9c9d670bdc7294dfb8bca05546fd81529d6312d426c4eaf851203241574ead8aae12c42934eab871e0e5c0114ea986560d32753c04701053a965a38c9707763262751c5cb1ca718242ef47059ca61c126becd7d00b93a86032820e8d6b173c35a4ba39d422e9c1fa8ba29d430fe41fe8c2c9d3f172c2ef4da38a9a179a5eecbe517ba04ec5c34c739b460a62637cc7318260adc6374d4b8b8e352a74ec6050bf538562078e149d3316f474c4e9b9a921d0274bce9705793a6615e85d91d2f18943994e65863a399274ac2610b0d06a62ce85a108ad069e0d381a90b653a4e2d981a9061d3a4603f832500f93a3e029818d0c1d36460538d909d1b01bc20886dc9d1708d403f4e898b7e17ba743c03f00cd38d628a8511147928d6285850f0a0e28d239dc73b0e51382e25784ce8b3f38d468345459c160e8a160c3eb0a890ae615c859f05813a161118212842b149410a4e83804e0fe403a4e8188de0f9231ec22500e618f41094e7f89ee07c2737c0311cdd1ce639c86389cfb028c0538b7a9cf701fc2a784329b2301446c84e79809a008a73bc11700cd39d625f8e738ba616ca738c41709ca0e92737c3f9045201dc6cacd9504d939b6294832704220c22735cd410d7d39a61998e6785160c2224bc4970ac617b2732c27106c1398e17882aa8197032c1554e61838a0aa272fc6090bcd39762ac85ee9cb7151c2f34e5986ea0eb272bc6070bcd39562a6859a9ca71aac14b4471892a11c2728c43f08a1393e30582770b29393613e832b0579392e0de80228e170c6c15546918e161a42724c21b1a4914ae2ac852a9c8f12dc29e4e4584f60a62721c60b04ee0d82720c72b0bb138ee71d82989c7f035c2284e3d897612e40114e3b8b3e176271cc43f08ed38de18b85e69c6b36a41a64e338632179a718c0d9055d38be133822c9c5b10fc715c12f08f138a60e682a89c4f086c29f4e25896e136a711c21b06113886037806d0a59387e13883589c3b1cb42ec452d895e14b270dc0530dae36746bc86450016191a70cc36d079e0eaa70bc04700f938561b483c11c270e946e8805c866309441a483309c2300b404b8e0f878e0172706c4bd0a79382e6e8805a9bdf12f42bb40e5856e03926efc5491bdd0856111818f042933f6023807e99ef163435b44c5898a377a67accf70816105467a4cf799fa102467b4e09887e11f2703c37906ee16ca6c2c06d04ae36126becd7d0c8d369e15b8da70cae077a702c48d02fd380e2d385de9b37366c0f14e0185060aa26ffc3d500cd37f61b683aa9bf7010c03f4df9804e0f14201805b1b5f36bc03a4df78d5a0d2a6fac4b709b115062a3856d0a811646138861a8b1f16442c785e69be711a40924687814e048210bc2570cc21a1c090800f042d08fe022823f00fd37c61b283a29bdf12dc2a14d9b9b360e9a6f6c64f0c7137ae242817e9bd3100c03a4de3852e1a8c35e834a9b9b00841cd4d27849e139c2c08d270c8d372e22a80e88dcf1b743734dc1803a075a6d9c0e71b66048a6c1c3651b0536d63308120833b06740eb4d8f8c5a01726c5c5a50d41091627483650749090612285e5048108561268d8f042935d600e80b50556075a39ec62d00c11ce631680588e6f) (ReplayFast.packedGroup 6 0x2aec6c7839107260e6450e850f15723bcc83c81ad1aca263a6c7c5b71ffe17647e98ab887c70c6482090630a9a395c7788de307c629d42db8fdf07220e4c1cc8a030a1e29bc77990791b1d3f7e2db83e31ffe29bc2ec87291a1611b47ef4de38a9a395c778907b206a15342db9071072641d48398ef31b1f06b40cac48120b6405c3bf827d06563efc6f186a104ca342c35284971e8234dc23581951b1d41ee2a68e57206a41c41c88393073241e4839d07520e541e614584b50ba616cc68281ef20ef0eac28050758902143c50150719ffe41c4839c48114dd41c67f1849520df1204528506d86323d44835c16720d305b46a250679f060cac7634d5f9abe1142832c8ed20c7120446d50618516417e18c905d82520c2a116c3190d2a1afc1a58351064e05bc1848159042201c4116505b931e4166240897ca0af2af482ac48114e5414e14583410615414614583410611413e01182911e4d3f2673483331f911fde54584630fed413607082f7184d3f1e3008fc6a097099c0d88de2a0933c846e750478d261caa822c48508fe2992821cabb20831204538503f8a9e38da81ec48514113e4e2478f92a077121423f8a60909b121c42650398656369281bc48711a13df605f81711ef940d681a848108fe29d281acabf090a29a2819c0cd08cd40c62e984c10b6540be24a848f154d40b68168abf090622a2816c47f2057121c44e5029924a409e240893ea04b3c841845023815a0c3a810c21f061d406680c847f203f1214535501d933611fc4c8501b9ffa0fba80cca7709022b0280bd015138a12044ed501588fe12144e1501394da40462408ab6a01f3414228900d81763e5a42fc85f08fe2182805c495154140262d783089097212c244892ea00f1224548500580960e6a801c54d1f89400625d81bd09b53ffe2a68eb09ffb10fc09984789ff70b9c7d945039102122424388db0362140c28a8a028a0711843f88a51017e140c6844ff981761142443cff9110e12144544ff98912121c53a4ff58ac6026c77544a38656341c7c487290946342c6ab48819fea1214243888090b7216c7fbc9c50912218242dc485090e216a7faca6d09122282444c88914ee12244554889890a121c4444ff395be1214540484190823fc6492848910892106242848710813fbe21f8fed809a3fae02484509fd315347bf4fbd8a9a3ef27f3c28b0b9a16ca7b5cf6b043d3f961958de29fc73ee46bb8fde9fc33f844bd4f6b89763daa7f0c3271ccd3f7e2b085bf0bd9390613e87251c813ece0f68fb29fbb11545c942e5851639a419985cd05ca3c841674fdb892217b27ecc133068611e42d485fa9faf2564284895e9ac70c9c6b14fd584ee0d627e9c72b0e1e3ee27e8cec71f05392e0e78e4a9f9f06c46b2cd651a0d3f360d88d9f84fa367a7e5c6070e393f2679087608e3b173438e4fc78b9217da7e2cf7f07d9020e02280829f8709842cb4fc183623efe13e82969e9b0c647a6459986f616627dec6070b253eee1898e5e9f7312c42b085269f6f177c0fc85949f6b0c4c145833306153ece2e987609f63011403e4faf84fa3eaa7d6c2731f353df61958f7c898f0df42634fab835a0a5a7d4c20f1f4f1b941254fa5888e04d423c4fa38b5634c27d0c3410ba217ea7cfc2730b3539d61458e749f3b0dd41f647358e6a1d1a7cdc1c904853d761b78f5c9acb09f46b24f9982ea05c440b4f978a0617627cac0c700453d667ac88629f27124454a4f9182e23e227c7c5b71c393e3617082cc9f1702b406e4f578c023d5a7c4c32b0b3d0a6e13e829a9f0f09841a84db19b6217627c2c27304953e0e2e1832b0bdd3e061a085d10bfd3dfe1be836f09b13df630f8d4e9ef712d47b94f798b7e15742f64f77867e0b427bac20d0466082a7b9c5cb09f528f62ac8561147930a60708c289ee315642b08ae28a07140c3954f6f892a2a8a7b6c09f0dcd1cee39d85d89ed7066c26f4a3f947e290a0cbc1971a0d3da629585591ecf1c343a185ee9ecb074c26f4f638aba3a227b0c50f15ad3d7e3ea83a10fb53d760e484de9eb707242704f5982e61f627abc5c90bf51a3e04c868e8427104c109412184a204826bac0ab1ae93af604c8ebc8c7b0d9c31e4da784b6369a79fc5af1e7d3c6e2a58f1a9deb0f0477a4e358a0e38d26f4c0931bd111c621c84709bf3024c6fc471381361c4a791c4071e45032e19180ca9e1700bc7854f418656355a712c54d1c4937660288dd89a630c4c6984eb5850a3d02723c5491c8d34f63018eb48a6f14dc69e465f8c02197a7a9c47f090a1df23a7c74f09121dfa348cf5300d201b43ad879d0d221e7a7a7c53304763d3a7a2c54d0afa3d143c14f4f9e9e01fa7aac3ef07da10fc1b784509ea71d6c0d8879c9ea30fbc1f6837b1c553d3e00c821e9e9b04bc7a5c4790b620c3a7a4c1b1045d3d1e2ef84fd09f638640fa84dc9e8b3d14034806d0f0e1d642a381b10f0a1a4611786911c413d162a787868ec30a2c167475f8ebe12143b04f438b963aca7a0c31506113cfe1858311062e34f279ec5af0a013cee25b854909b5360607c8d809e7335fc02d4f37850a0c541854f35844636b2709c5390ae9184670986109e6717142dd85c116113cc6289850d0a2e2bda797ca3f1482155c5234a3f8aba156451d4a37896a13ea51ac5050a26144451f4a33946e))) (q (ReplayFast.packedGroup 6 0x427667e8156a0d717248359072a137031c228509981b2073415750558962155c2945033a06611420cac31920aa065284bc5170a1a257a84ac57709f54246242892a9a271214496493d8882110c68949339266251c246893c926712442478932832b065484880d9211d424e0ca908ea123114422184410b5a065426e8d13211f0fc4814508d89022492845c319061642260af8152a10f145c48d5085922e420628b894ea0e3031c06b802287e3121423f8922832b0fc40ca9063887e04bc616ccff08f906561f88399072206548318c2c98e7363c1854c2d985a0fc41c98466985b30b41f880cd202e0c640c38c72985b0fc41cc8391032a30b4831c5c908920f8c8244c2d87e20e4c6168466a0bf113c0ac50498632363c011902582564082616c3f107220e646c790810256008c1f88449032a0c648318c2d019a0a441f185b5206a1764396848508fe299c46c8267045931ce67e8158985b0fc41cc8391185a31cc82f8d8f85220a4c0114c7387e203341cc8391206a409482d827d064e0c642ec859f0e561ca40b786a30d4a054c7df82bb02560c0c18281ad03b2008c25d81aa985b0c640ca828b06821744824830887e306547c08c73032a0fc418c90631b1e114405d80cd20e217247ab8fc720e60c9c61685b304f6405414c86a30d7a0d340bc9082a0e306546c7906d20e20fc27d1cfa320e541c622880bb20e20a643558733206a341c83a5079866e0d6a838c27d20e9363e0ca906d07e20c642d485ad20e6363c8388327202a41d48418179069a41e435e5083890a11fc3f74d8f832a41b41f884631b1d4206066831902ae408400c807e9b1f40d483a85bd0bb21cac35185ad1b1d41d6242847f12f541b618c812920a50fc60ca83f11f0312747164d4984ce0d2a1f8c3f118e70c6483543f198e60c640ca83f108a202ec7c090631a91415e0e784dc9a9335247ab90349a930c9c19b905b04fa0a6435186bd202e0d2c82b826720c930b625a857487e3065418c907108820fc418c81950b5241cc83a85b1064e112c18c819520c631cc81a905b04fa118c6169017090229cc46d87f114a2099c07085c71a9208b2639c195063231cc21f812f08a211f482980bb07da0084810827b204a359a6a2c3371a8940962dd85bd131531ce18c819520da42040b58c7305160d042e8902505ad4206836831902da16c483ec167061541b618c819520fa3e04639c451017641b4639905a9f030a2c7c083410ba241fe18485370b6541f60ca831920ea16b482d907b8b7a176439590798d46363e13e8d8e9af703046bd817ea0eb0d0483850738c0a0cdc2fd50718b6216a42fd83090bc23daa836c27d20b5418e2a68f14832b0c640ca90559c5a04bc834504f890a2a426f1c48515192a2e2428a8a99ff0dbc1f643ff8b6e359a0cac49f03290f8e14884bb0b65065680c8de30726065482a906307c610b423f848507fd29a6210841d14410ffe1cc8393072229a45338a010ab2108c527849119fe15cc22484b50b960ffc8275063a08a065282acde307320e4c1c8819520aa11fc2428a670a2e280282ac47f208a153477885b70632121480a84a30bb225ec3958729051641e43878d0b14c6410625885611cda3a226f1d0411bc606541f18e95208a15647f084910b8217b43a18621090a40d423685e120aa161c211845f1401415624288d90632098413390151d660bdc2d485ab0b4e0d8422884dd029234d2236cf0701ae11b426c43e386320f8c81a504188fe06526f1c1951bc611fc2db90451d2a156431384911fc312145274e95890a299a6afc4370b46357a6f1c54d1de23ffc18c904508fe378a4e9c49113a5378e2db8485202a298c25885610bb21cac394870f1a1614a42f78f8304223f820cac19520310f8e2a68e56832b0f8c8218195157a15646f1839314be10b450e841f0a2e2afc82089db1d660bdc2e5857319bd378e1f18abd0ab241b418c8a5f1bc62afc82089db05ca263c616827d1526033440680e10176182454985c10ab20a6435386a10d52188468586230bde0c9c22f80fd143a05bc20f8e9506b930b64c78a9314be2af4228845f08c6110c2168a1d101a03c420f80e118620fec616504191da099c8079067131d403e47682671526170483083271fbf3b1c2f74de387c6378c55e4fd38e663422733c50b1571378e2db850b157212d426e81ad039e06f4807446d8b5a12ec25c8f9508a10656821819507c641542ac8481206a294423684950b8210e480b85ed05ca1cfc82d827d0e4a12c47a18a6e88db294424a846c9b1f3eac26e446d94a217042f687470d86236c133834b1d920c9c830897c832b0f8c0ca839320aa120428b8a02832b0f8c0ca85b7063212045398d8f12fa09f42ec85590b6e1cac394846d0d46342c10882990bde02ec19384510b620c226c7c5b71cd208442ec846d8ab21cac394870f1a1614ac2368eec832b06548314525892a3bb20cac5b7090229cc2858a6f096a13740d681cf037a34140ca84511cea3e521ffc2930b650f8e18c854d1de2395c1f18abb11da276c55f8a5f1b1e378c1c88393073228742878ab91de641e40d6898f1f7e0ffc35386a10d2e342c11785251f05378e2a68e57157e16dc77889db1ffe176455c872b0e5212c42b0870f1a1614a47448f8304220c9c733898e9b1f0c642a68e57157e) (q (ReplayFast.packedGroup 6 0x40d21fdc48512f50fc613f9011045a0a2c1f8847f13110fc613f822d050a0fc2140c3271d3109fe11685b1125508b62b1822d094109961329064845b08b47e6873b0ac6270c71084af04ca23ac47688c908720bca132cfcf20b508b62b184a10ac6270c8328fcd0e763f444e1856307f61d14837873b0ac60654348822c84c7110483b422d892a10e40d885b7095e17647cb872b0e521cb405d87010e4a342c6a3822d1c1609fc140849708ae098c132803700aa360a3a2c48113890fee7e781b1131e141c55c85d303da297c2db84af0bb23e5c39580bb0e021c3c705838107f6114429385ad0e893f462b189c320ca3f344e18fd120321cec7e6856320da3f3c82c4fd18e76158c560906d1f9e263a792c4bf1e493f362b182e51386430c55f4f8f898242c2769cd471a1610e424a84590be2037c7694e63825e0c2a39dc73b0ac6403c846473b8ac6398c18c82e5138624fc06c82ab1fa20aba37ac5c101c23d0437a84588ac711fc2b1459d8b6e1cea2b1c5632022403c4e183f10b3a38860948fb49ad30b844ca459d953216724cac60b1fa91a6e6d28f8f0e81158e8088319132a16dc4e185630d3617643948d0b0dcf35a4193905c8ac7121481281b1132a270c80885b7202a17647cb872b0e521cc439685150a2202ec351870f1a16351c37e822d052e098c13285a3208a388452785b70922369422b8eed069201542b186e7095126564e1899520da406254ccfcf20e9265681290111386262624288d9131206c48068995095e2a6421b85a308a20e04382c7051c1526564c48fcd13292a6654c897aa01b26248065025a01e270c1f8501185ca270c81a4a5784fa295a4c4c5bb0b7a2622807c31901b20abc0948d349fa30bbc0e581bb1ee234142288f81871a119a7b8c1bb0396008a7b3c5d303da12fc1d485009dab36ac2124d3d82da34f2720c6c50c691c8604f858304a635c2179c5bd1c810b9617282f3032a17ce53689c3202117b619585591fa10b9617982e50943270c82142e5938612bc17983190bda0b9483584a10be61c8483784af0b8210e4240892511b625f40d88a9984fa3b52390c93f11da263c0d8827d052e1a9c3818e0b08be2a62250c3190bda18240ca84a08be72b0439088f88bdb270c17985ed0fee17cc8308327202e40648148f710902236c52881b10b8210e424a85f10e7e1d043a386a30de61b0c2318f670fe13dc64e182f30bda17cc80c90171ee23f2c55e4f7185e6156480745f385e6270c83282f313861fdc2f94f67869a0a7407a84589d8f099c7634e9388be245a731c319003a4092390c9a315521c844a94d8b94a2125453b4d51892a29426a1c98f06562b022f6c1290bd917ce22f84af2052416c0d8827d1f7e1a9c35087031c162a6424085f314a12a6652f838314391c860d8827d0872171c6c58fbe8bdb0c642f68d430c7b0d0c18645f38872171c2d245ed863217244c1844b2115133e7b885f315e10bce179863d1386133c24f847f090a293c18c82e508c617b42489075209a420a31ec4cf13864062250c28505da42fc155814909423ada2f6c16301e200741499020894342e42a942f3832a270c81d847f0fee0bcc26789c3202a40642428a4f11b2248c53384910362181c532871d12f50bce23f84cf13860bcc80a9019090a41141f88a4f11b212bc2ac81b10b82124413385ed0e7e1d0c38086930e1e188470582310a4e161c289863c85e7270c80a82f31386133c18c901908fe12842cec48511b1128624290450942293c2e0859c8c7b00cc31e459d850a099c2ac859d0bda161c3a384a70d863c3a250c26708fe12442508a990ab2161c39086c31aa1377624784911535354613390a90ffd34ee23f8ac88d37123c34d4a659e8235447df4a57836237723ffc48f09221ffa4e9c48f13a528267b389cb895e14a24e1c43f1255260e7499020925704bc18c90691c55238623f89dc8fef0c6414280d91cc51aa6351865c899f0c6483584cf032a3e0481d45a1890a2812267d0cd08be41b42eb848508fe270c8228a09125623844e5812f087e260c0d890d708fa168435386a91eaa1c0c31187f70176133c0bc83c70205270e23f848520da295c69d89c314ca11fc242907511b209f40d882970d4e1aa438186231c16118c1e387ef02f2293c0708100938729944e14d3b88fe1214866892314cb12747a84a5788fe121422f8f811401260e532898321ae38b43508a570916351c69d87f6a1af23847e08982a1ab04bc70450d385f234e2868c12f2115433e1b8839aa19b0bc469c50cb8b3608041ef50c99c0e0eca863c5530bcd42fe14282ed217d3d460978f5108f5343668685d89e8f12d47a350c5816e03c2065c2ef0195430e2408a749c530bc471450c1839a137285fcd35055142f66859040a17703540ea82aea1730bdc72150b789223de285ac04702ad39b617c85de8e3715647c14719872e1372089c119022517ce2ab8ae68b3b1c6c38c870f1a1617b42f9859d1cd942ce1088528a16307ac28050af896a1372856c54d1de542ae2a684e0a15305e41a850a780fe055a739c4b51ce542960e784e09bbb377414b50a384fa16f415d50a19b1e0c22849c3ab09fd418e2db85bd0b7226b2824c4bb037a137a0cac19507320e4418c9063050a036415781c32091418e0ca90632125427e21084231225) (ReplayFast.packedGroup 6 0x17941ac8453095a22a426983f7114d134e17b899521710fde43f88a307ee22942a4914c87ef17842f288a309a609c4130855d0afa0bdc29085531db6394c2d585a709ba0fdc744832706b6347c1848d0304150fde39f87430e1e188475683f70b0d134e17b83610a0a2284729820f0b4e347c26e44ad88a6228c6b684ad0a16229a256c54d0a0e2282229cd6d0bca21847a188a908a6153c2a6883d1142134c235c9951c85114e4308d6d06b2229c7a188a908a62284235851710e111ae25a839309b9114e28888a886b321840d6846b1142114c4518f4311520d6428888a686b3114c4518f43115217942f0854f04ee20f426984ad06b1134e17082eb10a63f3c42244ad82be390a229c5e50bc216fc2568505114e09dc2a388a50ac2134c283835911520c9c8a28fcb108a214c13e888d08a60a5a269c2f70a0e22a2235c5510a9206f40e6854d09a6229442288a72292228c235827d10a6087c734446b896216fc0e688451f561a9c350870d1a1616947568f79086e11ac1f0848b08ee22528a4c1cd108a06b42f48f43115245246b28852a29307b48a3c5d30aee13f28a2c5e5094226560af8994a28312f427e4185830a0ce619c83569f5f0c6c8a04d6d90c245148a3872b0d4635b44508f43114614142fa88a69adb0bdc76d8e5310a616ac2d38d6d09b63ebc422514590c222a42db91470e52342c395870f228a228428385111146229c30582770b2a15542b585ef114a0c9c4e582112295451645485b70bd2451c3948d0b0e561a8c8a788a70c1609dc8a48595035a07342aa88450bde0a5c1939144a29f142c28b88a3219a21c28a6c5051141452613b860b215a165426d84b70af5451e8a488a70bea451a8a2c31304fa0d6417088528beb09dc189914488a71a8468586a50b4a17d422982bca2934524451850b1f7622a28a5c313061a056c1ae51499e86451e6ad88a8a28b0bdc304835902be0d828a1cf4305ee3b6c681820685b30b646b0514185b238026b9c09f081635ca89fc31d04ea182c1ae513d809a430a89dc54f1de102ce63980b300451c9e2e18726a27311bc61c4e9b8b863a6c6ab4dc9809e3722872c029014a04e404a812321ca016a89bc3f51e3d44d60528122a2670f7421751318a7215da897c07d00360faa896c4b70a7d44ae2b68594a25315b429f512784e20822892c31f2239448e1c985511d61389e25e8e26a243170474d8da482f71ccc36187310dfa05ec254809f06a132a66138ca916b5447e18c830aa23b182c72d511b8a720fb288cc27d2205445e2b68e46a22b153c30582750b29444e03e824aa2230e4c7714e23862e388a782c5511e0a137a713c54b1c4d437e2a690cd87263ac2341c18d0d063caa83cc60520f133d62458cf4a177151c86f44a1863612827adc32321753d1e2a88f5a9e370c5c78d4ecf8aa23b3a75ec3152199078612781e09b1b01446c64dc78b963d1a2a2c3c5005a016a001c0f91d7a0efc6918dc70022000c2a2510f807a019a730c3211cc144360b686b49a7b34f435a510b89b240047555109838a067a883c6630d0d44162a684daa20702fc6b35079862641e2880c57b0b25415e147828d096a3d9c7559057208543fe2f1859aa1fb0b440fa82d6a1f703b416950f98b5216ac05c502f8a9a40048178325039209cc27084db049612e40238f4aa1ef12d487ac5d303da41da879c4b907221362090c091024143c62a690ef87324292876c4bb037a07a414681aaa1d70b340f984db21d316bc2d382d0a1cf046468f820aa1cb198c31550e389ea16ca836c5d30a0140be2a68195096e136426d81cf037a0e447a5cd8f1e9540961cc90249e9741b40114ecf8976070426d4a9da05e2a7455f4da9804604ac6394b359e663d2a1a7cda9069d2c9e7678b35164e2c7a870c3910882114286fc56b0a7d43762f18158998b331466885eb19a5436e0b3816d061543662f18594818b0c8c062812d02ad435e02684d89bd300cc6f450cd850a0aaa861c36f004542fe05180e699eb104467a437b86f60faa858c2d302d20b3a30fc61f052d1d162d885af0e89049e093815302ba02e2726c5c31c99364622a8d90a11b111c09683ed08f9420e1f684768e4f3efc3938e4ca0db031c095908aa0d710bc2cd4e978b6e3a5c6ad50698ba6410c2d950618052016a82ec2d3016e16ca82cc3bd07922d5a822c4db0b5e12e425d82af018a008a143c2870512008a812c32307224092821c28d051e008a686c5b71a19189e2db8626a04b036480a4a9d89222a724e8c9d1090a27b280aceaf055e0a1c01150118b620b3a3ffc7ff101a12544004815902a4036246880a9fab17542d94fd19496107454740b18d621d02057c0af016216ca7e6c28f059d3d760b081529e9716e45574ed3925a107448e4e21884629a450049c384360c944e1812f1e96360e0b6830c9387086c25b854b0a863d741f5496782520c323e9c9b512ce03843e949898b6e16ec559492b8a0e14444ae48eb825e11f23a2c37f1b1d1cee25785268d23083474382068be7142458245638b823b4a134c49504d112861758e42892f3dc415443f186560d2a134c43904d109fe19587351f0508b618c834320b9065611681950be6065411689c3207509962428926845b128413f849707e208b41458264894308b414283f104fe40a224bc2e504fe)))) (q (q (ReplayFast.packedGroup 6 0x2cfc1148b4ea0f7173c25e907a9f3f178c2f28f9ea2a3153c72b489f913e121c560485f90be121c24189daa29f008c09a8c729ecb15441cc8f64a29b086c18b807d0491452619081c5048545162e080e106560d2c15e86bea25b08d430d492b92562554285895686b30d644554815831a093c3234545813215123ffc7ff102a207a860c5d305ad42ee2b68eb89f4705840ad8fa2a17312f42b8853ea1070f541d5507f8432349283dc57109f5373600c8dcc871f34f41c7881720f6206c22f85130fc541ee1c788171a7a206c288881ca0af025c6dd48a58fe212243d6438fa0fe12d485c90570f8243041c788a4a0af415c25a9083103a41fc83d87caa17312d4841881d20fe415c3e590b905d61f0483dc39320f542e685c82faa0af12d483f90571ece39cc1c984431c96137285cc3932181420e22f907f9a7a206c3f884b50fc6404428b881d1b8e15c424481950f590e5e2eb8466871f0e5c1c78286a02307247e3c55109b5371e3008dc680cb081c104806505f53eae2e7857109f93bc62f2815491cb23946dd4eb99f8e05b432f4e43891e3bb26bdc0a31af5159e1b383e70ace0e1a70dc5590a5134be0248d2f01ba04d41854d9f897a42ea5d5ce1b1b3e2eaa700c2db1c0138a62b58e0c9c3705045d54e0384b607926dec5a920211c7e274825b0e3d30d629c821e97d3023402e4be785c207b410342bd8d621bcc15e85a308b52ed67628ea8975b2eb409f813917692eb65d6814118692f865f08b8c97bf2f7c09d8be697c32fa409d8be097572ecc09c8baa9b3f04fc6194d6d803a03726b0c0a701cd2ea6053812291cf0c4c1ad48e59b7a09aa46fc25b0db90f361e68dfc91bb009c02d48c5802e231246bc04d00460e442e248cb80da01ac5d448c5803e0e6a45ec6cd0c7d219645187b102f22192435c8750a2622c2430c15d02a520ee078801700cd1c5e1ba83b2801b386c1d2800d00261c5a3eac4910f731ee40bc81750f551ee63ea817310b91d5e3ab89ed0fbe05cc43547578eae22ac0b8881e8eaf05e40ba87b48d130fdc23e8cff09b915be2a4912c895b014402982be88a7153c34442e58caa185421d90be85bf02ac07841a985ca23940d488e30a22142c46e88df096a0b7c26e81ad09590b7e17288e50352238c288886111b906a617288e511ae16ec16f88bd0352233c28a850f11ba237c2a684b5215a06b46cf88c521e643d20d4c8db0352118422984ad05ca239446b87b91196342439986c30e62188c1da857d02f235541a882510ade114405d8103005609b604b826d00b915be21f856e895b0b9447288d705be22f42dd8f970176114421f84ac8adf11fc46c44538352114c46e854d1dc6393c2d685af0b4e0c4c19a907e88a709dc17288e508c21ee428388df08a6231417081ed0ba63d9c1068207007e410c265c333059d114e17288e50a0e0b7c45e8453036606bc26588d701c20b7c45e827d05ca23942dd87590eae342474c87290d4a0afc12d86470cfa0bcc21d843d0c25114e16f88bd05ca359447241a985ca23940d488df0a0e0e4c46e41a985ca239416f88bd1ada23140d485cf11ce356c39587290d46342c6b088cb0c16114c41d831f0957179c2a3819488a7353c05f84610f7106a625681a90b5e0e341ca88db090e0f3c41d8f8f09f6008c2b5908c835335b446283950352114c46c41a985be22f417288e511ae10e42b788e71ab6125417987290c4e12ac6a3855509f60e740d4456f91ae10e417288e505be22f42b784ab05e535b61c683950ba607b48218d6d11b238a446b82e511ca158c3948d089adb0e341ca90430ba6114e21f84530b65354e0d68d649153101c21344ad895a23622e2c04d03ad0b9646b88db08be22a42e288df05ca0ba446242e588c61ee445482df117a09f42e380e105ee232c6b688e71aa60c9c32f857105ca121c41d4d5384fa354c6aa4d6d865644822e2c4630f7222a42ee88cf05be22f42e2850d0a120e8447188dd05d20bdc2a688c5119609f407081791ada136c71284ab0a9a41ac801826106a21af435f87250de610e422e88d9091638e26b6c1ff20d522a616f88bd1a72239c45485df0b9a172c46288df11ae09f422f8463119e1ee446d850d0a12038447188dd224215341958ef1119522a669c88e70bc2181c30488e311b6232c22f88cf0a26143446e88df1d62235c47188cf0a26237428688df096a136c0d682df117a124453288c5072243d216fc2df11ca211446e8d6d0c0e238c28988a89adb0b7c472884511ba0bc42ef85cb11be1424454c45f119d211617881cd108a0aa42f285e31c06136a422c5ab0b5e177c2f084da85bf211416f88c51152237428888e30942232c6b68e299a7a239a6b6c4a311b526561958d0c89430c6c25082eb132934ae1428d2a8adf15bc2d984fd03d634126b0c5cf11ae239c81c88da9153073425a84dd215a238c430c5170726233a16fc8a911ca0b7c2e685df0bc638046b0804910c2238c1418e2911ba144c28288cf11be3d9c0f68f711aea0b4a454c8a9108b211446f48a985b60a0c2e981ed05a6229446e8515119e3d9c0cf81cb1ee20c546ba48a5839a12d415485e509b5218616f8d5c908b141c287850b11ba233c47181cd09a715341c984e0895b11fc46d4453897a12fc2d683f702ce420a1fbc5ad1d7211f21acc8611ada) (q (ReplayFast.packedGroup 6 0x3cd43898b830afa340c687843509c62e341da84150c2d0cc634e862d00ba09ae1da842e81cf2394073809b012e079e5be86d71621039e6c88b8703fa07d45888b7f009e345c209863117261a7c0738b8904a23a345c781e716f205745be83491e6a36b46be8b8304422e540d08c3483cf2e1c0fe80e7171209445888d170c621a7c2098b930c5a013c0f381f516fe364433086510afe0cc45ca8b7d02b6124c73e826b1e22088c5c68d0f1705039e6c8865103ce05a40b28d9716f239f45c6857f01ce2e547ee8e7e892705740ad815f0e462de45bd8e7d17120ca4073806b024a124c3224d9782d205940b68b791cfa3c445c94d918c52345c37d4d7d84a63db268bc8e5012e38440308b8b078238645c641e79e3a079a397c05900be02641e383c117222e2c68b8b8c83cf2dfc0f388e48e4705740ad8b791bce2dea0f3c1e7162200ac159809700b218a432886d3170e0b1c5bc872f0662456c5bd46d382be05a40b28b7d0e462de235cc3c901321ade2058dc8882705ac0b6816116f20cc45be425d882609722b4ce190a373c041d5425d8a362e0412e84e71afa2de407c8b7d02b605840af8b7b1cfa2e4c5c4806b0bd60adc0f286d30d021a1404c8d230d722e446e58569171a15f435b4d7d84ba05745be80950c9235f228dc04f00ae15fc28d8d9116f22e240b1815d16f62df403580950dba2e1c34c91368827105c2068413171a2e445c783d11bc919261da83c1078e2e346fe8b8a8aff19240af8b7d0afe03e437dc1e7162119260f38b110c9201ac5bd815b16fa03e4198464996222e2412f8d9701f22e1c5be81f903ea05845c28b7f1726025c2c0802b083217ac3248dc90df60f041e383c90ad22e345c58b9109c6345a6cbcb111712097c1988b7d02b605845bd8b930832365c0158b7f03e636e404b8b849b2f05845c9841904be01446b7809711cb45945c2457f83ce05b45c9841902ca2dec0358b11012a146c2bf4331a2ca0cc2391c72316f50cc66dd8b95162202545c48b8511ca0acc1988d9691cb2c445c4834904a2025478e8b7f005623941108223170606846878d03043e2e3427185391c2a2e3a6ddcb11012a2e248b28b850b021c4c34e8f1d0c5a36ec5bf516583f22e1a89bc1f9170a0d247b6c58104dd36e60358f6d1b7136460af816902ca05b45be8b7916f62e4c04a80f900d615fe6c891371719146e588808504b2097c1298b8317122e140d0815f02d205940b68b7d16f22dec73e8b9301f207cc5bf802b00b21cbc31486310566194437c81f11e2207e42718b8d023a13cc70c8b8b09ba387c1e387e50a360f442bf8b90a26f01ac6dc802d1c322e2a7eed13709ee3f7289bc02107663f767ee8b8c9edb00ac8b243e7880e0d9c1f34ecd83f60d5a36bc1e303cf07f45c341e383c6079c5c641e383c605745bc46d58b0a22a20f1cb8109d2347c5c583b906ca05845c98415074a1b5c6bc86d51a46078c15b815f1711078e0f1800f1b9539de1b3913683cf0f5473b801b0755002e02882b7001619146c98d99001e079a005c00900163b322c1c5831ed909560c782550c8d3a161268e849b8b102c6e25165970e07d45bf4e7986e239e27eec16d1fb9458e04c805ca2c308145c3515f89d2191a709c5390af6384c1f68603004240fc10f515d8c0640fa8adc15b16f9456607782d09deb046c5c346ff84461bfa6bec4e71afa3bd28a4c203170d35f6000800b1af9450618c81589e3b07d45c34f098a9e09cc8a44bdd80fe05425d5cbab17b930be78e820e982b341c4d34b9f862e30ba5cdcb9b044e088c5cf4b9b9736089460a4eef9dde2d52780c37708a139c61b28e7091530fd44544ef584ba1902702cd231b1219cc0738e05024503ae07580b89b5736ac2134db3a1b6406a659c5cb188315ac8a0401180220e8a617cd2502ca0c22464c901119206c44cd4b51885e064a5a1c17104fd064e2a381930c0e2cae59585e6966328c42428a0e96572cac5018489063221c2595c487090a0c64436484f8fc212143f1421792de12244274193842e064c020846300cd064e2a386070b2615ac1d88193042e058485d8b2b07820ef459d81671666118c227849f1cae2c8c23480f5027236cc1d083190f612cae0b586070a8e164c2b583b103260f041de8b2a8ccf029c6da8634842f181c2a385930ad60ec40c98ef50c0e151c2cd85930ad60ec40c9820507720ef466741938a8e181c2cd819308c6019c102804119960f0c66a4193a176085c5b783c316ce127c2a386070b36058459c846903262d240f98b43089e2c840b58167006a2ca459880a701ea04e478481228327151c303859302c22ce40b38521166230bc29c8b510326113c590816d014a04e43338b5e985f112423e42178a8e181c2c98161079231a478090bb0a42113c224849f180a05ac0b6816701f600a46178ce508fa31040518539027232cc06082170c95455e5bb83c119f145560f6820c9ba306b47794bb5976a3d0262ac2730b292fa60138dd117d113ee2d585af09f52fde013851f17d21c243194be198aa03e460f4baf81ee2fda5b9c3c11e012d062748b72962f046c0334b15975e2f82589cb1516822c4c1118b16968308941138b40a2a7117c2174cc1889216ca649cc9309d2330279ec5ab1e79387e5bf84cd17152d3e18e8e1e967f0c4c1864b15962a) (ReplayFast.packedGroup 6 0x10d48378a928caf0c8c71846499e761a22320c32502560c3c11c81508c771cac35181951e7606b40e68fbf127d10d618c84348c2f152410e8eab1be9184604d8d708aff038474b44f99ab60cac3998d0d0d8615547e1834a89df389c10d855506120c9c686449b8436367a1f9c5d30b6a169c2d4849b13360fcc1c9845109ba02ec06c81ad1f2e240224dc5d3131616a4264851512e2342439586a309de13e424d851987ae114227cc5d30a22267c277898b1a121ca4685854f1a22162c19285d3131603142d58e2709f21b9a277c0c50ba6262c684872b0d4614444cf897d0b5613bc13985970aaa15ac31384f9891612547a8898e89df132427744f3863e182c25544ef8902263c868849b8176036448088c905390fce4b8902f0a2e267a062c5cf07e6254c19180c50b5642621f9c0c507e6124e2a4855103290fce2e785d3134609f42da80c50bb21cac3518dd1052d03162e78adf0b9e2aa4684872b0e02173c2d485ab0ba6268c1f9849312a60c8c06c82af035a11441c0851115e23fbc7058aed1b3e151c714819b2186071467e80c489273f3c47c8325086b436c71543f38b9e40621f2c54b0436150a1e9c0db1fde077a1d6c1d101b60aba1d3c5af0b4e0b3a1aec55103923bca073c09b01cd0b6615b8dd90cae380a137c31f06b9097601e8dfe800f102c04983f908de048c3358d890cfe18ec1f2800700e909162c6827883cf0c6c16c41e5946638d451a8a4883c7115460441df850a3bfa0dbc18f1d0904f601683c522c5046e0da86790c61039e129864481cb12dc26f408b87ae10ba030c2b703bd004e27984f90b65003627890e280171b8c7908310800717dc2d3853c8003002c5888001076a000c5c683ab170e006c58b400b8c9200060068b91002600042058b9300160794588400b801a2e440008407171e000c5c6800987aa3792000c00116223bd40008b1100062e341ea83ab0036019a000c08b16fa00345c8801301ce2e04005806b000200245bd816302ca2de45c480f91e720392005c08b16fa00345c880130016039c5c081e50c822e4c12d8b8902d205941f98b7916f639f4030862f027a3812045c00d1722004c00580e71702078c0ad815f16222dec5c4806b04b61902009c099013a079a005c4e300062e340058b1107aa000c1d88b8c8017138c0018b8d0116004c1d68e5906da2e3c5c5806f0015022e0738b8104b607745c483f3086a1b4a009c4e300062e341e78b8b005a37240378717171d002e0168dc88007039c5c0800316f205a45c4825b001a2e440ae8b7d013a002c58883bf081218442778b95001a2e440018b7902ba2df404e840902c62dec03580e71702014c0b48b8904b605ac5c984a500162c441df8dc50afa022c36484e30af217a424d846908de2e3c6e48d19005a2e2a005c0e71702014c0068b9100062de40ae8b7d013a10240b18b7b00d605a45c4825b0c8a3664009810900160acc41d4087876e37c2009c00d172210240018b7902c62dec03580e71702014c0ae8b7d013a05a45c4825b0c8a36740094003801a2e4420480e71702014c0438b7d013a000c22a8b9302da059c5c48b7b1cfa096c15b806b0c8a36346ce8d9901e603e4588800b00270ed41ed82451715002e0738b811d0e004a001c00d1722021c5be809d0812039c5c0805300162e240b28b7b00d606dc00186451b3a0ef41d3400381ce2e041278b85001a2e440438b7d08120274001811a836f039c2748b80801700345c8808716fa102404e80e71702096c274800a810f00345c8840901ce2e040f1815b02c2057c5888b7b17262e2404c84550e2100360438b85001a046e8b08b10810f003458883dd010d022615b8f2a810f10c40068b110dae2df404d80e71702093c029857d22922dfc043818d02360f640338e1f2156006c3bc87e5036e1a7434c8d990dba191c04484e307a62e320dbcb7d0136039c5c0824f0e2609bc5c4817102ca0544439411b81ce0034588914904c2046c10340878afa09840068b1101ce081c0db8e1f010d06de08d83d8810f039c5c08b7f031a0984103800d16221b5c5be809b049e2e2c01c83b9171a046c033801b07a6138c323867d0d0a366430e87090d3a06dc28c871304de0a542eb8b89068e0cfc17d40139e562dfa006c0e71702003404a8b7d02ba056c0af8b7916f62e2415b80130e46369c32c8d23000a35e4317872f09c6380a009c0e71702021c006809516fa05745bc81611726057c5c48013171a025c5c2825d19ee2e52009c2b709d20f0422a871f0026366a006c08701ce2e041638b8d09d20f04006825b17120fcc6cb84359afe01821f9c15f02d22df407c8b78810f021c0f28b93082a2e34163c3d1085d07960738b8102d605b40b08b79058e2e22044c08901ce2e04274841503ca2e4c0b5816d16f20adc5c443319be60fca163cd8116f9039e07382c716fa1b5c0ad816102be2c445bd8b93171209740358b95170e07e40fa8b8516fe025c128802b086a0f2435b42c78df6039c07c825d012a2de45ca8b8702d2058c0b581f503f22e245bd8b9316fe2e14128806b00560b1c1988435972210d45c683c1082a372221ac4f708270f441d84331809e0f24205842a858f039c07c8b79170e0b1c0fa8b7f0056058c5bd806b03f22e140b48b8904a205ac5c9825d172a02542528b910662))) (q (q (ReplayFast.packedGroup 6 0x1b52701c06b0db935be0c6915e882f025c0278253082e35ba6ffc953092a24d26fad00b15bd37ce247848d1435379e18983088b07406c71c440d881a160a6edcb09161e14145804b0d82c217ea02cc029012a03ec02c4557961a155a137c605066e09ba6ecc603225536b62a88dad1d9e3aaa6e8c5b10882110c7b886568e6b1cd47b14dcb8b5616bc27e46ad8d5a0d325c2c273064a17940e48b849b8b121c6e24dc98ae238326e2c47f090a21f2488c48511051f764338911017e1f726ddcd190a7936e60e48273170b42ac70b8b849b5b136471e81d309c136a60dc81c70045369e1da805c9b370d3435e86bf0d461cb471d48bba00e22ea610c4850912229a60bcc17099a308212bc25b04ae323a6cbc1c91e75365640d87dd02ea1eca56ac85902f221c222bc439092a115a4c6c5bd0b6e263233fca9d15a90e0e211867e81a32adc1c18a5e8187030c068802280c3096c0304d918b823f6a6c4c40f1dcd0f9e1fa83e6810f102404346f78c061bda6c0c4f70ae90976088825c875b0c841d648dd897a3eaa229c08d11b909d613a84529aff04e489a42e38a8e44a20c2c2e303092cd62eb8b349afb0f743894d798a9237d26bac5471c51232e03488ca9ab30c8c8224d45863236a268bc28f20b91c8620687209a1f024473742698b8209a267bc0971c2932be00b8d74966b16dc59a4cab8626351263fc49d1fb131ee2a88fac98f30a348184a2586da3c02508ca11144a124450e4c2f985e083263ac0491ab131be127915e98db011c1b7839a988714e46994c35812236540394c2b877239c260dcee519a9304e2d385af0e452f8606b80c71e492e762a78d10973717247594b958b963bcc0fa8ebe972710fc0c84b91864a45424a6d091129917c676285f0971f07b47c64b8d837a1c0218ec551063a09c47cd419383264402586cb0d160a15845854b0d8ab21574581455796122c3c2ab8b0c97172f845a94b898ba20d141674b87863204bc8534b85862e092a5c1c31d08d52e062bc853c92d325a45cd8b9c96ff0764130820696fb03843974b7b843a06aa5bcc8d1090a233a58bc319025e4082519cc49183203e45a34839a06e20e208ecdd302391ab635682ba917b28cc83940e58a9203921c2c033070a22f403a4b1180a2013c0804a7187c238e2536c3a709f90fce1e183f294d3144c2888a4c94cf03ec8724a358b5e0a3c1468eab1dc528ce302816106b528165b583f916d1272e5d18c2a92d301c45cd8c130452306a47cce0707550fce20184cd14090d261f98229044a310c637834912d123962ac89ca9193173c2fd405f899a017c76f8388903b1044740481382aa010c0a9480f809201140ab477998da0ff45dc472f817e1aa607e86a91a9d1c8e70383ae8e3f0bac75e47199c4229a453345439a32150a2f9ca9d15e507960f28f310be614542878af48be73cc457e84c91e6217ca389c111221d1c46886849e8e0338f426e42498a96086c18b82488cd7035433546fb8a9e071c7c246f78ada17e2373c44121e914ee2a38e291b3e34b429d46d7a216400471e8eab214903be077828b1eed1b4e305854f04ea166a364c4dd09c216bc2f282ae85bb12d438c40cf85060b7406782ac8d6f0c940a9469f83da13fa34cc321038a380233fc41f14bd19e644a848914bd19ae0e881de8cb3007c00d80dc87e70fcc112822718f6100c63f43f387e608a46558403195d0fce63a840318f10dae1b583f28c9730945fe80f716b118ee2478aa488b31234559436b86d6052422c831f06b60b343058edb08ce113c0f687170a4710cc1ef44ef952e124455c436b88b20dac76d834702ce056c74e828b06260d5c65482d106b6174c2f0860b21d613bc1ac847f1136225c282889889df120c238889f153a121c7334471957a3774569436b868e0dac0b3815b1d3a0a2c189835706b60b442f0860b0ba643ac238847f09060d621b5c31f06d605241ad860b0bc20b341ab8edb03da43ac238847f103a206c285881888b30b340ad8ecc86d70dac22c44df903a12143fd4471901e204c282881088b33b6c166832f1cd206842338451072a430a1f9c32f1a3211421b5c01f07d50cbe2d485b105a10ad66ed829683230a2c21a40e38aa2137a062c0c51ab6138c2d485ab0b6a0fcc32c80e30322088421a82b50c762ada15ac221063216ac2d48fcf2052036432b8451009a14548538a1d0256084e1c68f70832308840ca8521063210e424a8d5b0b3a189c3958729064e0cbc2aa86f71a8e12041858457023e11c41f083690426391c2888a6c81c716a42d58435056a41941f9827d0cb216ac18c80c5026e16d46ad872b0e521a8c37b86a51a8e12b42778439092a09a417984590b3a115c071832706d60a5c14c830b032200d4060811f0c9611c4037860e89df03142d485ab086a356c39986c30e521a94685872b0e1e1a8c18c84ef07e609f427187931576148c55e913b13b63e0c7df8d371f123fd41f845238b5216ac21a83190b6a169c72e8559064e0c24108821913962adc2a88f6521e636a215ac2b50b5216ac21a9028856b19642d485ab086a0fcc0628657056a071447642b58b5203646ad87291a8e342c39586f708a216ac32b83190b6a169c21c84951aae189c22c8327056a120479b83090e4a047c095819b08e244f429188db07ca29c232cc5a90b56) (ReplayFast.packedGroup 6 0xd3c288846103da174c68988a711221ecc43384911a1216745368729064e11fc16d8d4705ae10dc69d8fb31135344e0f685d31eda15546894f6d83da174c34f84fd0b5a2f841e784509a273db4686483388c20d3c5058caf069e14440f685d3201620ca569cd13129d27f62428a5890673d9c2e98af1156620cc4fe8d090e661b0c23f8d5515a60c9c21f8c791a76031c63a4457892a16ec6858d471dda139422b50218192008a473c33311cd0b5e14582d702c61b8a21bc5d3086e16b42d8906d05ae0e7406f845a851f0a3c87d4f6d864e3812540c481150138161458f6d223d0d3e1a78adb0a162b5c7028caf13c938161a78aa111022b6c2858ad70ba607b47028adf20170a2c18c905306823db60b182d69c0b142c56b8d090e52174c0f68f6d064e0a2c7738563156d04b60968e04a013174c14182db03da42c263cc43f18f211441ca838d004641a425e908c869f0d3c7f7c48514f93f6e1938ee69f9b3c040ca4a6d8ba61244313859d0aaa0c9c5364fb39fde06727d7c5d71cd712146944d3b9a121cc431185bb1ece07b40bc8db104c2082402b80630202410c4f7c0df2181271e24287f291c312144e342cf83da174c1678fcd1ece410c0319155041636a413c434f91020d3c1998ee70a1632bc7d7434f9102142c4f78881051608b44408e6b05ce2384440834f104e3cc41938ee71a753cc60bc834d0d7e1cb46848aac869f07b4440828b069e0c9c88f816321810d3e1a781791e612386145822d1c0e0c9c77388e09cd722042858e6b13df27bc7d9832706823db457c4fb39dce3ebe23f8ac29edb356c39986c31a1a3d962c0834a9e6b015c080434f9a1a356c2c0834e9e63209c34d88029cd70cfc7d94e0793e61a6c4eb4caf86660b847d946999ab627ca169c19f03961a6418a828b0ba607b41698caf092e3c94703906c83cf0a0c0f38e6b01560b4a77cd06d1c0e43d2067c1cb019d289e5138ecd8a2e2b6a756c4910c4d39ae7b88fae9cc73f6c2d04a2ba07a28aa727c28505d6398238fc0d90e3d35ee07a8d7a8cd70c64731816d0cd533362b58e4e979728442478495142529a607091209473038424a8e9a8e5f05dc51c8a6914951bde0b8872e89571bdc34685ab20f905de0bb860322ba12ac0e8486d9e6a21b25e4c56d0b252df63018b1d973a12ae18c84aa82ef05dc0e84b1b82e62df2502ca0510ed21be2ba85f890db21bc240886c83a3074424484871405282e288888483a321c4242886c837f0c842288ecd088611040e881bf004528162448a0a8fef231473c4777941a1aa624488788bff12244d9455b8bc617e2137c5cf0ae217fa0bbc177173605dc137831f0c0a179c2ad81291bf509be0bb86a904e209ba354c1770ab7061c233425984b2156c1fc83f51791156e6668403179514b65028b1d07ea100c58d4259979a336c1fe8cce849b093464741779fba3f6480486011c660c640bb85531eca168412c84631f5a14b424287e1119e25bc0bc8fc11cd63c3a296cf31064e141432f8571145109663fb900882ef40242e48f6d0b420c642318fad02ee280c3f089ff02f211fc500812f1eaa414c05d896f01c21aa20bbc6011c66152c2e4831909022874097843f21aa3d5482983f707c202ec2d9848504f61ddc3f18a13145625c414c80e10b8e1a9c35086a30e1a1a9435e852d1d5a1cec15f817704b2156c77c4f6d850a03647b681dea0133f647e185110b413d560978e2d21aa399c7aa5007941a12045114ffb850a3a127fac971090a25ba7eec9b3090a26e27edc5111fb3282c2428a2c9dff3bfc5144fc3941a12145174fad922e12144894fab945211fc50f45a18b42289a7cdc06704153e361058f858082019a430c16310c11b9e2d686e69eef05948444f6d81b207440df90cf175d0cde19b8f3705d6056c83c4541843615027b2c34120a214c432f42d182c60b4277bc6031cb517de2b686030d1a17dc2d485a708f20c1417145418a823bdc17140038a8e15b430180030a7a05b42d386f69ea309cc6ec4f3982da17da50ec48514393cd624484831401399e18b8e669e57086c80483e49cfb0c6409790d507d231ca475c5b111d5035618a812f1e5638ac06a8e7c9e63289c4b8904b11a13cae0ef8285062a04bc4078e49214d3c761a08ffa9e0313142d94eff890a281a713c5711c4d19ae3358b189def130c1f54dd98a8e376277ac54b0bcd2c667a68e2b04322e8a502ca0516310aa6304831b055216ac2ef470b850a1c2a069c0d308cd3b3676682ae9dbf036476f4ee786323bda772c40907453b7e32b8ecd8b621142746c5511a213a160e28656895305e42544e8181b23af2731c2851cc539fe1c98d789cfb16c45d18e71843a0c3a737c04b2169399e10d8d829cb3221428888809c770bd46a6411d82c6047271ac5711b8d38c60b581691ead38a66f28e469c4303843934e1f815e113463a41998976066426d4dff912a223424a88aa978b1adc6e94933926637fc49f409181222f3404f8bc4812302440498cb69c2b042441d4bb1813e3852239c06900de2ec21bdc47306f5385604e8c50931b16ec4c64baf9a0a11425d2c5b31747111c222802293972e8c4e58ba5080630c21acc48509120d625a9cbaf16a51cde18b821b0e6d30862678ae8910b3084442848714e5383609a8e05888e02e236ac09f0786)) (q (ReplayFast.packedGroup 6 0x2ba2398c72b0d46357c3948d0b0e1e12c4392827b0e6120fe15687970a1e290c50c8a4b0ac2356c313872b091612543878a211c720f847dc4797855a1e5c39747fd890a2b8a3d5c4dd0b5a12e425d80c308a11e5e15680bf0e5b07b43964751974611da398c31920810a0e14185e51c011cbe571848515051cb625a91468d33137436484b9097606120f7c4b50ba642bc1cc839103dd11760e8851711090d3e25a8399069d0b6e4898489107d0ab605f854d08ba400436b80170726341484d845d017e15341c98d1b0dae005c8008d05055a03b434c8450855b117405f8a35072644442d390ab067e43f2141d00105b60a0c0e684db055a12e40c246fd90ca05c40ba881888bb02fc81781d108ba02fc81786f18a1e1ad639787b28d3302ac06e80490c45091e7d882468c47138426d83991c7916e671e8e791dc515967cb893289531234573445d817e15347ff90ad009a12d42e990f303df41dc0f7834e88af21242448928881b12244e4432d915a122453c417b90ea122450341038a2a3d8205fc0bf02062df40bd42d3890a29e205fc8810a0e02fc3d587b282f71cb43fe817b15be15945508d090e52115c5c98ab682f71cb47f987fd0e5a117416985650b72143c2ec87310e66188c37e86c302f605e46aa8db1162211fc193832d1dce3e4c3cb84a9081a189a0bdc17b10051596396888085a71ff439686b505a61ad44eb8e070d320c9c3948ee708ae2772206c485081911763a8884301e61ff4287872d109a05ee24885b90566342434d8ead0e5205ec193832d0aca13946a384571dce1bc422e8797087a3632426c46114291d4642187fd0e5a0acc079884d092216e4684869b1d5a1ca40bd832d0aca13946a386f108ba121c21e87511b192136243888e90871cb435a88e09067121c42347fd8e5a02fc57c8ad715561a6c23f832715863b9c24388ac8e5b02fc283872d15ce121c45a847f17262b32396c507017e1cb43fe47b38f66228a3fec7b3114629bc2408b9315711cb63968507017e1ff424388331ab611fc39986c31aaa0c9c24288831dce298a419c4850fe91ff635a80bf0a0e12144e447b5890a2a1a3d9c48914dd1eae05f87618a0e1cbe24389108e5b118405f85070a2a290405f85070a2a28a450b869b090e0c9c43a8ee71f551ad60818313066635a234fcdf5156d158e0238158899710fc2d944378bca43fa1d3c931090a254a1a8c5ad17c214621a7cd0520d10b5e2f290d8851f279472189dc83cf058c79b418581b64082077c16708f9033e61280f916b1002e145876105a2002a05fc103019e02fc170827717062f9c8aa80ef1d0e09dc0c240ef807e0b840f685d31ece079c14781d6819f0d1435a40bf8bae03bc23380ef017e07b417380cf01fa0404536826d922e14544a44101922a145449b40fd924214544ad40ef817e03f4077826d126903be05f80ef01fa0404136884082033d9c2e981ed2012356c7b6889b0e5215542b18d0d1fb624fa07ec0bf01de03f4689826d090e210a07ec10101df02fc077826d12a503be05f80ef04da2132077cf670ba6402444d847f128e10fc63c8be10b6502fe0f680bf01de0d3c16b80fd13ae14544da42d793ca14544dc40ef817e040c2e981ed188203bc16b89d713aa27646ad84870e5621743878f6d0aaa189c39d848b14e2274a16bc0ef017e040c2e981ed188204044f289e71ab61cac394870f1fee3d9c0f685d31eda226c2aa85630c4e1cec4ed848b14e104060f680fc81df274405fc0ef0bae02fc23340fd9ab61ca46a38d0b0b6e1a6c6c88491064e0e9a05fc0ef020604046ad87330d8602fc1938d0d06961554130869f07a2165a05fcd5b0e62188c2db81ed0e5a10dc16b888d100202fc881817101fa09ec4f742d79ab61ccc36187310c460a542e981ed0f720d4423f82610996121c445828b05ae10fc8608fb301be3cd410444cb890e1eaa21bcd5b0e52351c2db81030ba607b462084370516132a396c1ed0ba638121d3c5550d3e372c1ce90c101be1172080c0ef02020c9c1d387571b360d3435f872d1a12202c05f8892874f0c9c08185d303da31041d3872f15522bb46848f6d0e561554387873b02da0f8471c90188e5f1cbc40581791b3602ec23f8c79153d1cbe68487330d86355424287fc874f2b7c798882682033d9c07781ed0e5e015c03190432182037c1d387570f66342439886230202207c24387b48e5f03bc08185d303da31041d387570e5e1ece554848711251cbe0f685d30b7634246d8872b0e5209843518d47041210dc0d6829704f6132e86085b302c63cfa1d3cf6703da226c1d38aa9090a29721d3c5d30b7634243948d47086e16cc5f08c7920310d3e4df851513e503be17380ee85a7121c431428f851a132a067c2e703da174c14780ce81df174c07742cf84ca2522136c2db05a5033e14180cf1e4a3be2081c34f0a0e14440818faf15c5040e2eb810308ce0d3c2888515020628b42eb81ed14321cbc1738a6c82070d3c2888461074e1ecc5528caf0b76144440d851513d234240b887310e6636c431186c3069a0c9c12882cf05b6253c05f8f97020606cc0d8826c8f67121c1d3c34f0a2207b441987b305c20e9c4538a6d1121226e2d89043072a38fa1d3c31f05c207b47b38f6d0aaa34341938b8f1b7a0e9c0b190690306204a3d9c8330b6e) (ReplayFast.packedGroup 6 0x13ec6d94181817e034c075854f04e60c5c34c885d038e060443b816d060a3ca41938d051a7a159405d85188acb06b4444898d0aca167243bc1c71a0a0c5c3448da91e4a0ea41c6837f07de11846978e5090bb09cc2a780bf0bae214e7d4846105f521467c9869e8f570c94344812b052634940af87aa90932434283890e8f67019468182428f5708e40aa46fb864a01e437d47619f4644fa378c2730a9e0c847848d03038a217236bc13308f91a6600c81b922251a2618b801f002e04c463944f98af64452075c19509f2034c075854d07261b5c7b5861081d703ac344876111011a2644085070f65190628388028c230a4c1a18131062113be277848f1edd13e60ca888901a602fc27c8393069e42ac287c1ad0a07212408144f981d613e405f888110b6040c28384a30f6513e6075834711020d6428381ee89430a4c706445d84ee30ba0acc395071a0a1a075c1951a7a22240ac80d310b602fc0818461094611743d6832b0b6e176427c8995111a1ca41e8855501c21a9407584fe88bb128c2448f910fe1040e3d5810286ab0a1418a819f06aa059469a4355850a0c540cf8d33061105662508158851f087c0f2c3351d69056606990df1082140c05f810311023f3c0d484851079040e428848510a5034e0698103051e175c0f28159022707340894159820605640698103051e175c0f281cd02261842081c10301a60a3c1aa81948207040c0e84457825e42721aac0bf0642153c78481c504e6340c1258209040e0bbc334428f81a60a3c22b8eff0a163f620acc0d302b22814244850b140d0a3e22b80d306aa246c28389190a1e0a3c123435588ae034c22e850f205e44ec1aa80bf12e6141c4ba450f832a11760e8845781a61454287845d0d322554817850f08ad117608186110a2e143c069851515ea2a0c05f89a90902359456581ad087e1172081c0d30c22143c28a902f02050b4e24084851571040e16981028c23034c378428f9236141c8178918848f153c6dc4181848e090a0acc8750a1621da069c15901a60a14742818081a7034c05f828f030205647d68ff506ab354c05f8ff50b7a175c1aa8e6304e6153c0bb83250486092c10c80791e963414819836f0bb2435439490172032342c1958bcb1aad0d562a88ecf21de43cc7a5428f83020564069913b1cc612d42a88ecf21de3f1c87984d91a8a008c6c78355089e1902136c391004503f617a80fc830f40bc0e8418181a607420acc0d3023b06540e840eb83b20ae2069c0eb06ba034a089d025069d034e0698517032a2212080c485130903f618f80cd030e056408e815281d7034c28b85151fde289a069c68906ba1a2407581c501d6175c06981de81d7223c28a86891a7a02fc4c685d90e561ca43518d0b01d606b407e889b0aaa044c77686110201044e7df89a682033434776828f0656238207ec0bf1206243407e826d20720402075c689017e223c18b82730a9e175c121824b04322244075801b030201f4094811291c33e4c4cd4181841e1b94066818102521ada075c3ab018623846828d8f01d6008a470c0470076228e2178b731e05226e139842f0b2d224e82c8b5907823352448c2fb0cd2083a447d13b0d11222e564848d15591a262eb84670d1215348798fff0732363c85690011c96030c68280eb826203aa3d5c4870f5521266b288408f5712244be4689832a145444046118916160a2dcc99b090a25fa268c855091225fa22ec12f0d110d161958a0882f7341c39986c3132a10647c4861107e103b67b881de817f02fc0bd85d101da0ab625b85491af243cc1cc90430b66400468240ed82f60d0405f817b01da0ab40de81cf1a0a0e4c2e883450b5e38f487e80ab08a10d1605f817b055a06f40e78d050ba20a2c2d942ad817e03b41c9817b068a0d0485782ac868b0e4c2e88603146a42ac1a290fd05cf05ac2fd40ed872e118405f817b0bae16e407681cf037a3414173839120661172173c1cf0ba2392c821888a81db05ec2e880bf0f560e641c8904301da13442d98d0503d20d046e740ed817e05ec17384db0c4603b41a090e88b7317442a690f1109243cc80090430b72222e076834121f921be26a8cc090bb3e9c104484d970a31ea424c2e70ba244142d7834522b120fe1f58dde8e5b011402481588dcf12d475f836d20ed0ab627085e10ba221ba141c48111d905ee05f82ad02f60a0c1c98d79069e1cb4373850b0f2f252c398c48512511b9e05f828307260d3c156817b15a50a0e0bd82ad017e0a0c34c86e71cea43da141c1cd05051a6634c850b210d1a6648e850f12b90d3e0e6869882f70ab405f834f0a1605ec1c98d791e8e1cb40ca86b48a4b29542428aa287ff121424488a283df220c2438a6e82f70d3c28b850b017e05ec1cc839121ee285c59a8a41140e356c3948d0b0e6207bc25b8f3b2022392c0638481170e287a0f7ca4114763cbc72e8525064e0ffa0bdc34f0a2e142c05f8d7902f607bc50b8a411e5e34343138327092a0ffe7738a1e83df02fc1a785170dce07bc7398451035a09ec05d83ff1f2e16ec50d417b817e0d3c28b850b055a05ec6bc872c8e63122443a434f855a02fc3988d7907260d3c397c50f1fb10d3e15680bf0e6235e42a490f320020d3c3974731855a20fc05f83930f2e22144c48731151e121457847318bb21cc4421ca89090a))))) (q (q (q (ReplayFast.packedGroup 6 0x13be2778acd091a2aba34fc67f0a0a1a7a33fc4ef15cd0de61d483791fa917ce54e85f30cfe123455a47e3891a2972154cb53183d001e0528006851f29245068421145d079617582a8834f0a3c0d381e48d93056c79b452f8fce1f8421087e289e31b2406d870088e313c429784fe855338ec18d82b1055211c2299cfb5066613060b182cc8553130418d86090552394c75188530bce072c0dd85a90b4e0a1c432853303c921961d8837e8ff31fe440d841f0fe1214e18d8e530b56113c155453f8a7e2d1a421c0f71845130671d846709823a8c43244c19c76130423344839086120a143c28710a51fe620e84230ff121de22c838308463542433c86709ce13a466c486799321394650486390c62d242728b4c8a7f32641df8c9c85db15e429f41e782d2079a154c2ed0551219676d845c90c7139c5a0485d9992309c15b8c9e846708cc6994855979628446f98a30804f00a4013800090873cbc421484583ea41da3cbc79707920f0c5aa42b19d0e019c06d82b083ab306c0ea8ded16b111c671d846688b3116423844c19c9e211418d85531cbd12fe2d784bf0982214e0c282aa904314344104843947a292a3e0c41d151911c65528af1092a11c222ccddd08b211c20eacedd076e2d520e1c39303aa42bc15381c28f6733642748ca08f2f2d641e38cce890728fc52342d385a6298c23f8a6e84871e5c12184870906297a3d7c43f18591eae0bb89208f5317443d441c383862eba3d4c6030bf51e6e7bb8d448f2f1224240848511291e060ca88408ec305cc466474582e2171a382d07520b51bc61288d728da715347ad8d588d9b058c16f815d17b91ad63e084850f7d1a666e88dbe8d0715440e480e31e0a412425c90708c4f180c5ce412781e202d40934613a1e60eba0a1c1431e1d090e121887c8b8f219c0bc88a6881b219437e840c89f313e47cc8f5913c9169618b8f2a88e7007c846434980d611ca172c327069102a605482e48b37014c341405f8056017a15ec5c7057907860c681e08b1716f488c45658a96453227cc8630f5e05e445044f582e23aa2278c37f0b521402125c669049513b60b88dfe8967227c23f84831155125e30690c688b70d0c86d88c888730bac18d85b10886110424b43518f52121c3e541bf839209c410740d3819a1ada032c1bf00ca142c05f80d301d72674242898081a70d4407580d286a301940df8511017e16e20dfc0d308c206fa16ed03b202506fe0df80650a1614441a882dd138e205a16ec5bd0bb21ca421c848514a629ec49387830f020b7221cc5bd0bb21ca44a4879b0f3a2b6455082dd84fa35940cb8035017a0b721d6ce6b15ad0d46069835101b237442288395071a0a1c742819486a3019428881bf11010cb62ac8d908503038414042dd8d4a03846a582bf031a096c323867d0c2612cc21d85a4837f034c0df80eba2460b740ca80ea837f034c032850b05ba0e4c1a8879680cb034c2308064818b2bfc2838b0680cb019405f8101018a01941d68ad3065a10e405f85bd075a175c17d8d65035a09f42ec87330d861ca4352806501c20afc0ec81bf090a273410381791f0d06fe0cb80bb037e01940ca8a7309023d5455e40c580ca0eb4569832d1086031421cc81b064312143fc40c58b7a176439486a504fa038415f81d91aca06b40cb80bb1a8e1cac351832100ca03146af845105e6116c2d485ad09da12bc1ce850115e90cb64fe8aa4818b09f42de832100ca034c07082bf03b203142428a7d1f9e06a41ed9126818b16f419081bf00ca034c56d832d1f9e031447b827104fa2ba42578381072a0e3438281ad079e0f6c7c782090046076484682bf157a1abc21c8724875b034c0df80d9064637442288395071a40541c4c1bb1e950c8603280bf06420406080899e864306fc0698393064201945698351832e359405d81ad08a216b426e432181b23b7c49e845085bb034c1c9834e85af05a40ae835a83ab075416e41c79a5212240e382d681d721040df850b01a60c84075432d95b6141c57143218d6a0e4c05f90af1aa6040a16bc8b10a0e22ba00ac0150d9a0e22121c47f10fd071e2858511065906fe03288848373121c42a418187263d1a075ce5900cb034c07581810642019406c81bf072a0e340e2901480cb02fc07580650de2060607580650a9e09cc0c0859b0b2e180c2bd418181d601940c084f9067a1d820c0c0eb04e601942a780d3017e175c0c083250f6606e423082fb07ba07c410641818302162c81f80ea830303ac0698065048e09cc2a780bf0bae165416b86030f661a640e38d0506a2146469f85d5015d0196075818101a60eb437d82431ff60192121c1b90f563d2c6828f2507520e341ef837f03ee0fbc79e843480cb02fc06980eb03021b4c1d68d3d131a1bec13985970aaa153c2eb8f9f0486019410c84f709e213d47a58d050b660e3413d84510e8a02ec80d848b0c4e359c1d343ad81a603ac0c08f9f04e6153c2b281c51e120a141d68eaf0496086401186e507520e341ef456581d609cc0c085970aaa153c0698f9f0da634f405f85d710a6071c0dc83510d120c9c686888886a3118406e8023071a2eba0c0c0eb227603ac18b82730a9e06040e28285075a092c742807c830303ac18b80d303021bec1a88b1d0b16159410c81b903d60a440d545659e9634141d4838d06fe) (q (ReplayFast.packedGroup 6 0x20fc1b78dde81b32eb45ef80008197070c06c81c301960c8c43081c7053e04b406d41c783860c8c157828901b70bbc17880db08cd07167618eca81970bc4065903483870bc40d3c0cb110d06161ca8e5082b31594021824882631fe429740cb81960734089cf3b00c903b6260830a819702fc06540d582f20352065c0650bae032a06dc69901b20c8c1c681591ee20aba065c315001a3bdc72c80db03be072c0dd828501961a647c08f4a81b7036472c40d582e220f2025c4851381004e6a189da801b00347fd80da801b0a1400980db001a0734369400d81b6065406d804b034e003418a828500260bc42a380d50cae036434c81bb03961e6c1b9837106de0e342da853d0aaa40d42ec87291a1603b42838515148226ec7c1897481db17643948d0b1fe6405c7c1901c81b7036c00682f1110d036e0d3804b20c617643948d0b01b6155442d88891f06040a06dc00d05e20ac42a9800d0026036c15381bb039607fc2cb8d050a31036e0ef804b001a0bc406d404b801a0bc4025806501da044c3359034822703b40258285201d03b600682f100960ac2041c21f0355012e009800d05e235d42b58553010603b4025888681db00340098d750ad6154c2918083850a0c540fa84ff07520fac86d8fa51ee1012e009800d034e35d46cf821d05de077c0c283e9111226342ec87330d86217c21c81030b3a0d3425184ed0ffd004e00980ed0261004e00981cd03be0a1418a800d05e2069c0258065010627ec58789af05de20c458585730aae2c147c184b10e7e1c3c08990b30541044e7c187470d861cfc387832b161623f4294827f04220d2c0b8830f0446089445c814d177d020e00981130106012c032800d05e222ea041c3150026073404183931d5e13c2076c01303860032041c083002607340ef8315034e012c032800d05de0bc40988557038a0e44757844d01da0f8c2da81c703ce0cac286897683cf17bc3a3850d0d86079a0e3c065050e3b140e341e78fd225dc27a8878838f20ac4d584f5116507161a780128263004c0e68285062a012c857835d02620e442bb90928107004c08981a7009600341788065139e1224434404b80260de40e681df062a0a140f3804b019209b2009c013034e071c032800d05e2155c17781eb054208440418b0b160a2bf44fd89af161e16fc1a24083801a0bc40098083034e003417882ef0026071c0f582a1042201942ab8213054a0c247fd81c50656215c24389a0838b16fc504859f038a1cd2184c9ab1606170c1a242a595f62bdc4d284b10e3635dc70d42a1850a2e7a109c06513ee14144f841eb80ca155c0f5883113f626bc587827f02f22bba0f5c1eb010601942ab8213032a141441589ab168622ca109c0650426065443442138912273a0e3c553050a071c34c8657071a0e541c440d5850a0c5486d80d4838f0034009855305e2084c0e3902c84270c5414283370542077c72884a104250a8621f83d3050a003417880c9098a3f520f3c21d0355071e00682f10026071a06dc285062a032406d84c5035608746828fd4838b05c445b401383ce07141428657001a0bc400982b083d7019418d869f15fa23ec4d28b0113e23b1c7c141e7834e004c18a800d05e2125a098cf210355004e2a98013034e00341788315050a077c0fa81e70c1a04c425f81aa826312f414281df0376072c68285b309fe0ea47b8813121f106ae1848165061d004e00682a505420a9c25e855305e2069c00981fd01920f6c12e860d09fe179c2388531035603b2009c00d05420a9c2a9801303d60e340c241eb897a07aa009c00d05420a9c2a98433097a0f7c1d4844b030a004c5bd469f93e226941958b0083d707ac5bd467f84362e7a18dc31b15f9167e417859f141220922cfc82f1062156441a458f808211422a9c00d05e20bbc23340ed830a03b2291c0d903bd10e642d8439111113be6ae85a908a1003618a8e810019130e097844507d211f225fc5310bcd12ce57284851509105e67483c116c90dfe27384e519450de60e680e486ab13bc33f42ab9db2455a006cd4d00190a3e0f8820a850f01942ab8b0913ee3e0c4d540c59a020a3a041c0c51bb5003614382ab033e072c0e281bb08be0a1475e8d05019200341ee82010b2e0d54262856b1fa9003675e844f033e072c0dd8d05030a0a1419b81a7050e117c15581c501060de41ef858f041a07c425f800d06fe0d541f490db082e0c9c25987ff110e16743ef87570b3e1f42259c189195217cc42f84b30206128c276859e88d721445408ac8882f06242358b8b0ffe338c5b18bd11976339c676802d00d2105a235c85f096610e619581028557067c0e581cd038a06ec14381a708be183414282ab0192112c227843907aa07dc2f381850aa613142d984710ba910e614282ab089e112c143845f033e06ec0c283790a450a1e884828706a90ac60328886850f442414385471cae119a143c19f0376072c14384c31a0a069c14285b3056209e423385cb185d0cde0b181690615069e19b81a686372c042ac8afa85d7155c67040c5818a142c2888af885471a7c22c41a785d61c2c0d383331a560bac29981f30d91069e18d82eb08d61c7c3f381e508be17540648d2b08720a8c0e281cb1e02069a3f3c2eb1d46221c69581cd1cb11b263648356858312f4160469f8d3e13bc2828f931115) (ReplayFast.packedGroup 6 0x59c2a68f7f1f4a392a21cc3e5220a044c75d8fbd205e221a1c4c54d0712136c2a68f7f089a178c21c8446871315347bf8388889b15347bf844c888f11e42238e4a889b0fb46bc804d18e510e623a837b0c9215341f28da30b263aec11e8c431dc60dbc0268d8f06210f962a683e51f890fce25b911087cb022c6bc43afa0061a346bc849d1a310e5677184b9071312dc1f641938a9a181c0c9437181f215121a7c05500de103c32241738b8e05cc3a289e88677019425e8d9f067614ec265831906020d3a19dc06506e2035c2d5849b063204a403f833b223d0dc603285a91aea114468c85a90b5610d21b5cbe108a10cee0af81548673153419c432f90aa0cba199d02f03360c64396815b101d0cbe42e870486131534719420f841e0ee41e38b3883af181c58e419b833600340eb42ed85da12742fb42ed800600341f5802100363fa40eb834302060c6425542eb9c9216bc1f24045808a3a4473d8f1508650b2e1e0851c8593101c1fa8714813f027c6ea8d70802319443678455082a004478842a382be05847ab4287903e1f2c19587d684971ee4400420f98c60f0459b41e987920ef45af41cd8b1a3ae20dfc15f0dc5069e5f58b3b01ee30420b8cad502e605c44dc40ed897e0eba039c7eb105a0e84405405d8c021c72005c00b08ce173421c400b80163f2c233400b834e002c23385cd0bbe17842f181bf03da119c2e6842d044207a409b81cd089e112c06b80c70f2e0644216849f01da13d442a8f0116b6334466e82c9005a026402e8ca90c560b5431b8073179d073623385cd0bbe178c0e641e9885a0ec415141cd90c22e4c216849f01da192c5ff885508b211b40e641bf83f607dc12541a783da119c2e68063050e177c0d38669037e082c06b80c7089617341458fcc837f443c0c4866903ee119c2e6842d03d23944228849f037e16c427c8723041e21546428bcf19a20fcc66e420f8a1e142428983090fb907a623385cd00820e6c1458370834f119c0f482cb034e0e2410741a78b9a177c2f185e103da07a410788610982069c19781950b5a0c1417642cb885a0b2c32c90050f2e0742165c18903da119c2e685df0bc60bac72880ed164e0b2c16842eb885a3454151c89303a10a1e69c84668417178c86e815782b6055a0dfc2a318bd060e21f824281db127c21681310ffe3372031c06305c214ca031c18303d207b407681f70a32018c0898f3b1db60b841c984d31a0a2ebc380828705d602b432440ed8306146417081bf072635e4076418384160b840c181fb0a65082e105828d9db602fc170833b110d082e28c82e10666174c0f69155051a09c4105839503ad0cce0c182e11f6a0ccc18982d102c6169c170827101da0ccc7da827702b6239c2f0813306d62e021abc5a90899060e199818285d715cc24f85f305d5060e170835703060bbe17782428a53007400b81d68a47326420a8c9e8a333b6c233450f97fa2fe41db8bfa89eb127c2b9848310aa3382236c459083e21da19cc39308d90a1e14385e506710cee18f828686733a7419d816102d643ac19c4227844e32b2278c8210fc913b62e685df0bc23ac477984b503da3afc68b836d1c9513160b8888c85a30a2c168830a8983075c2e28fea875305dc4df400b8752002a25fc65914491286145867e86c317842f2836085df0584177449781ae39bc228448995162baa0c2c0d7030911c66f18aee889b16c4858428982c60a2221cc28b21610e560f685d300c60e54858820b0b623faa1ffc9630a0a257a1e9c8d503622482062c0c515de1f0452443a985160d04711438da09e2bca1c4c04903ad002e2e883410015083e13c820e851b0a340f490b086f309cc39b43738c062f220e1c00d020106a63058b9c8203040419e81c300c90406032833d224a1444569851103523f3c08041a986e606a214dc4cd05350dce24288f686b304bc21f87af20650d3e0978e7d01ae39bc7284345843606aa19ec00d0a1e040a19bc451063701246e080dc856337342e241038206044c44041ef82ee283a0efce231ac63c6a081c0bf141600340ef82b11082040c42d85070a2a074418d88891a7a07ba18dc4a310fe3df423087f08563077c0068841090a1224081827d0a0e14541ff81d11a7a223444484390afe11843d641df822622040ef80650a220ac444241df82262204283851100ca077c19b8885017e019418d8547199a1fd4441858b13010cde006892d1252151c6664323801a210218dc2f504ee3a8430580650a8e41aa18ac01917190b9613082e481530144054419d801a0672184c3470df90bc6231903280bf0f1c02f42ef82b63ca2158c6050ada0cf42fc868d0b56059c69841c3866a0ac20acc21b0aca070c0ac801b1ca20b042d78b9e85830fac1f242b1843604a459f42af8c162c72152d0c30ea10a8609a87ae853f0e6401140ed85160c4c1998e691e4203b2144c16b1e51060e0c18338850f0cec2e888bc842708747a542098a9238ca0f5c12b2139079e2b6856e83bf0d1c1ac41cd884628c420f8a76839718142a48eb6838f086c2a141c38aca011c12441bb9c7a2e920d3c80f214d067e1d482c0819735e403240c99f0a0822006c0cb1d020032041ca7f090a2b72006c0cb1d7a067c0dd81cb050a398418a8083034e0a140648d05098a16cc7f385c9001904b63bc8c6481b7))) (q (q (ReplayFast.packedGroup 6 0x112c09d806509bd04ee1be802107d202ac00682e31eea1302055c039093e1ffc64f403f900a1904404403981562f0409d8b47007e327401c8c4902c2057464f8c1902960ed41e883d71932148c64b84550cd5052e01f813d885e327209dc03f193a03cc1ec83dd1afa039623384ef085902ae01c8c4901ca053c5f780ab007e32740798f2c81cb1b94072403f829604f464c8055007e00e462480f30312056c0b0815f068e30e464f8c9500d604ec30d859104421bc4648414b807e00e4624814f17de02ac079813d1932015401f80391892053c5f780df192e0d9401d814b187201ac33483b5081200560528014827b00fc079813b07aa19a209dc03f01cb00e462480e505aa2fba07bc2570d71039601c8c4901572d1c07b80fe807f03cc01f8c970156306406f8564815700e40ae8c4880ef024c6d58074807f0f0c5e0803f168e100c0198039189202ac09e868f0c5618dc2438de8807f2f0403b803f007a31c45f784cd080600cc07286cb0715039601c8c490c7237a409f80e481ff057460c407780723124079806700ee02ac5e0820118e2100c07f86cb1e3e0d942fb40ff8806024c31c86eb0b8a37a203bcbc1192201dc10340e582b630e203bc5850806024c01c8c4900ee109c055c40b013f058464f4077880600cc04986eb0dd21b2c31b807704420894647819b09920e2a01cc0f30afe2d1c0558c1901ea2fbc12e80df007a35f464c8c97193a0d941db800d013a03fc61c8039178204ec07240398156306407980f517de15fc5a3803d01be325c6be8c9d04ba32641b283b7001a027407f8c39014e01ac2048051002b01fc00a8c91040e161404f8239049900561008e8b18e2323c01c84cd031e005207fc0ad01ba04dc0a68bc101cb100c1c240ab82c615fc5a380f3015605ac031c063002e019c1ea8c9907ba3274204809d076a037c64b8c3917de04e40b78c9f094a19245e08bc50dc9018e06f8c9718722fbc052813900d605ac64f80e5076a0f741ea8c9d1932148c04e84a500aa19245e0803b001a03c4031816906ae32542158d851922323c1008235225a31c438082791c5613343d4846a81cb05ac64f8bef01be325c01b8c39027205bc743866900ce2f040a8801b011e0ae464d8c7102d6325c26680f11bca0d5c64c8f190772039443940df87b601047cd82010d2102ae0b58c9f1e5202ac079857f168e00f400680670176037c078845f07ba02fc07f8c9d0be619742528b890d4639144a8457f8cae015c0b7857f193e03ec5f78a3301560254079868d18721a642278f29192e00b400680dd0cb2010c5e0813b05720fac64d469982d2447a346c05702de058c519466b86ca2fa41d1465780ae05bc07d8bef146603cc14582de8c93100c76a8de88bef0f5464c45c794ce30e22b2cb4701ee15922e2c487084916d661c859f82c630622cbc1091831162e6f58f0a8aff05ac5194565889e2fba17ac1ad1e7508662268d6483a704bc10d82f481c70c94097828b13860c3c23983f7043206ec0e98e6f01c5156e1338fe482e705cc6ca43158232062217ace671e990b3e06d8d7885730d9c1fe881d1c8201d213ac2b91ca906ae4a7850512910406006827502020bd20d1c1a30355040622f810085730f5c855410184ea0034080891f212e3f5c4b1902f001a212a080c2cf020207e40fa800d05f20ba415c85650ab60c522b2c2e903e2340c0d190010bca06aa15cc1d9001a0ae488284bb03e10ae630385650f56242448d88ff0f7a11b419580e1057218943a3857e8acb181c2b2850912b624343e18903126e0cac1d080e1057a1d042bfce890aaa15842ca8547129915964828961121e1f1449c832b01c20ae431287471b4a252a2adc55b1236141448c455b8a2614344aa431592ae156c7ec42cf859e159417485c903e235ac00e844906291596006827505e90ffe0ca8188874f242c4a7826711810b3e2f48275001a0e9c1ff856512aa255c28682ce8acb0b3c2adc5130a1225721ffc3ff12b10e9e0068b7d10810bd6497848512a10b3e22f87aa84eb07e40fa800d04ea01940898dd9125509d600683a7001a04040fa8113017e212413a89050946252a13ac00d0226212405f8d030a0e240c4a4832b020611fc2ce894109163d320d2c00d211d04060fa82e10202070c08982ce82030b8408081a4803300646b641a59a0607c40d18de682030bdc00682e11a0607d40f8810111863b3c13a82ce8203088417081f102d2006468181f903ea040403f896882030b840f8801d034a0bdc006895f03ea040418a910512c614341c9891e8203003417b82f50f8e0b84167800d0202241c070893a84eb09d41ff42cf85ee00344ac82e1001a070c16745578aae0f041de8b3a8aaf31a41e48b388aa71984343454388d2127a29ecfb502523b6c05f88868a7735e40cd453386664412298ce471a5a28da297c1ad16fd0aee2e182bb0162355a28cc4b50b962112287c1c90225132e7238d7916a23ff468c44ab85ee2e0a236c9ff090a284a226c1ad0225111e25e8d751bca3dca21cd0510682156a21bce291ef5055e231815687cb32245a28c8b19ee32020abc15703120c6410585e682af06242f2815685870b0c17d43898a9a3dfc1f583e5071210dc2cb854d1efe3aec26d8ee32236013485041c183a607040114027804e016a1c4c4390712) (ReplayFast.packedGroup 6 0xee01d842e80ab002464d800f1932103c1b4803b192e017c3748063074a01540378c9d013a0fd445486430afa138c0018bef006e002464d855f194215d42bc852102ee13242b340638076002464d800f19320da4368805f80062fbc01b8009193604f433a86df07ea3c8c1c38469099205dc24f403b80be0ed40018bef07ae0f6c64e809d008a199401d405f80062fbc64b806307ba2d1c0b3816b1872306409c805e80c7003c64b83b519320f7c031808782ce30e2031c009193632741fa809d00062fbc01b8369081e01540378039014a04e40178bc1010e1b540318c9118e205b473b84cd192a1b1c2b38d850c1e1484647818b046a087a043c139013a1bb433984a702fd018e0048c9b0daa0804648400f80062fbc01c8e19192e003c64e801507aa2d1c2a280578c52198401dc1671bc230e2013c0ef093d00561d5837700063864228400f87a215a2004c00317de0054624800917820504013802e8013003c5a38dd30dca002400a800302ce1ada007c027193a005462484a70072009c64e800f192e1514317867300120054624809d0275002600a8c49004e327404e800317de00e464f84a51e2e003c64b80390ce218b42a28b470076002464c403b8cda00ec01c800f192e19c43168545168e367464f80151892000c0438207029e0044027c063183100ee0078c97076a0edc6f28c98804f0054624800f0006015c7288d2c802b005421783b5058e32640078c9700062fbc01c816102b6057464f85231872306422a80a5004e3c4200ac00f192e00e464e8015168e013c04c85450c52198401d80a119320dd40b0815b02be327c61c8c950816380c12f8257194214e419840a181fe00ec01c800f192e00545a385450c521944788809e8077000c5f780a301fd005608b80a1178200ec03383d5193210240078c9706ca01541da800317de3bf461c806b00290286001800f17de056c61c813f005e05f4049c11707ba039203bcf1108aa009e32d86d91be1003e0018bef0072003c5e0823d1932022c64e802f012605046248d1f168e14fc013862902ba3064008809e801f000c5f78039008e01f409b80c5168e00a400783b507ae327404c805b0c56193403b400f827a33f4023807d06de31b4264800317de03145a38029026e08f464c822100720efc04c805b0c56193430e80c10142003c0e081b518e10316023807d19fa08f41ed8d1f01be31b46248463205e072402b8113018a3272046c1371c2d01d60018bef02ba058c2e38c48807f08a41298581186900be64e809300062fbc0178039007e2d1c03a8c9b0e723a0a03ac03f168e083464e800317de00bc01c823d0a7e023201fc20d193a024c0018bef07b6347c06f8c490212306401f802f1af500fe01f8c9d0126129464f8167187201d420e84211fb101d60018bef005e199c03a420d993a000c5f7802f0072325c6f486390c9e01de060800317de028c05285b4807f08342be8c9d0126000c5f7802f007e32641ea8de519360fe420380750c6a18fc36286ef085238641ea8de51936327401c8c971e4611a403b8c9f094a123462481170fd901de38883b0807f15f464e800317de00bc204803f192e100c1db8076807f3274106800317de00e468f80df1892042460c80a3007e326c1fc8c36807f083406f81091832347c62483db008232741de836f193a00e401f8c9f073605b41c4420d993a000c5f7802f00722d1c106808d880a023211ec3cf1bc9083664e83c9168d05f60018bef187204fc5a380a50072325c6fc8c9d058e3a942298db50c51048e3038e9e80af015c055d133168d015e0918c9900062fbc01c8057041a18a431786cf0ce602ac09b8141178244bc70b84751d4a327c008859e815700e40458c97086630ac650858d192205f4055420d800601645f7412380062fbc01c8c39014a04e48998b470052025411e86710cde18b4331805b02460834752423da2662d1c04a800317de30e409c803902fe10bc1da847f14cd08362348d1882fb026c0be420788aa167a0cdcc1901463c420a7c4550b2d052e72a8201220904ee0018bef007205840b38c49187204e40bf4111826e1b92087c5451b860b22082c06f080e0fd468e40ab82ca3252046c453011a36ba02fc039012a36dc314866102ce1a1c61c4045968e00e439e403f813a1294008866d02fd000e01f8045089e325c0018c9d0072118420087ec808b000c64e8039007e118422f80450ff616ec2ec872b0d4600e422f84610ff6113c64b80bb001a019405f87bf1af21f2414d87f2808b113c2008c96807f113c64b8003193a00e401f8c9904ba37945a38c9b078a00b42a283f506ce011201fc44f192e000c64e83b706ca00fc0668105021e04443458c1918922d1c5e0802d06e2100c022ced10c5500fe01c87e108ce04c42018bc100861a2c5c8807e800710bc2278c97007e326c1b380391afa112c230845f168e017c63880ab008a35e40014045993600e403287fb07fa01145e040039936000c46e8d29041a0ff411f8bc081571b5c055403f889e325c01c842f086635f423083d108be2d1c1ca8c9906ca017c638813b07d60fb41af803f02963bdc2b68dd910ce08f417684b28297012422582891832115464f816d059a175463a8689033904ee6be8b470072113c64b842f07a232641b2805f18e210cc1ca845f08c2)) (q (ReplayFast.packedGroup 6 0x30602e80c11292037c4a8835d0a16252a06fc05d018225240648271063a07248a140c18192070c0608950808b1cfc3878044819303244a5805d06ba03fc06f894f020303044a440ff81fe01944a840ff90820174064894b01fe037c4a7811108be01742a58d1101be03244a58e270c1903fe1ae894881bf03fc4a880c901be252a07fc84117220172064c0c9017e254402e8fcb129e06ac286810f122e36b4420892508e6409a064c05d01fe03244a8850b00ca3d444a740c981fe34e430084e300ba434c08081171e8e03244a7850d0726245a064cf47039209cc13a80c8822f25242848e9281ff2404485805d022e254409381ab0a9e03fa093c11712a2254c02e81270272253c38687431df504e608b895100ba365c76790111e8e25342d78127129e143482a891704223aac692812b1081049e0e4855104e6181c13a906a822f017428580650a0e253c10d884d1291043e6cb805c8213189c123405d821e032c4a7805d1296143448b40cb819625443c0854701ff181c7198ff080bb03fc69e80ff019625443c085710cbe0c9c30084bd0b963d0c02e8f731cda242c1d38901073a1ad449a80e106960af435f40ff8f0212f406589510b96254c07f890b022e047c1d38109122e13f47b9893503da0e744808465228a1ad208fc5cb0c0e32cc2a38fb6821304244a48513129d045e08489490f0215ac4a7810f0223144c48b410f8196117c4a841098f0235e41c9878101962544084894f0ad6132a084c7810196254479d80ff1216254c25e88c104ce042427689010b8610dc2aa80148213172c0fa82e909fa24042aa906681ff032c7a18950806f152401b40f78b961b9c26e40e585d213b2065c0cb12960394285894e81cb039442040ef818a070a072c0cb129640bc28389488197032c4a480bf067a144419d894e81bf0cec420400f8ae2173c00740cb8f02032c73f908481973ffc7f88393122e40bc84040c58bae02fc4a840c18a263a4a056c0ad0362099c11880c1028e0a72060c6a30d7a051478740ad83621a5434b8d410d82050c14e40ab9d3e146477940a5980a078c5ed40a3814621ac45640a38a12143445740a19c96044a04fc50b0e5d026622f9034811b118422f84df08c2027c04683210131027e04380bf0132118404e82af163a180c4c685d90e52342c04f85070676201441687cf20721f6a04fc8030f9a1f6481c8826813b02fc19e4099811a118440d806507e6205c05f8507067a0cec40c40938ba210e2046c06508c2023473f8511102d023624284610a221fcc043c393019501de2b5844680eb14f40e14063858a03c202fcb3900b703d4594405797762edc22a8b9880ab435c26d404f80920372022c12f0ab2239439d821107c223ac187404382d20b9a020c2df218a049a01dc1e919ca0f045b04039808602b40a680dc806f12d426c8e19172900be2d684d508a100a61e78b94802b0cac7ef401188c20bc2007c6051dd1002600a83b500062fbc0178b47005200440078c490012326c037803907a20f3c64e8c97013215141fa83671dc218a431984cd0d8a1bbc63883e70daa1484648823302c2057c64f80f71929005600a8010805f00bc64e8011001e3124004803907aa045c68f8669192e09641e187e0805f003c62480031a3e024a008c00f1892057464c800f189230640088455013d004600880091936326401b86530dbe36240178c9f08de30e4007815b189100de60c800317de00e485f402f801e0584624401180062fbc60c80a30012326c64c840f001e312401c8011193a00bc64b83fd178200dc7528077013d00de0078d21189100be60c801101163272008c0091936003c62483f907ea2f0464b80471c2e3bf409b8c390022026468f8b468023106c0018bef001e312401c8d1f168e14fc014805b0aa618a2007c00317de00e40078011193a00bc04e84a5178200ec64b8e17026e05fc3388655006e3264020819a806f00440178bc10076325c023807f006e0db41cd835d1a29010601b8011005e2f0464c80410a7e042433440418012326c1b4862d1b3a004464e809d00062fbc01c8ee5008241845a3403b802200bc5e0800f193a12940048c9b082200e41fa810f168e0f0c04e84250dda19cc088817e806f003c0088c9d094a002464d80390076326401b8c97021e0f545a3403b876a00ec01b8c968077002464d8369001e004464e84a5013a104401c83f5021e10945a386eb008236747724037876a00440178bc1001e3274252809d00720f6c0228671011a05fa008c0091936000c5f780390076325c01b8011085e0ed41ee83d1168e326404a805b0c5a0d3a008c01101550106007848b0006081c22a814f009d0046042800317de00ec64b8037001e00e402083b500b618a41e880111931010601d8c97078e00ec0018c97001e010428d8c98808300e40018bef006e021402d86290023004460c80091936058c89c8074807709ac0208c3902c6003c0018bef007230648998b470052025402d8629002200ea020c00f0012326c0018bef007202942378a671afe2d1c33283d90caa042460c8f1100770f3464c400f993e003c64c804100760ef464e403b8076327a020c03900062fbc64f8041168e00a404a805700b5010601d802f178201540b780870082000c08f8e170d6e01fa017c00317de0504017405580aa) (ReplayFast.packedGroup 6 0x18bc31b86730b15077e29d8d3283571824732860902be2d3a087c4e919ad01e610d833512cd01b677b81e7222e0bf41d7406b8be63294259406980d602fc03680690e5601ac684876680db01a43958d0700d501a603580bf00d201ac2ec806b0b7a16ec3b34069801a1d7c03c806b0d2601a4036810f022608cc7a4823c821f1a8c34981ad1f7e084c117875280f306ac351806b00f2074c08181ad052e09ec33f407980f21ccc36186a3035608d40d681df0b6209ec2d78299021e3fe211ac6a31f7e08d43be847f0efd08d603580bf09021da203cc23500d6176403580bf00d616f403c876909021d9203cc06b00f2084c0e18235047e34243c7423f80f201ac08981cf037a08fc2a48064847f0c4c8798335229d08d603c821300d6070c119806b0a1e08d2117c06900da08ba11ac235047b1d64242875a846b1cac349806d00d208bc0d6806b0386044c119c783090a1e7203cc079042702fc0354079847e1d8c035806900da084c3aa80790ee604e434a844d045d084e0358065067a1db40e984810edd06ae032806a813b02fc046407980d201b452b406b80d608d43a7806b8426027411e806b040e0652035c06b00f204a41a4407980f201ac1f7821b0252232a03cc06b025e0c94037c15502c23ca2035c24d00f2180463f832503561804035806f00da0fbc61d823b0bcd06ae10d863c80f32e4411e824d04ae08cc03c81aa847f00343ae41ab83a611cc1fb81ab088a3f9c11f84850ed908fe11f806f00da12143c287650b860cac7b44257849a01e4037806d0ee21e843d28e0903a62c641fb879f06f615642958fe70e1a1dac3a18f82849b04bc11ecf53047908fe242878a813b08fc04e8f52847f027411ec79309021dfa04ec213047a0274231874a813b3eec00684630512027211ecedb0626182411e876b0512179c3c680e10e9e01ac034806d025e43546068f4f172d08f6079800d0626182414485e7013b3b6c3af848508be3d1404e4235890e12143a64233890a1e1a109c7a3090a1e2204ec06f00d201b43b287870e921dec3ba842d084603846188ba71e9e3072046c4c9011a175c032809d04260cf204ec09d011a08cc28a88d08467121419e809d00ca08cc04688db063213242eb847f11b210fc261812f2066125c1cd4233867a023403284c90bae084e0a29033118a37341068c6d227a0922106c5a502ca0baa0a2c5ad087e1104160408d83860234032833d030a405a025c04b13a90236032833d030a1c140468129067902360a2833d00ca06141068213011a12045494213813a0a0a046c21b011a18947e9420d828a0cf418c8065013a236c5288461043639243f8830d04f60a020a2c485067a01940c2814508fe293a0a2c33d090a01940c2809d0992175c684847f0e522364685903914d6389c7a88144811b0c64186830f064e09ec6a5808c830b0c640c241f3850a0d1204ec09d03e6222404e81f30a0e083411987b4830b0614261812f0426363c1874233813a07cc19d82331a120cec2888ab28467003404e81f30e561a8c05f851112ca3f044d8420d8a0e02740f98ae706761444578409d80ea027400681f30442065410380bf0a0e144410681b1153208cc19d82d2846711644cf8a6513d10836288850700ba2b4c19d8730840f0c6421f84c3025e10d424b8d8e822f045c72841f3840e07cc0328221017e0bb428884851f9e2612103c00d0442019428882ed15a507ce006805d03e602fc2888fcf133d07ce11081ed85da01920f4d10f07b21142003cbab17ca317462f8bb31866001c62d41e384760c320e3c065206907067f78ada834f07140d341ab8046363c83f419ba18a018c2d9418b8b924322029c05311bd061e070884e82ff12fc1d5417d82be2c320a7c10d08a105362c78066828f0c5c82981671f4105160a281471cd62b720a3c4b30a0a11c20a2c145028e142c1d64147828a39ac56d41458a22141c3fe8d2881ab03543d387b702ea1eea06ac0d50ec220da026c04d0339050e242805c827f133c570413d864a3bd209dc00d05f504e66a0844d1f7d049e174800d023f117c00540f7896a03da027c2a7009d02ae2e585db0c26224a014c54d0c0e3ffc74f80290155045e18c843f21aa38ac097836f07da399c84e40b58ad6047a031c0b500c504462a38372821f152c0e3410194d2168c37a40ff8d2615bc108822a81c711347f240ab8a9a181c7ff83910155037e7fa85a101be03fc080810f022228340ca8481144604bc61685a901c50446145810f06320a54089850f037a34d409588d6821f1ddc08981cf037a21b4150826c820316847fa80ff01be0a2c08084dd09b206b40e781bd0bca11b40878f33175e02ec14e8f970d4e1a845268a4509661c3485e410f8ba607b477c410181fe037c14584bb030e04040898ec1141a12045118b170d51040625a80ff0ae6120c2d380df05160724080810f197202fc0f984b318261eca087c1ff03ea02fc2598723192504067ec810f05c20402087cfc9020302fc4de826711a503fe29e80df0a92061c3068b2a81bf0a2c2e680df01df3cec4378d7881bf0ba438e84ed0bc23f2c06f84e10c460a8427a40df8392047202ec0c512a2032402e850f01de2522062c0c90182253c255805c818303044a880df0201030606280c081bf01741ae894b0182032476d850b12a1)))) (q (q (ReplayFast.packedGroup 6 0x1fc7ec80571e86148417b8d391e5e15cc7fa846308da17942f0884f05ae30a203fc5f500ad01ee76d805680e728c424281ee80af01cc7e1807b00ad01ce039807b817e3f0a039cfc3001a3fd4039872b0d46044c0d68fbf1f5901ce7e18d071fe9015e04685a0809f11540a3403b852239c2017cf1302e900a60e18880804714cc1674007829600bc22f8029000e10bc0c9400788be181c115802303fe177c2d38ee3000e073c2a690010211008e0038e250b05001e0118607045615340a582770052013c0ff85df0b4e3b8c02b820100760ec40038cd70156215202bc2451b75008e014803b0c0e1534011404f807600a4303854d1c4a008e2179100800f1534800822b1f9600a40f882770296001c0118e2509c2439c1ff40238a9a181c1158007005209dc0a581ff0bbe34e42d485a71dc6057c011846507ae0e240c4833308ee036c88040238456181c00381ff0bbe16a4011815b08f1008e115814b0a9a181c0ff85df0b4e3b8c69c8201000e40047e5802903e209dc2178d1900e60624083815f01560cba003c007045609dc22f803b02ca05a41ce854d2002052c30385d7099215f487890f308c634147198f2900f6363c011806700ae02e422788a28077052c017400788be052c2a690010c0e08ac00381ff1c4a087c78685af09c20be41028f57073a3f2c01481f104ee175c264857d21e2113c03f83891c7200ec719831102c6015c0278245073a0f040b8404f8556013c3ff417190c60d545928b4b167a0b64596403b873a05c401d8245082e0dfc1aa823e82e321540dd40738666377c0ca40078456181c2ef85a7220a08040d68ee30a9a01547ab839d1f9600a413b800d0296118c22f844f00fe0e2471c8073164e058c366842f112605c400340738d6a213c3ff80731ebe29947198350847f0f045b1422b88be1534303906a838f2e5474f405790aa015a0ddcbd117ee2d8a0a5c607207d01ae0a5831721b601aa0a5c5af202102ce0b480b280d701ac80841099f4a0a92035c24700d612e476786fb1a89041608289a280d716bc25a85a70b5a406c0848ecf2192052c30384770af60cfc03281f100d5052e25a81090af6154462a405b8c06016a061c2e9001501b67c18f4108320cac13e86c30d5618941a5834d1f7e34dc04d822a80d307f407b402f8a9a00bc03486030b2a444429b911121e20932034c1c7005f01a4301854d21e600bc866839309a60ecc86586030b1a016e79c85f8805f1534034802f00b6119c87980c30976136470f84da80b701b42a690f300d20fb4301805b087e179c23e8e5105420bfc1cc83e30375016e2a6802f00da43cc1d5805b00ca401c2a690f3085e180c2c988930402052c27084bb0a6e184414f405b8a9a3c1c036839903fe441425d821f0499013e0d3855707920ef402d8b20805f180c184806900da00bc22483e3043e013c11f424d8c2238f211fc54d0c22188a0e3c6030a9a41aa027c3990a9a43cc6c7886e805f118c2a68d3900da13642708f6b005e18440274057831211b44278171167a2fdc02b406980da01a42e481c680d3169c2a690f309b6136403682a11c95014e034805282f701a40bd40e780d2039a054c069015108ce034859a846301a4390422b80d23baa0f6c0691d1d072e03486dc833f01a4322417580d218620b3c0690c29051e0348d928287427c7694105891e12544c540999d3e17847794071813217a4038800f001a34f48698fcb217614244a1899310222a5c55c81951636226205bc16502ce3d5a04cc5e900e2180481f408f901a12143f7407180e2144c007c1e7001e023c04c8ad108be3f6204cc1e7001e023c05b809902ed02de08283390485023e04780b7020b287450040b7810e003405f81ed128a23cc56280939f9e265a047c50f011e023403285411589023e0a3860300e33a5455e400f801e01c428780710a2208ba038c2330132288a007c1e70466003c0388a23011e39fc049409f856a08aa049cabf032a40aa047c23311ea278c133879902862b1c0d8809313323f0482585050d4e1a8c193832909661c0c34b870d0c421af411582311e1e0844047809f0aaa15c42c38acf095e382c29384a70209027e2e785f90bc22afc85c8175013d024e47a81b104ce02dc049821104562afc34b86c10a0a42a42598f1d09bd02de47a8505096615c4056809f832a2272038c1e7001e050c0e5809f00e202dc28880650ae2142c56140b7822606b405b80651af215c406d8211047d02de2e8828b068243f405b8163062102de29b85b31a6602dc30b4071817e1444032824d13ba2644133850b158641ec46e8a95033e07641088257064e01c471790471a11095e6fb90a280e301c42e785bd04de17e40b381610bc605540cb8db10282225a126c0650226391c2b781ad1a5a084483d823f847e142c4c9423f82721a54285822b13bd027e2be817700ca027c2a48a1f1b92379483d41cb83ce144447780650a1623c42e785710a61003e0f38233001e05dc30283130bce15240ca886c801f079c00780990396019211ecd790329003e0f3822f051a070c28284b30b9e003c83981671955050e0068143124508d670e86be8467117c500845f143908be55b848514c1084e2168c2483cf407c560419b844a08a463b402d805a383a02cc0fb00b1042e085819a80b3023c0a080590c56) (q (ReplayFast.packedGroup 6 0x3c03a8127012502ae047807f02f201c400780ab04fa0cac7548a690d76342c2928f6300f502ae00a800f0156264c22f80bd8a1a00ba03fc07f002a263c038801300fe003c55b8007157a099c2f6855b05ea2aea049c4c91bad01fe00981b100e201d455e855b131e003c264812680eb003c0eb809e802701d4009405784fa0cac30f401380263f84009808f02f201c42488bb507f5004e02b80710bd2023c1a3800f156e2a4c3c88075131e004c13e80e11a96117c3938e9b0d5e1acc31286b1005e06bc0d984990d461b6c3a386bf1a9e3e0c1a6834b017a039c06880fb0462059c1cf83ca80eb003c0938057811e132400a807100ae231c476827d065629a44744057811e132400a800f000e01c404f83250aa201d413e832b08be0104017842d00ae29a47f04057813e003c02b8a930706038461285dd1a2101d600a870480e301d40f3807100fe236400786011d1a027a03fc075001e01c40f38601013e121474688ec80eb01d4038c00f03ce01c411740758442027c0ca800f03ce1804104809e804712144064015801e008c00a8fcb158900560118015001e001c74a8057801e2af40a588ec802b0054011c2dd004600bc02ac45f001d008e007850d01ca0b4a00ac01504422b1400785cd013e0a2c0778194802b3f2c007c09f002a079c007903500ca0c6477b4015813e003c81a8065002a0884011807f156e027c007903500ea015403280150442008c03f89dd0946264200ac07f206a01d402a8065001e15f404980c3002a27743ca89910656015c24d8ac303ba05ec2ce4015802a024a061c09300fe40d4032809f1386027c19281f31281024e03f903500ca003c04f802311dd01fe81a808d00ab02fc81a40158a1e40d2007d03500ca40d40068015001e2b144a2805511e602fc0494055894240d40078015011a2b12007d035002a01d405f85110a2e27744c8800f0b7a0cac02a88ef046a352202ad035017e00542888991001a250403a89dd0a2e003c2de832b008a353c05d807f013e0c947bb805480ff00540068075206a06b4288851713ba003c81a85b7017e14444c88941065601147df401580ea40d400a807f13c1005681a8015018a02fc4cb40b1863206f48708baf03d6392a00ad035001a00540078517016240d200ad035001a0054058c2191289005619590350b7a143c00680b101c622fc6a4801502261af42aa81ad01fd02c681a850f001a099c45f81390e8216047c14075a06a019406580b104e2030c81a80751586086c2858ac50c160cd48a540b1818640d404f831f016201d4561850b223a2b12065d035195e070c16e80c3834a030c062c07f2069030e81a809f0a1e13cc29e8219132d02e628781948163065404f4023896e008a056c41f005d02ae4c88007132d027e6e2867880ff145c043802e80f72a540038a9a80e70acc19e40578656428c3128da080ab019410d8317061a04a408140458d421a8c68586bd1eca17ba017c02f1dfe015c0228463024e039402b404580ae01cc7a18fdd008a2cc402b8ff500f601fc438800d018a3df402a407f9fea015c03d804506560034062827d00fe3a6c2458e2d10a901fe02b8463030e11b203dcff500fe213c0bc8bb5092211b2039c02f1dfd011602b8177000e18042e4804500e63ac40e38dc71c6a3604373407388da015c300800d008a01ec4278e3300e501ee869805680e700bc48d897514522c6c43a402f805e2cc40e8804500ae1804719402f805e01ea02ac463109d00be02a8b79013e09f402a85bf008a015c7dd80731fb2074423680ab0e7e1d0435186b11f7e0a6425681ad017600d4056802f145502b64e18249041a05146368450805f1c3c25887250a0a415421e843b031e00ba055cefb216e26e204fc05500e6027c7ec4073808a015c303903f1cae0c6441c405580f601cc7ec8055013f17a428280de80f700347d6407380aa015c7e58607163a085a02ac07300aa1684055800d056616fc02b84630bea24247e0827d0d42342c352846d0fa60afc4dc84e71b2101ce02a85a1001a088402b85051fb2118c42780731f0609fc39f81790d463f040654073801a015c02a85a10a0a3f64303832b008a15542b0859504c20d2c35e86a31f82253472d831905b5015611085bf00ae001c7ec855d00aa099c00a4055808a4004039807b0bfe2164236827d032a015c0038fd9008a12dc6bc8f3b00aa06b414b86a11a163de42458495021226da03fc46300ad01ee02b80450c12179c18f81d080e7015c00680451f762422022c00d1f5a074402284930b41011614a8045099205dc03983d311aa01ec1d485e500fe25e413e80b11fb202b4825809f10f60c9c108830d025e07bc240800e8163011405c407f8bc201fa039c07b00e626cc02280b11fb202e62a3811c816301cc02288cf0362156c03985e100ae1c744b7407f8e3a015a039c04500f6015c0398fd91f961214231884f08da23444dc897103623882039c073090a178402b871d008a234413381b11fca25c2039c48500f626e2022c54b145613240bb807300fe280c2f2805722a23f640e8847f140211b4022832c80ff02c426484850bca015c8a88fd9052a11b4231884f00fe030c4b8407f81c201fa058c07b1fb901fe38d80b11c9901ee02b8f431dfe01ec2d0807f015714147ec407b80f61524515407b80f6) (ReplayFast.packedGroup 6 0xc0ca807f00770c6404f8065092e0c6404f807900763e548534079813a02a405840358632027c03280b10076125c0548f4a8007000c1a18003063201fc04f830b0b62028c038402984763bc2001c13300fe027c01a80031e6e00a201ac035066a04d201ac135026600d403f809f01920c6418585b1016201c403c83e109163f8c066413580fe027c18c860d1c6e04d4186830b047616c40aa816100e104d603f809f063204d411d8301037e055209ac09f06320c3c2d8812f00e104ce03f809f0632086c09e830d00060cd43064079863201e405880711f3a15dc27d90da825f0c646c141138226336a08fc11f17f234545fd80db1f0a2c7a08fc0d107622fea08ec11d18d2036c59d411d805e037c59c405f81be00bc02f411b979a32dc1148c82822f309407a8c5c822733742378c3c8223112425a85cb0b660e441cc8d8e80372c4c06d801a821f118c1ec410989f2030c0b941078b5a098a080c49106560402081c45f085903fe3e6808f0f9d01166a7832b008903f6032807a817f0ed405f40b9876a02e2077c3b5074500be1de802e81cf0eec01740e3877e00ba06fc3c9005d036e1e0802e81a70f0c01740d1877200ba065c3c7005d031e211802e818b0e8401740c38a2600ba007c47b001d02c623e800e815704cc00740a987d2003a051c49d001d028609a800e813f04bc007409d888a003a027c415009d026e0d081a280df001c037403f806200fa03ec4e90195006e00d807d1786088c5e3407d8336089a035c02b20ae088c0c7811a80b7083c0174011a2ba01ac02d85c9002101ae02d8111032a01ac24e824280230444008406f88be3732035c603068617ea02dd15d22a6016c6ec81950c0631fc061405b868616340e6805b0bfa16ac24e822d018500863898450803731dc5de822518f900460ca80c080074574001800d00d5000e19f806f1ea244ec1bc801103a6083400183ea80233ec40ac40039b3e1c5c0b685d5019a008400d844106de0fa42cc81f100fa004422880c7050a0b0c087800281271074017407f88d20312037c00d0182086c014c627005101ae060802980fe027c01480930146027405080a909220cac13e8bb514d203140b780d1025e034a014c02906b20312014c07f035201ac01484850162026c03780c4813f06a404f406f864a04bc71684610f5e01bc0b6816b01a204ec18680e10472305a04fc09f090a02aa03fc28b00fe0312041ce2d001d00a6014808281a300a426f40cd805212ca065c02905950326014838c818f00a42f940c5805240d2061c029205903060148886817f00a428e40b98052147a058c029154d02ae01489ea815300a44c340a3805224ba050c02914b5027e01489ce813b00a453a409b80522682049c0291521023e284802e806b1224014c029017e00d2014c09d00522202038c479001d019621f800e8053026c10380290886110405080928053026c1038065013a175c81982dd00ca00a404d84a1001a044c04780708137026c21f8065032200a204dc0b90125019604d8181013a0b7404d81d300c9026e04e809b032a061416e409b9cfe0652049c09d05b9023e10e90ec811b3944007408786d616ca03fc43f086901ee23b800e80e73ca4007406d965e11bc5b44055814600ba01ac087005300d401481ad001a140a014c02900aa152401a800d00da01cc8008071873201c2039c0291af20152038c8d7018e02c2036c50f0051015605c8028806b044c014c08d0052003401a896b121a01cc2de827d13ca359c05d8054806b16e4039803516fa01cc1cb80cd005e01cc766805588fe045c00740419fda067201ac055006a01cc032804115bd00d602a8029001a0cac036827d00fe3e240cb8e990e521ccc07a8d0b0d4a00d2036c32b01921a6c49b405580ca266c0dc899b0083081c0204035832e359401a827d0b7a12b43618f89132a0cac2ce8e9700da0fc469b841904a613ac0ed809b033e02a4179402983860b7402a8029032e070c2dc402983ca01c401480bb1ca201ec18f845680ff356c60a407b887e040c158833680e300a407e8055020606b46b281c309a100a601481a9005e070c28b81c080ab070c0f2805512ae0994060405583ca070c89d805d00aa121c0ca884680ab4494419404188fe003a00ac549033207c2009c5cd0bbd003e0078013202d003e0078b9b0029008e58e842c802b027c18f8015004603cc02a800f008201c4017807b131e2a4c070807f083e17d455e407f801e015417b85f5042501ee0f3849f00e20154017800f083a01fc03d849105ee17d42168cdc80f70154007802f00f63d0c286852480ff003c03f8f430bea14942828a9a80ff0154017800f03ce127c00a84910a1201fc7a1899280ff027c18f8015004603cc00780412099008e0078463004601c203ac1d5005d01c602a800f0c12027c18f801508c6010458e897b14be1fbc527842d01c21c6417b8c24802b003c76d8013001e0ba42e68d5d13c200544ef805501790056009800f002a03944ee4015801e132400684630125004e006908f0026118c0074013802a004c03a808f00fe05e4038800f04fa170c19580570d5a29a40d681d9152a117c07b4015802600541fd807e8027023c03f8179002601c40d8805720ea132414a800f01270ba408f40758026023c055807f02f201c40d880570992))) (q (q (ReplayFast.packedGroup 6 0x28a002c00517ea00240fe820300022fc45f6824f09d235bc3428709017e13341ed8c028003000c00481fd17e2080c5f6818d000a2fd412782f90cd2000400a881518de138c1d88c04802b00c4114867d1b32187434e81b5018619ea002c003001207e45f881ff17da00b43148d870dc2302c00a818d040a0ba417c802b01e205ac0b4801d18123004029825b0822191c2ed80050216301c2718535098d00ae00481f917e207fc5f6802d0c52361c0c6820517b60184600816d0056057c0d3402b80060024016862917b607e45f881ff17da06346c3806118020814591802b05f23024019806b17c60c141818bf304aa138c274818b180901ae5ed8c090cc219440538d6103da0494052848d06c60e3c1d94033800600240fc8bf103fe2fb40c6802d0c52361c0308c010cc20be409c816500662f8a016c0150012081459181ff17da00ac6d3802d014601a66fe8c02802b0064001800903f22fc40ff8bed040a2c8c17482f9012a2fac0ae818902be056c1518bdb02c204dc6008be318120adc04480a70cfa1a043318d23175203a42468104800b000c00482e916461324003806917ea005403f8c050146001405f807d09c62fc40fa8d0300d500560018019000e00240348bf509920ba417c8b23010a30140518005017e01f427184e517e2302c00a85731c6207c40d38ecf07fd001604b80090e0e1c246c386331b4e00140158c6f17da07d45f8408580062c8c003800900d22fd404b85db010a032c6f28c03180e3454373835d09ee00dc0fa8f2118162fb45f9858104290216001800700d22fd42648b23079e35e46018e110c621be405f80b909c61604048407f80d22fd40bb80030012176c26480cb18063454373835d006e07d4790806b97da01ac5f940698006002403485cb00fe02141028b2301961b9c601408583f2002203fc0690012000c2e581f903fe3afc1e790ae80d31324004806900fe2c8c0fc81ff17e22fb479d802b031a15d460584e7010a02fa048c575181501fe102800880d300241028b230146032c68a8c0280a3000c1018068809f006409d40098006117c0044033814e0492004c00308c6000c0198bfd001201441d88cd500fe023403a804f0cd20a8c5e68c5d0282450400c824b018a1ec203fc051076233547c280a880a3000c00c80330b96048c02885df022237f466a80a90cd2347c105810918b901460018033011a34e4027c0090272038a019c033089e333c065825d16b100ce66a80d1089e333a004c00902ee013c32580331bca113c03f4033803200cc62e804f0012192c079818902c20332027c03302ba3172019c17700122d6407d80cf17fa113c03a816b1bca058c08980728013000c22f80f3001200cc08b910f17f900ce001801901e6058c019800918ba117c334883b024e05447e580e502e602f420640338006117c8874009803203cc0c4815d026e056c0b08c25187a337400486691a3e0f546678cd506ca115420a80ef220e1b42004c0f3179a0024012803300ce0f6c6674009800600645e6815d184a0144079815f198e058466e815b187a062409b82a3009e00240fb81fb190632dc048811b0cee00fc1288121186a18d466f8cb10afa072c2bc84f7226233d2027c15d184a03cc0af8cc7056e096c0ad8c3d014e058466e8d1f199e061464182011d0e02441ea804f19a9061615b823306c60d948418cd4825f031c7e84035806a0652014c09f010604bc0b0802882f7006400189ed02f6181c0038adf011e2b9c2e5871d001a39b44d1805d103e2aa407086f7163a22aa0c0c463000505ee0bd8adf01862bc20bdc88902f61a0c11e417b95e202f40888ae682ef117c001417585d2000a06cc0d901a22c52042c7070e12361c3198647010a369a0a3c495091e223200cc00305ee0062088c111000500660a38018829f053c411808f1051053e06184f081af0074294828e8093024c05688f68033000c17b814f00320d847dd401980063acc2d4845f08c6006488784508033000c75985a908a2000c0bb83531d6616ac76d817505ee3d0c06b845f03ca118c32c8019051e0c6c0248e4b03be408a0bbc003029e05d475985a70b523d0c17b8edb01ae117c0f284630c120d6c2f2845109b2006418d828e829f000c75985a905ee3d0c22f83b102ee09dc218814f00e905de0018eb30b523d0c17b8edb08be053c617417580060bdc0d54171834e04e40b840d780060bdc06b4167819603445b7409d81be034c0178b6680db0564036816701960274599416799e211bc61f406d81be034c036415982e2037c0698b6c81af000c0b381590c12177c2d4845101ae3a8c22f846300ce0ec403a417199e6032c5bb4167855e040e081800282b3000c17b81478006117c76d8ea308c63e1422e842d1a2a0564054814682b32d5c04580a882970c5c18c80d48203000c0888eb08027000c69c8b0713ea149424881010b8226a42e680130bc60b4419385f11aa9052640c882d0922149209cc139201a207a09cc4950271051e06f8cd4828b03440658b56827705240c44139891e200209ac00308be001c21641339b1e3c02071c54319b903362258149022601ea064c0e310862fea060c525092a12a2054c0db005e2d62038c09f00e1028e59180db180902765ba846f16ed01fe6678b5901ce3352001c003018101e623f803a8007) (ReplayFast.packedGroup 6 0x19a4008844b0b6208b405b80d900a901ae2d481770b6223e2034c01102ee1124216801680bf321c5a280e7191101160228cf901be2dc200fc05f003e069a02fc11d00be071202bc0571f09014623f811a804b00946c5400980a2002201bc0370011018e031800880c303ec004405d83fa002202bc1150011014e0538008809f0814004404b83f20022024c203001100fe0fa8008806700cc004403b814637ba016c3df002d009624787e2803b002408c801d0109007e01780df164100760048177023210bc00e8161005a0494027810d001d00760b081770892007c67f803b026e01ec0908009085e347c70c801d118a33fc6e680a309c615dc84a84fb09fe3c943fb81f9004a011c024803f000b0014061802a8093052c01fc3e5008a2f5c65f803f19f5011601780db16ed00ee0048033163900b6004811902b619a4007c00f002d007e090800902de00cc08c801d02ee007c09e8078803f002405a813d02ea05ec01d801f02ba00b419580ba803f00240ba801f005b120404b401f869a120435f897d0fe229443798268803b00241ae813b006e065200bc09d0211002605f81770011002e025811701961312004c0090302005c00680e5001500260c08008802701240b34009803a001c016817700c205dc00e8007012205dc00f801d000e002406280128013007c0168491008a05dc00e8007002e029409a8009012602540bc828b0e46335c0b08c58808b00740038164805b00740168177003a001c00b8573027e03a42f0861319b2036c01780d116ba00240878cd2803f00740038525003e2a940bb80bc803f007c00381770121007e292804b000e05dc00f817900c200b42b98ab10ac211fc630808502c2020a016c017014a0ab200fc1770a4a001c05e8806803b005c00681770015005e0bb8181002e048c003802d001a385407880d704e630ba00bc181002d003e6f28e1900da003a00bc02d01e2007c00b801d008a178c0594045805a03c403480a302d2011461786890111011601681771c2900b60bb802d008a060401680570392001c0298e8700af00b404c817700ae4004270818103e23e3202bc18102ee00b404c85e100d2169c26e85e501363e32029c089185d011608985e1020100b6006818100a61ad4022802d10061f3403f88170922015a016c00d0302014c35a8177008a17a401680ff011e01ac0a4805680a705dc022802d00a6057c1d8805d00fa113c086807480fb00240bb83b10bd20584064807d0af2023468f80d3198902365ff82a90bd62d7203ec1770762060408885a908a20e047c280a902ad01760bb842e80a706040bb802d00a60ec403e8d7d07b2017404680d118ad02360c0817700a601f46be80450bd20f6404685430cd202e45d08bd9184e05048a0814681730604029807d1afa00b40bb80f5023d0176611805d18b101f601681770762002405c80d300f902e60bb802e80fb308c6658c59089e017607a8bfa80a705dc593844f1dde014c069800880a705dc593844f1dde00b42098144808b02fc0bb8045005a017403e8053011e269a048c17b085a04bc004407d82ee01140478aac80bb05dc0228181011e209a029c0c501c20172022c177008a014c022802d030220b2022c045005a01f44d6852502f605e4006896101c22c6c60788b502c2309c0a5808280fb011401680eb0a4a02e400880f301c20484607812702f22b8c03e8023001101f60568a6e808b012c0228053030201f2029c01102c9011602280bf00a501860638060808b00b405f804480c310b4004404581c201140bb80c500bb0ec4611402d82ee00b202bc27d06562994764852f057500b60168123017e10b402b80090126031c0a8898504fa0254195816514d2296202bc00d085a050c004402d830202fc0bb817b001a0174030805702d6030c016809082d705dc05d4057817e05dc0bd806100ae02ee061899a80af048c0b280bf02ee05ec006805d00ae150c83780e10296309a02bc5c304fa02ec0468dfd02d6038407a804b00ae0cac0d686ad03b23e320b5cc23011600bc0044061801a0174091899f00c2206c552815d04fa3df40708e9b1472229c245808282cf236c06388e282cb06040bb842d0262002209fc17b027e1574610415d80c20cac4cf409b813607c2009c01315c5055e6658f8516ad004e009882882a304bc0bd414b891a12540bd410982ce2dac06d8cee803300640a540138032004a037c0190211000e0378002821f043c001413b80320c5205ac0b50005049e00c840c800f001c00140b7816e000a04cc099000500de01b80028247048c00140f781ee000a06ac01901a90496001801902ad0486151800280ef01dc001411b80320a1a08bc0190495044e74f800281cb039400141119aba000a085c01909f1041600c817281f72e5400140ef80320b92074c71d0005038e5a88002819f00643ea40cd80321d5a065c0190f7102fe69c80028173180400140a78bb6000a052c5cd0005028e2e580028097006402540978032271204ac0191399024600c89e48113006413c40858032062203fc0190fb101f600c87de80d700643ed40698bbe000a030c01913d1014e00c896c808b00644fc40338bba000a016c5c3008900ae31d8ab2800b2ab42478aa080030014602802b07aa0002015c005180a2c8c0bb80cb00d100161ce800502ee)) (q (ReplayFast.packedGroup 5 0x5dc0118181001a00fc0b1812b002a0a2c1818307002e114401c801f000a05640198177004600b46f28029163a00740a58025005614b44e580ad01f204b2002c033000205dc0148543163a0024009814b0009004e000804f009209040ca8521006605dc02e8023163a138c00e80210026034c6718cbd01de2f4a010ccb51986323437f8ca6803f00cc0c081770052150c58e8023027204c40288cea802f00cc00080a3030205dc09580150b5e058c01485430046007470c844f0a02017400f81390089005600080a30632007401f8087089e158c7934001830205dc0008017009e005200bc03f03d100560bb8017002a00840934015800205dc0248669076200740178c4718a631a45dc805d002900be0008177009219a41d8801d005e2edc6228c51176200c4114858500ba312c0f0824f031a06dc6878d27189e319c7098c6a806b0124334801d006a311c6298c6917720056626824f031a00548af4035809219a400e80d3005e2edc6318c4518a200c4114844f0b0a017458a8c35049e312a010c0bd011e0414003810a802f05dc000801703020c6400e866920bd005e01f800102ee0082000c177076205dc0c08001003a011c016811d089e005c2a180450272052c00f800b02d2018c0b1911e802f010c023802d089e014c01f839921c20f8c00b8f4b0069010e0bb80170302014c0198043008e00b4227801d003e053a023c103002f06040bb8033163a005c006818101d9005e00e8047002e022c08e401780662c740038177002d011e0198b1d000e05dc00e805b002f049c047810a800305dc217801701fa1c5c03980a100520074016811d00a6060422781630016049c00f80c5008e000402a8011026100060008b6f00b22f52023c36f007e011c0998cfe80ab060400b80fd0e2e007408e8029019a01cc0b1802d089e007c02280cf1149005e014803f015602c40bb8717085e005c01a80e319fd00d60bb83b103020074216811d020a02f40934029806638cc0148034803b00fc019801d00aa0bbc18c817700460ec400b844f00ae01c404f8f5c80af014c019817d05de00cc0bb802300aa00741d88161008a2c740a580c1017a00aa02ac177007e043402b8450807f16c4225803f05de04a4845403f806616a40bb800d0302019422480550a8601a4035806d02fe04d402d810b00de002c047903f0296049c06a8107007e017c0d8884080db01a42d48177089216c447c802c80d701a403280550a8600cc22581770302112418c8b1d004621840b8815102b2123c012814b015a2a92034c44b02ee06043349141030501562d685a900d601a402e8501089205dc0c0804909ba) (ReplayFast.packedGroup 4 0x2ee00340c0800502fe00040198003000e022418b804b00763cf422d400780120014000818102ee007401f801100ee10bc016811d19fe002c01380fd02960112001c00f002600040bb8077000e002400280a30302007401f842f010200b408e8003009a035410f801a802700cc0bb854f20d5003e0048005006606040bb801d0862047400783171dae01ba007c009003a05dc218811d005a00140c08ea7001e035400d801300dd0026004818102ee00fc0a64013800205dc07b80371e41003e01f800908a20004051804109ae0182004c00502ee00340c080091f1600f4227800f085e00b2007c177001a00140c08659075500260bb8713030205dc006800502fe113c016842d0002028c0028181089e00242f28eb1003a05dc006817f00b6042c00c800f0362002c01f831700821964008807707da033401380fd092a017a007c00506450026019803f0002028c0048293015e12f44c18177001a00140c0903f085a0c3c2f38237096a113c0bf802d00ba00d4002818102ee01ba004c177001a0604002844f01ba00f40bf802d085a00cc2f38001014600fc81f85890a8e13ec4c140058252001401983191c6600740aa834303c637ea002c03302ee008c0148319030200742a1800502a6204c033844f001d001601485430066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25719 : (runProg 6 (evenMask 217) (s25719,get4 s25719 0) p25719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25719 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4869 u107 107) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1008 84),(R Z5655 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1935 46),Z7140,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5006 u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1245 57),(R Z5742 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7519,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3503⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5320 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),Z5862,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2663 u116 116),Z3776⟩,⟨⟨(R u79 Z785 79),(R Z5459 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,(R u52 Z2885 52),(R Z4529 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4889,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5684,Z1076,Z1076⟩,⟨Z2044,(R Z7249 u28 28),Z2044,Z2044⟩,Z3335⟩,⟨⟨Z387,(R Z5036 u112 112),Z387,Z387⟩,⟨Z1317,(R (R Z5796 u107 107) u112 112),Z1317,Z1317⟩,⟨(R u46 Z2456 46),(R Z7596 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3563⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5362,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R u126 Z1544 126),Z6741,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2719,Z3832⟩,⟨⟨(R u65 Z849 65),(R Z5492 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z6907 u28 28),Z1773,Z1773⟩,(R u57 Z2945 57),(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4941 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,Z5701,Z1123,Z1123⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7378,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3382⟩,⟨⟨(R Z462 u42 42),(R Z5201 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1366 u28 28),(R Z5822 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2548 121),Z7717,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩,⟨⟨Z663,Z5391,Z663,Z663⟩,⟨(R u93 Z1592 93),Z6795,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2769 u125 125),Z3883⟩,⟨⟨Z897,(R (R Z5599 u102 102) u107 107),Z897,Z897⟩,⟨(R u52 Z1828 52),(R Z6961 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z3030 57),(R Z4792 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4984 u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R Z5726 u102 102),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7452 u28 28),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3441⟩,⟨⟨Z503,(R Z5264 u102 102),Z503,Z503⟩,⟨(R u84 Z1425 84),(R Z5843 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7767 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3665⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5411,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1658,Z6851,Z1658,Z1658⟩,Z2836,(R Z4287 u112 112)⟩,⟨⟨(R Z940 u20 20),Z5629,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z7061,Z1871,Z1871⟩,(R u126 Z3201 126),(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4874 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5659 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),Z7164,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z316 7),(R Z5011 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5747 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7549,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3519⟩,⟨⟨(R u108 Z581 108),Z5340,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5868,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u52 Z2669 52),Z3799⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5473 u107 107),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1736 u42 42),Z6892,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2907,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4895,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5688 u112 112),Z1088,Z1088⟩,⟨Z2054,(R Z7256 u28 28),Z2054,Z2054⟩,Z3351⟩,⟨⟨(R u1 Z402 1),(R Z5040 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1336 u122 122),(R (R Z5801 u107 107) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7631,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3569⟩,⟨⟨(R u93 (R u79 Z628 79) 93),(R Z5368 u102 102),(R u93 (R u79 Z628 79) 93),(R u93 (R u79 Z628 79) 93)⟩,⟨Z1558,Z6757,Z1558,Z1558⟩,(R (R Z2741 u54 54) u61 61),Z3858⟩,⟨⟨(R u65 Z856 65),Z5500,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z6920,Z1794,Z1794⟩,(R u121 Z2956 121),Z4736⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5705,Z1127,Z1127⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7413 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3388⟩,⟨⟨(R u106 Z476 106),(R Z5215 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1381,Z5827,Z1381,Z1381⟩,⟨Z2560,(R Z7738 u28 28),Z2560,Z2560⟩,Z3633⟩,⟨⟨Z679,(R Z5397 u112 112),Z679,Z679⟩,⟨Z1614,Z6811,Z1614,Z1614⟩,(R u126 Z2803 126),(R Z4007 u102 102)⟩,⟨⟨(R u84 Z903 84),(R Z5603 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u52 Z1837 52),(R Z6993 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z3045 121),(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4989,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,(R Z5730 u102 102),Z1202,Z1202⟩,⟨Z2295,Z7469,Z2295,Z2295⟩,Z3447⟩,⟨⟨(R Z519 u15 15),(R Z5277 u107 107),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1429 84),(R Z5847 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u52 Z2623 52),Z7781,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3690⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5432 u102 102),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1672 1),Z6857,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2850,Z4339⟩,⟨⟨(R u84 Z945 84),(R Z5635 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1914,Z7075,Z1914,Z1914⟩,Z3211,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5672 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z7197,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R Z5026 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5752 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2407,(R Z7578 u28 28),Z2407,Z2407⟩,Z3527⟩,⟨⟨(R u108 Z587 108),Z5349,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6713,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u52 Z2677 52),Z3806⟩,⟨⟨(R u1 Z821 1),Z5482,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u106 Z1746 106),Z6896,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2924,(R Z4621 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4901,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5692 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z7278,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z3357⟩,⟨⟨(R u65 Z422 65),Z5048,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u122 122),(R Z5811 u107 107),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2518 57),(R Z7647 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩,⟨⟨(R u93 (R u79 Z637 79) 93),(R Z5372 u102 102),(R u93 (R u79 Z637 79) 93),(R u93 (R u79 Z637 79) 93)⟩,⟨(R (R Z1574 u15 15) u29 29),Z6772,(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,Z2749,Z3863⟩,⟨⟨Z882,Z5507,Z882,Z882⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6926,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u121 Z2963 121),Z4746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5718 u102 102) u107 107) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7437,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3422⟩,⟨⟨(R u106 Z481 106),(R Z5251 u112 112),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1390,Z5835,Z1390,Z1390⟩,⟨Z2592,(R Z7745 u28 28),Z2592,Z2592⟩,Z3644⟩,⟨⟨(R Z700 u110 110),(R Z5401 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2816 126),Z4099⟩,⟨⟨Z907,(R Z5607 u102 102),Z907,Z907⟩,⟨(R u108 Z1849 108),Z7006,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z3057 121),Z4812⟩⟩,⟨⟨⟨Z247,(R Z4995 u112 112),Z247,Z247⟩,⟨(R u84 Z1219 84),(R (R Z5734 u102 102) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2321 u61 61),(R Z7491 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3471⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5287,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R u84 Z1435 84),(R Z5851 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2652,Z7803,Z2652,Z2652⟩,Z3716⟩,⟨⟨Z770,(R Z5447 u112 112),Z770,Z770⟩,⟨(R u65 Z1694 65),Z6866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2862,(R Z4443 u112 112)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5641,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1922 u69 69) u102 102),Z7102,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4852 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4884 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1054 93),(R Z5677 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),(R Z7217 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3325⟩,⟨⟨(R u7 Z341 7),Z5031,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5792 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2418,(R Z7590 u28 28),Z2418,Z2418⟩,Z3545⟩,⟨⟨(R u108 Z591 108),Z5357,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6723,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u52 (R Z2688 u20 20) 52),Z3826⟩,⟨⟨(R u65 Z840 65),Z5486,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),Z6902,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R Z2929 u116 116),Z4641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4925,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5697,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z7322 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨Z436,Z5054,Z436,Z436⟩,⟨(R Z1362 u28 28),(R Z5818 u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7696 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨Z653,(R Z5385 u107 107),Z653,Z653⟩,⟨(R u79 Z1585 79),Z6786,(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2761,Z3875⟩,⟨⟨(R u84 Z891 84),(R Z5591 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1821 52),Z6941,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z3020 57),(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4979,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5722 u102 102) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),(R Z7446 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3428⟩,⟨⟨(R u106 Z485 106),(R Z5260 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1421,(R Z5839 u112 112),Z1421,Z1421⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7753 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3651⟩,⟨⟨(R Z704 u110 110),Z5406,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1654,(R Z6843 u28 28),Z1654,Z1654⟩,Z2827,(R Z4211 u102 102)⟩,⟨⟨Z917,(R Z5621 u107 107),Z917,Z917⟩,⟨Z1857,(R Z7043 u28 28),Z1857,Z1857⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4832⟩⟩,⟨⟨⟨Z290,Z5000,Z290,Z290⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5738 u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7507,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3495⟩,⟨⟨Z551,(R Z5297 u112 112),Z551,Z551⟩,⟨(R u84 Z1440 84),Z5856,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2659,Z7824,Z2659,Z2659⟩,Z3754⟩,⟨⟨Z777,Z5453,Z777,Z777⟩,⟨(R u65 Z1701 65),Z6884,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2876 u87 87) u103 103),Z4491⟩,⟨⟨(R u84 Z1001 84),Z5646,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,(R Z7129 u28 28),Z1928,Z1928⟩,(R Z3259 u125 125),(R Z4856 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4870 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),(R (R Z5656 u102 102) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,Z7147,Z1937,Z1937⟩,(R u126 Z3292 126)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5007 u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 Z1265 121),(R Z5744 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7526 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5321,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1485 93),Z5864,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2664 u116 116),Z3780⟩,⟨⟨(R u79 Z787 79),(R Z5460 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1724,Z6889,Z1724,Z1724⟩,Z2888,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4891,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,Z5685,Z1077,Z1077⟩,⟨Z2047,(R Z7250 u28 28),Z2047,Z2047⟩,Z3337⟩,⟨⟨(R u1 Z389 1),(R Z5037 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R (R Z5797 u107 107) u112 112),Z1322,Z1322⟩,⟨(R u46 Z2458 46),Z7598,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3564⟩,⟨⟨(R Z621 u15 15),(R Z5365 u102 102),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1545 126),Z6743,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2731,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5493 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6909,Z1787,Z1787⟩,(R u57 Z2947 57),(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4943 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5702,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7399,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3384⟩,⟨⟨(R u106 Z470 106),Z5206,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1368,Z5823,Z1368,Z1368⟩,⟨(R u121 Z2550 121),Z7724,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3619⟩,⟨⟨(R u46 Z665 46),Z5392,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6799,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R Z2770 u125 125),Z3884⟩,⟨⟨Z899,(R Z5600 u102 102),Z899,Z899⟩,⟨(R u52 Z1830 52),Z6975,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 Z3031 57),Z4793⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4985,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1184,(R Z5727 u102 102),Z1184,Z1184⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7461,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3443⟩,⟨⟨Z509,(R Z5265 u102 102),Z509,Z509⟩,⟨Z1426,(R Z5844 u112 112),Z1426,Z1426⟩,⟨Z2613,Z7773,Z2613,Z2613⟩,Z3668⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5415,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1659,Z6853,Z1659,Z1659⟩,Z2839,Z4319⟩,⟨⟨(R Z941 u20 20),Z5630,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,Z7063,Z1879,Z1879⟩,(R u126 Z3203 126),(R Z4842 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4875 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5660 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1986 7),Z7166,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5021 u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5748 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2401,Z7554,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u108 Z582 108),(R Z5345 u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5869,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u52 Z2671 52),Z3800⟩,⟨⟨Z811,(R (R Z5474 u107 107) u112 112),Z811,Z811⟩,⟨(R Z1738 u42 42),Z6893,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2912,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4896,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5689 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,Z7266,Z2055,Z2055⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R Z5041 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u122 122),(R Z5802 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2507,Z7635,Z2507,Z2507⟩,Z3570⟩,⟨⟨(R u93 Z631 93),(R Z5369 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1560,Z6759,Z1560,Z1560⟩,(R (R Z2743 u54 54) u61 61),Z3859⟩,⟨⟨Z859,Z5501,Z859,Z859⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6922 u28 28),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u121 Z2957 121),(R Z4742 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4950,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5706,Z1128,Z1128⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7416,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3412⟩,⟨⟨Z478,(R Z5236 u102 102),Z478,Z478⟩,⟨Z1384,Z5829,Z1384,Z1384⟩,⟨(R u52 Z2564 52),(R Z7741 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3635⟩,⟨⟨Z680,(R Z5398 u112 112),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6815,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2807 126),(R Z4023 u112 112)⟩,⟨⟨(R u84 Z904 84),(R Z5604 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1840 u44 44),(R Z6995 u28 28),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u121 Z3046 121),(R Z4806 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4990,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5731 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2296 46),Z7473,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3449⟩,⟨⟨(R u79 Z520 79),(R (R Z5278 u107 107) u112 112),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u84 Z1431 84),(R Z5848 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2626,Z7788,Z2626,Z2626⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5437,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u1 Z1675 1),Z6858,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2852,(R Z4343 u112 112)⟩,⟨⟨(R u84 Z947 84),(R Z5636 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z7077,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,Z3231,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),(R (R Z5673 u107 107) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z7203,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R Z5028 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5789 u107 107) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2412,Z7587,Z2412,Z2412⟩,Z3528⟩,⟨⟨(R u108 Z588 108),(R Z5352 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6717,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u52 Z2678 52),Z3823⟩,⟨⟨(R u1 Z823 1),Z5483,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1752 106),Z6898,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2925 u116 116),(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4902,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z5693,Z1103,Z1103⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),(R Z7297 u28 28),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112)⟩,Z3359⟩,⟨⟨(R u65 Z424 65),Z5049,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5815 u107 107),Z1341,Z1341⟩,⟨(R u57 Z2524 57),Z7668,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3577⟩,⟨⟨(R u93 (R u79 Z641 79) 93),(R Z5382 u107 107),(R u93 (R u79 Z641 79) 93),(R u93 (R u79 Z641 79) 93)⟩,⟨(R u93 Z1580 93),Z6774,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2755,Z3864⟩,⟨⟨Z884,(R Z5587 u102 102),Z884,Z884⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6936 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4959 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,Z7439,Z2202,Z2202⟩,Z3424⟩,⟨⟨(R u106 Z482 106),Z5256,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1391,Z5836,Z1391,Z1391⟩,⟨Z2593,(R Z7747 u28 28),Z2593,Z2593⟩,Z3645⟩,⟨⟨(R Z701 u110 110),(R Z5402 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1634,(R Z6839 u28 28),Z1634,Z1634⟩,(R Z2821 u102 102),Z4195⟩,⟨⟨Z909,(R Z5617 u107 107),Z909,Z909⟩,⟨Z1851,Z7013,Z1851,Z1851⟩,(R u121 Z3059 121),Z4826⟩⟩,⟨⟨⟨Z268,Z4996,Z268,Z268⟩,⟨(R u84 Z1221 84),(R (R Z5735 u102 102) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,Z7503,Z2332,Z2332⟩,Z3472⟩,⟨⟨Z546,Z5289,Z546,Z546⟩,⟨Z1436,(R Z5852 u112 112),Z1436,Z1436⟩,⟨Z2655,Z7809,Z2655,Z2655⟩,Z3719⟩,⟨⟨Z771,Z5448,Z771,Z771⟩,⟨(R u65 Z1695 65),Z6868,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2872 u103 103),Z4447⟩,⟨⟨(R u84 Z997 84),Z5642,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7113,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R (R Z3235 u61 61) u64 64),(R Z4853 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4886 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1058 93),(R Z5679 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2030,Z7227,Z2030,Z2030⟩,Z3326⟩,⟨⟨(R u7 Z342 7),Z5033,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5793 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2425 u15 15),(R Z7591 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3546⟩,⟨⟨(R u108 Z592 108),Z5358,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 Z1539 126),Z6725,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u52 (R Z2689 u20 20) 52),Z3827⟩,⟨⟨(R u65 Z843 65),(R Z5488 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),Z6903,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2930 u116 116),(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4926 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5698,Z1112,Z1112⟩,⟨(R u57 Z2097 57),Z7337,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3376⟩,⟨⟨Z440,Z5056,Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5819 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),Z7702,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨Z654,(R Z5388 u107 107),Z654,Z654⟩,⟨Z1586,Z6788,Z1586,Z1586⟩,Z2764,Z3880⟩,⟨⟨(R u84 Z892 84),Z5593,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z6943,Z1822,Z1822⟩,(R u57 Z3021 57),(R Z4777 u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4980 u102 102),Z163,Z163⟩,⟨(R u7 Z1146 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),(R Z7447 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3430⟩,⟨⟨(R u106 Z486 106),(R (R Z5261 u102 102) u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1422 84),(R Z5840 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7754 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3656⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5407,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1655,(R Z6845 u28 28),Z1655,Z1655⟩,Z2828,(R Z4227 u112 112)⟩,⟨⟨Z932,(R Z5625 u112 112),Z932,Z932⟩,⟨(R u108 Z1859 108),Z7048,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u108 Z3107 108),Z4833⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5001,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1235,(R Z5739 u102 102),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),Z7514,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3498⟩,⟨⟨Z557,Z5301,Z557,Z557⟩,⟨Z1443,Z5858,Z1443,Z1443⟩,⟨(R Z2660 u116 116),Z7831,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3756⟩,⟨⟨Z778,(R Z5456 u102 102),Z778,Z778⟩,⟨(R u65 Z1703 65),Z6885,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2877 u87 87) u103 103),(R (R Z4519 u102 102) u107 107)⟩,⟨⟨(R u84 Z1002 84),Z5650,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1929 46),(R Z7130 u28 28),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R Z3260 u125 125),(R Z4857 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4871 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),(R Z5657 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u46 Z1939 46),Z7153,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z305 7),(R Z5009 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5745 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7528 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3506⟩,⟨⟨(R u108 Z576 108),Z5322,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u93 Z1487 93),Z5866,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u52 Z2667 52),Z3783⟩,⟨⟨(R u79 Z790 79),(R Z5461 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1734 u42 42),Z6890,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u52 Z2897 52),(R Z4539 u102 102)⟩⟩,⟨⟨⟨Z35,Z4892,Z35,Z35⟩,⟨Z1079,Z5686,Z1079,Z1079⟩,⟨Z2052,(R Z7252 u28 28),Z2052,Z2052⟩,Z3339⟩,⟨⟨(R u1 Z392 1),(R Z5038 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R (R Z5799 u107 107) u112 112),Z1326,Z1326⟩,⟨Z2463,Z7615,Z2463,Z2463⟩,Z3566⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z5366 u102 102) u112 112),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R u126 Z1546 126),Z6745,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2735,Z3835⟩,⟨⟨(R u65 Z853 65),Z5497,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6911,Z1788,Z1788⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4671 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4945 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z5703,Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z7404,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨Z472,(R Z5211 u102 102),Z472,Z472⟩,⟨Z1370,Z5825,Z1370,Z1370⟩,⟨(R u121 Z2551 121),(R Z7733 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨(R u46 Z667 46),Z5394,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u79 Z1598 79),Z6803,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R Z2771 u125 125),Z3885⟩,⟨⟨(R u84 Z901 84),(R (R Z5601 u102 102) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z6982 u28 28),Z1831,Z1831⟩,(R u57 Z3032 57),Z4794⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4986,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1196,(R Z5728 u102 102),Z1196,Z1196⟩,⟨(R u108 Z2288 108),Z7463,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3445⟩,⟨⟨(R Z514 u15 15),(R Z5266 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1427,(R Z5845 u112 112),Z1427,Z1427⟩,⟨(R u52 Z2619 52),Z7777,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3670⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5416,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1663 1),Z6855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2842,(R Z4327 u102 102)⟩,⟨⟨(R Z942 u20 20),(R Z5632 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R Z7072 u28 28),Z1893,Z1893⟩,(R u126 Z3208 126),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4876 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5661 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7176,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u7 Z335 7),(R (R Z5022 u107 107) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5750 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z7558,Z2402,Z2402⟩,Z3522⟩,⟨⟨Z583,Z5346,Z583,Z583⟩,⟨(R (R u93 Z1497 93) u125 125),Z5871,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u52 Z2672 52),Z3801⟩,⟨⟨(R u1 Z814 1),(R Z5480 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),Z6894,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2914,(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4897,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5690 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z7267,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),Z5042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1338 u122 122),(R Z5806 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2509 57),Z7636,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨Z632,(R Z5370 u102 102),Z632,Z632⟩,⟨Z1562,Z6761,Z1562,Z1562⟩,(R (R Z2744 u54 54) u61 61),Z3860⟩,⟨⟨Z864,Z5502,Z864,Z864⟩,⟨(R (R Z1814 u67 67) u103 103),Z6924,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2961 121),(R Z4744 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4951,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5707,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2171 106),Z7418,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3413⟩,⟨⟨(R u106 Z479 106),(R Z5240 u112 112),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1388,Z5831,Z1388,Z1388⟩,⟨(R u52 Z2576 52),(R Z7742 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3641⟩,⟨⟨Z683,(R Z5399 u112 112),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6817,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2809 126),(R Z4079 u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z5605 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1845,(R Z6996 u28 28),Z1845,Z1845⟩,(R u121 Z3048 121),Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4991 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z5732 u102 102) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2297 46),Z7474,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3469⟩,⟨⟨Z522,(R Z5285 u112 112),Z522,Z522⟩,⟨Z1433,(R Z5849 u112 112),Z1433,Z1433⟩,⟨Z2629,Z7795,Z2629,Z2629⟩,Z3692⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5442,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1689 65),Z6860,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2853,(R Z4427 u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z5637 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z7090,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4850 u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5674 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z7204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321⟩,⟨⟨(R u7 Z339 7),(R Z5029 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R Z5790 u107 107),Z1288,Z1288⟩,⟨Z2413,(R Z7588 u28 28),Z2413,Z2413⟩,Z3530⟩,⟨⟨Z589,(R Z5354 u107 107),Z589,Z589⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6719,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u52 Z2680 52),Z3824⟩,⟨⟨(R u1 Z825 1),Z5484,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1753 106),Z6900,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2926 u116 116),Z4625⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4903,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z5695,Z1105,Z1105⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z7299,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),Z5050,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R Z5816 u107 107),Z1353,Z1353⟩,⟨(R u121 Z2535 121),Z7679,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3579⟩,⟨⟨(R u93 Z644 93),(R (R Z5383 u107 107) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6783 u28 28),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,Z2757,Z3866⟩,⟨⟨(R Z887 u20 20),(R Z5589 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,Z6938,Z1818,Z1818⟩,Z3018,Z4750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5720 u102 102) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z7444 u28 28),Z2207,Z2207⟩,Z3425⟩,⟨⟨Z483,Z5257,Z483,Z483⟩,⟨Z1392,Z5837,Z1392,Z1392⟩,⟨Z2596,(R Z7749 u28 28),Z2596,Z2596⟩,Z3647⟩,⟨⟨(R Z702 u110 110),Z5403,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1642,(R Z6840 u28 28),Z1642,Z1642⟩,Z2825,Z4203⟩,⟨⟨Z910,(R (R Z5618 u107 107) u112 112),Z910,Z910⟩,⟨(R u108 Z1853 108),Z7017,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3069 u107 107),(R Z4829 u107 107)⟩⟩,⟨⟨⟨Z269,Z4997,Z269,Z269⟩,⟨Z1223,(R (R Z5736 u102 102) u112 112),Z1223,Z1223⟩,⟨Z2336,Z7504,Z2336,Z2336⟩,Z3489⟩,⟨⟨Z547,Z5290,Z547,Z547⟩,⟨(R u84 Z1437 84),Z5854,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2657,Z7818,Z2657,Z2657⟩,Z3722⟩,⟨⟨Z774,Z5449,Z774,Z774⟩,⟨(R u65 Z1698 65),Z6869,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2874 u87 87) u103 103),(R Z4471 u102 102)⟩,⟨⟨(R u84 Z998 84),Z5644,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,Z7123,Z1925,Z1925⟩,(R Z3237 u61 61),(R Z4854 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4887 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1067 93),(R Z5680 u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2041,Z7233,Z2041,Z2041⟩,Z3327⟩,⟨⟨(R u7 Z343 7),Z5034,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5794 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u79 Z2443 79),(R Z7592 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3547⟩,⟨⟨Z593,Z5360,Z593,Z593⟩,⟨(R u126 Z1541 126),Z6726,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u52 (R Z2690 u20 20) 52),Z3829⟩,⟨⟨(R u65 Z845 65),(R Z5489 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6905,Z1765,Z1765⟩,(R u57 Z2939 57),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4930 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z5699,Z1113,Z1113⟩,⟨(R u57 Z2099 57),(R Z7357 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3378⟩,⟨⟨Z443,(R Z5197 u102 102),Z443,Z443⟩,⟨(R Z1364 u28 28),(R Z5820 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2544 121),Z7709,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨(R u46 Z656 46),(R Z5389 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u79 Z1589 79),Z6790,(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R Z2766 u125 125),Z3881⟩,⟨⟨(R u84 Z894 84),Z5596,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1824 52),Z6952,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z3022 57),Z4787⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4982 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R (R Z5724 u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2214 u44 44),(R Z7448 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3433⟩,⟨⟨Z487,(R Z5262 u102 102),Z487,Z487⟩,⟨Z1423,(R Z5841 u112 112),Z1423,Z1423⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7760 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3661⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5409,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1656,(R Z6847 u28 28),Z1656,Z1656⟩,Z2830,Z4263⟩,⟨⟨Z935,Z5626,Z935,Z935⟩,⟨(R u108 Z1862 108),(R Z7058 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u108 Z3116 108),Z4835⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5004 u102 102),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1239 57),(R Z5740 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7515,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5310,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1475 93),Z5860,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2661 u116 116),Z7834,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3762⟩,⟨⟨(R Z779 u15 15),(R (R Z5457 u102 102) u112 112),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1704 65),Z6886,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2878,(R Z4523 u102 102)⟩,⟨⟨(R u84 Z1004 84),Z5651,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z7132 u28 28),Z1931,Z1931⟩,(R Z3261 u125 125),(R Z4858 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4873 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5658 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1981 7),Z7158,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z306 7),(R Z5010 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1270 121),(R Z5746 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7543,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3517⟩,⟨⟨(R u108 Z579 108),Z5325,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u93 Z1490 93),Z5867,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u52 Z2668 52),Z3793⟩,⟨⟨Z796,(R Z5462 u102 102),Z796,Z796⟩,⟨Z1735,(R Z6891 u28 28),Z1735,Z1735⟩,(R (R Z2902 u54 54) u64 64),(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4893,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5687 u112 112),Z1082,Z1082⟩,⟨Z2053,(R Z7254 u28 28),Z2053,Z2053⟩,Z3341⟩,⟨⟨(R u1 Z398 1),(R Z5039 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R Z5800 u107 107) u112 112),Z1328,Z1328⟩,⟨(R u46 Z2469 46),Z7624,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3568⟩,⟨⟨(R u79 Z626 79),(R Z5367 u102 102),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1553,(R Z6754 u28 28),Z1553,Z1553⟩,(R (R Z2740 u54 54) u61 61),Z3854⟩,⟨⟨(R u65 Z854 65),Z5498,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6912,Z1790,Z1790⟩,(R u121 Z2955 121),Z4734⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4946,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5704,Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z7406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u106 Z473 106),Z5214,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨Z2556,(R Z7736 u28 28),Z2556,Z2556⟩,Z3632⟩,⟨⟨(R u46 Z670 46),Z5396,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1606,(R Z6808 u28 28),Z1606,Z1606⟩,(R u126 Z2800 126),Z3886⟩,⟨⟨(R u84 Z902 84),(R Z5602 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1834 52),Z6985,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z3034 57),Z4797⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4988,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1197,(R Z5729 u102 102),Z1197,Z1197⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z7468,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3446⟩,⟨⟨(R Z515 u15 15),(R Z5267 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1428 84),(R Z5846 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u52 Z2620 52),Z7779,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5431,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1666 1),Z6856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2848,(R Z4335 u107 107)⟩,⟨⟨Z943,(R Z5634 u112 112),Z943,Z943⟩,⟨Z1894,Z7074,Z1894,Z1894⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5662 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z7192 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317⟩,⟨⟨(R u7 Z336 7),(R Z5023 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5751 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R Z7568 u28 28),Z2404,Z2404⟩,Z3524⟩,⟨⟨(R u108 Z585 108),Z5347,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5872,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u52 Z2674 52),Z3803⟩,⟨⟨(R u1 Z817 1),(R Z5481 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z6895,Z1741,Z1741⟩,Z2920,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4899,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5691 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z7273,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,Z3355⟩,⟨⟨(R u65 Z421 65),Z5044,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u122 122),(R Z5810 u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2512 57),Z7638,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3574⟩,⟨⟨(R u93 Z635 93),(R Z5371 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1571,Z6771,Z1571,Z1571⟩,Z2748,Z3861⟩,⟨⟨Z873,Z5506,Z873,Z873⟩,⟨(R (R Z1815 u67 67) u107 107),Z6925,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2962 121),Z4745⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7427,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3415⟩,⟨⟨Z480,(R Z5247 u102 102),Z480,Z480⟩,⟨Z1389,Z5833,Z1389,Z1389⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7743 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩,⟨⟨Z689,(R Z5400 u112 112),Z689,Z689⟩,⟨(R (R Z1631 u28 28) u64 64),Z6818,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u126 Z2813 126),(R Z4095 u112 112)⟩,⟨⟨(R u84 Z906 84),(R Z5606 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1846 108),(R Z6998 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z3055 121),Z4808⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4994,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5733 u102 102) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,Z7489,Z2310,Z2310⟩,Z3470⟩,⟨⟨(R u79 Z525 79),Z5286,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u84 Z1434 84),(R Z5850 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2632,Z7798,Z2632,Z2632⟩,Z3696⟩,⟨⟨Z758,(R Z5443 u102 102),Z758,Z758⟩,⟨(R u65 Z1692 65),Z6864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2856,Z4439⟩,⟨⟨Z958,Z5638,Z958,Z958⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R Z7097 u28 28),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,(R (R Z3233 u61 61) u64 64),(R Z4851 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4883 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),(R Z5675 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),(R Z7205 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322⟩,⟨⟨(R u7 Z340 7),Z5030,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5791 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2415,(R Z7589 u28 28),Z2415,Z2415⟩,Z3531⟩,⟨⟨(R u108 Z590 108),(R Z5356 u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6720,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u52 Z2683 52),Z3825⟩,⟨⟨(R u1 Z827 1),Z5485,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,Z6901,Z1754,Z1754⟩,(R Z2927 u116 116),Z4627⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4924,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,Z5696,Z1106,Z1106⟩,⟨Z2083,Z7300,Z2083,Z2083⟩,Z3373⟩,⟨⟨(R u65 Z428 65),Z5052,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5817 u112 112),Z1358,Z1358⟩,⟨(R u121 Z2538 121),(R Z7692 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨Z652,(R Z5384 u107 107),Z652,Z652⟩,⟨(R u93 Z1583 93),Z6785,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2758,Z3868⟩,⟨⟨(R Z888 u20 20),Z5590,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,Z6939,Z1819,Z1819⟩,(R u57 Z3019 57),Z4771⟩⟩,⟨⟨⟨Z141,Z4964,Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5721 u102 102) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),(R Z7445 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3427⟩,⟨⟨(R u106 Z484 106),(R (R Z5259 u102 102) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1393,(R Z5838 u112 112),Z1393,Z1393⟩,⟨Z2605,(R Z7751 u28 28),Z2605,Z2605⟩,Z3649⟩,⟨⟨(R Z703 u110 110),Z5405,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1653,(R Z6841 u28 28),Z1653,Z1653⟩,Z2826,(R Z4209 u102 102)⟩,⟨⟨Z915,(R Z5619 u107 107),Z915,Z915⟩,⟨(R u108 Z1855 108),Z7019,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3071,(R Z4831 u112 112)⟩⟩,⟨⟨⟨Z270,Z4999,Z270,Z270⟩,⟨(R u84 Z1226 84),(R (R Z5737 u102 102) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7505,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3491⟩,⟨⟨Z548,(R Z5295 u112 112),Z548,Z548⟩,⟨(R u84 Z1438 84),Z5855,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2658,Z7820,Z2658,Z2658⟩,Z3735⟩,⟨⟨Z775,Z5452,Z775,Z775⟩,⟨(R u65 Z1700 65),Z6875,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2875 u87 87) u103 103),(R Z4487 u112 112)⟩,⟨⟨(R u84 Z999 84),Z5645,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1926 46),(R Z7128 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R Z3258 u125 125),(R Z4855 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4888 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5682,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2042,(R Z7248 u28 28),Z2042,Z2042⟩,Z3333⟩,⟨⟨(R u7 Z344 7),Z5035,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1316,(R Z5795 u107 107),Z1316,Z1316⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7594 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3550⟩,⟨⟨Z599,Z5361,Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z6738 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u52 (R Z2692 u20 20) 52),Z3830⟩,⟨⟨(R u65 Z847 65),(R Z5491 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z6906,Z1767,Z1767⟩,(R u57 Z2941 57),(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4940,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5700,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7372,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3380⟩,⟨⟨Z452,Z5200,Z452,Z452⟩,⟨(R Z1365 u28 28),(R Z5821 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),Z7715,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨Z657,(R Z5390 u112 112),Z657,Z657⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6794,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R Z2767 u125 125),Z3882⟩,⟨⟨Z895,Z5597,Z895,Z895⟩,⟨Z1825,Z6958,Z1825,Z1825⟩,(R u57 Z3029 57),(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4983,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1149 7),(R (R Z5725 u102 102) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7450 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3437⟩,⟨⟨Z493,(R Z5263 u102 102),Z493,Z493⟩,⟨Z1424,(R Z5842 u112 112),Z1424,Z1424⟩,⟨(R Z2611 u122 122),(R Z7762 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5410,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1657,Z6849,Z1657,Z1657⟩,Z2832,(R Z4271 u102 102)⟩,⟨⟨(R Z938 u20 20),Z5627,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1867 u116 116),Z7060,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3119 u116 116) u122 122),Z4837⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5005 u102 102) u112 112),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1244 57),(R Z5741 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7517,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3501⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5315,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u93 Z1479 93),Z5861,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2662 u116 116),Z7847,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3763⟩,⟨⟨(R Z780 u15 15),(R Z5458 u102 102),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z6887,Z1706,Z1706⟩,(R u52 Z2884 52),(R (R Z4527 u102 102) u112 112)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5654 u102 102) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z1933 46),(R Z7134 u28 28),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R Z3263 u125 125),(R Z4868 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25719 ok25719)
