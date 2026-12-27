import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 10625612834976808796176) (lf 981868287690899480) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956063) (lf 8412616123096857378880) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121016393) (lf 6493920521460625080328) (lf 8121016393) (lf 8121016393))) (node (node (lf 10268844169) (lf 1026904286984699928) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 8486403079600620503068) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017710) (lf 666609716973174796) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 1080963973643681803) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1035922479140995116) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1144050653250650196) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640414) (lf 891795194289324054) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261025489527685128) (lf 1026938369496236043) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512780695877238806) (lf 8634058110177997701172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745501) (lf 1103486372243030036) (lf 745501) (lf 745501)) (node (lf 3211559) (lf 891803991993270310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 8855401009271242670104) (lf 15235113123) (lf 15235113123)) (node (lf 17114325167) (lf 8412679173491640680512) (lf 17114325167) (lf 17114325167)) (node (lf 131407546245291) (lf 693629111553441800) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81000833945388945089052676) (lf 85767544340491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 1035913683047972892) (lf 15772016811) (lf 15772016811)) (node (lf 8486430125394151096454) (lf 1026940568519524428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 891789696731185164) (lf 811059) (lf 811059))) (node (node (lf 29138736029701) (lf 109960223162440) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607919) (lf 9150638997438796218412) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586627) (lf 8855491117547673960538) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 1071957876451164182) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 1117018060974129252) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 900819986669961270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459523) (lf 16443179040) (lf 7181459523) (lf 7181459523)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 774704902915325980) (lf 11611185285) (lf 11611185285)) (node (lf 106115624272048) (lf 1053952271081635912) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676909) (lf 7305658325498614562824) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 94563637493771) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 8855473069064303984668) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 1117021358502264908) (lf 13490495625) (lf 13490495625)) (node (lf 2007221) (lf 6124994653782087483412) (lf 2007221) (lf 2007221))) (node (node (lf 810733704834072708) (lf 119852807847947) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405347) (lf 8486367063997741006900) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 9372063008604333998182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 101166210138144) (lf 3244303) (lf 3244303))) (node (node (lf 2214830093) (lf 9371648634557661675544) (lf 2214830093) (lf 2214830093)) (node (lf 136901614280857) (lf 963870381587464246) (lf 136901614280857) (lf 136901614280857)) (node (lf 1099008066820260036) (lf 134702523826218) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3350935))) (node (node (node (lf 1105927) (lf 9060319243) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 7379517370382741323804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8338874188302428700867) (lf 8486484168583169130568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203907735787) (lf 882780300064096264) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731789) (lf 1026919677798285323) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 864785692092792876) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 1117012562409111636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114783959) (lf 6272631656766815633428) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 125351037140999) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 1053941275965358132) (lf 101716973740197) (lf 101716973740197)) (node (lf 1646745) (lf 134699301978120) (lf 1646745) (lf 1646745)) (node (lf 3522841) (lf 828759099465662500) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 819738700165857304) (lf 2080595991) (lf 2080595991)) (node (lf 104465551409306) (lf 8486529194683838267446) (lf 104465551409306) (lf 104465551409306)) (node (lf 127008828350631) (lf 1103512763743715396) (lf 127008828350631) (lf 127008828350631)) (lf 3244363)))) (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1080947480969445400) (lf 2885984291) (lf 2885984291)) (node (lf 12953575607) (lf 963875879145537600) (lf 12953575607) (lf 12953575607)) (node (lf 8121098313) (lf 666607517949919240) (lf 8121098313) (lf 8121098313))) (node (node (lf 1138699) (lf 1143997877296545816) (lf 1138699) (lf 1138699)) (node (lf 101166211170440) (lf 85767544733724) (lf 101166211170440) (lf 101166211170440)) (node (lf 56630687948871) (lf 125351037141068) (lf 56630687948871) (lf 56630687948871)) (node (lf 9372022478413690945710) (lf 6493929530858903093260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 105558217064459) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 1144008871808499756) (lf 62126769446959) (lf 62126769446959)) (node (lf 1974473) (lf 8486529212276024311894) (lf 1974473) (lf 1974473)) (node (lf 17114775790) (lf 6493992586751244533782) (lf 17114775790) (lf 17114775790))) (node (node (lf 10268893333) (lf 1144031962157006934) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 8855464075059188760628) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 1103512760522489876) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 882806693443436586) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 8486529178191163850776) (lf 55528894275619) (lf 55528894275619)) (node (lf 9371810785588483047582) (lf 8634103152771341254720) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407411765419) (lf 792708304429383688) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 702640716170477700) (lf 1026906483658555399) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 1144000075715477532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1117012562409111628) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 981894678989979720) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 7379517383576880857140) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 7453376400973216923670) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 1117024658043895920) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 8633977046484216512566) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 8486276978811053899804) (lf 15369281669) (lf 15369281669)) (node (lf 5033730115) (lf 963880277192114248) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 828755799051681800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302667) (lf 1053936877918584843) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 9372062967922403770396) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979623499) (lf 1144050653250650188) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 7305586274501646270484) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830433718291) (lf 126450682920971) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 900818887158333492) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 9372063014101892137072) (lf 14430134423) (lf 14430134423)) (node (lf 3195157) (lf 101166478606368) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 8412490000317058220056) (lf 103914386186389) (lf 103914386186389)) (node (lf 9150449853405433594008) (lf 1053942375477051446) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1099008066820014244) (lf 134702523875376) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473729))) (node (node (node (lf 581639) (lf 810731504870522904) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 8486322014807327686684) (lf 12282355879) (lf 12282355879)) (node (lf 55531042054213) (lf 8634103157169387765832) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192058063) (lf 5534689831825006821388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 900814488574951468) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 1080989262411497556) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 855785094202769428) (lf 16577650871) (lf 16577650871))) (node (node (lf 6715326495144419672198) (lf 126452897726548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 963869282075836468) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087635) (lf 1103472078054785036) (lf 6376087635) (lf 6376087635)) (node (lf 3277083) (lf 855774095462613028) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 8855256894083166552088) (lf 6375596055) (lf 6375596055)) (node (lf 1548445) (lf 9371972910223507357750) (lf 1548445) (lf 1548445)) (node (lf 135805189808295) (lf 5682227753418909384712) (lf 135805189808295) (lf 135805189808295)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3539301) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 981868287690965016) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372719) (lf 963875879145603136) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925227) (lf 6272568599774962565128) (lf 1925227) (lf 1925227))) (node (node (lf 614411) (lf 819740903148535836) (lf 614411) (lf 614411)) (node (lf 58826892337187) (lf 1035913683047907356) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768226848774) (lf 136347495596108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194349) (lf 7231817308207136849932) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 1026926274868150279) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 8634058105779951190060) (lf 62126769446929) (lf 62126769446929)) (node (lf 131955221397648) (lf 9371981935014948159574) (lf 131955221397648) (lf 131955221397648)) (node (lf 140204243271870) (lf 828753600967917590) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10268876937) (lf 1035947770123173978) (lf 10268876937) (lf 10268876937)) (node (lf 105015642742935) (lf 9150620987438333214772) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 1103473178237517846) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260715) (lf 107764488323140) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 9371972893730832941080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028256) (lf 9150620994035402981440) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071986469458493610) (lf 6125057697579801018376) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 139271) (lf 1080949679992307723) (lf 139271) (lf 139271)) (node (lf 11068262641749675245580) (lf 8486484144393913319452) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 4899512329) (lf 1080989262411497548) (lf 4899512329) (lf 4899512329)) (node (lf 2023635) (lf 7305676342096147333132) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 1080973870792310856) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174817457) (lf 8043600170231632674868) (lf 16174817457) (lf 16174817457)) (node (lf 5704933397) (lf 9150639028225121796196) (lf 5704933397) (lf 5704933397)) (node (lf 3260681) (lf 101165404782618) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 7379400274593406222360) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 963870381587398710) (lf 12416639129) (lf 12416639129)) (node (lf 15772442819) (lf 1103489671851704356) (lf 15772442819) (lf 15772442819)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 7379508363183486566428) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 1053952271081701448) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324271) (lf 855785093397463048) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433735) (lf 98961147199495) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 7896017206044386557996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416439491) (lf 1053959967663112276) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798679) (lf 7305604288900155785236) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 136348502523980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 8855337974269622157364) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 134699301470216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 12348801056) (lf 3211543) (lf 3211543))) (node (node (lf 103364630364308) (lf 810731500911099928) (lf 103364630364308) (lf 103364630364308)) (node (lf 12684976283) (lf 8855401025763917086774) (lf 12684976283) (lf 12684976283)) (node (lf 7449927751) (lf 134703329247300) (lf 7449927751) (lf 7449927751)) (lf 3162439))) (node (node (node (lf 1630343) (lf 83567984181255) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 7379562406379015110684) (lf 11879637157) (lf 11879637157)) (node (lf 125907571876035) (lf 8634112164368642523208) (lf 125907571876035) (lf 125907571876035)) (node (lf 140203773485287) (lf 6124985642184786214924) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187977) (lf 100061195714571) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 9371846803936382615596) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 1080990361923141716) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 1071957876316946452) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026205551422750854) (lf 131950455947348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 1053941275965423668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287405265141786) (lf 1103489670241091596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 855785095410728998) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 8855301930079440338968) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 9150639002936354357302) (lf 12685058221) (lf 12685058221)) (node (lf 1108012517094375590) (lf 6493884492663606050824) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1080947480969510936) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117023) (lf 1053947873035190336) (lf 140200686117023) (lf 140200686117023)) (node (lf 1630363545428901930) (lf 7231799291609604079624) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 85770967285788) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 1144000075715411996) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 1035945568885194828) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507124990128) (lf 765688905285763084) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004465171) (lf 1144019866924613639) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 9150612001129799385178) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1053967664244621323) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9372026952319524274228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 1103512760656707606) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 7305793463174249873470) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 9150666008041444212760) (lf 15369281699) (lf 15369281699)) (node (lf 106115557171377) (lf 963880277192048712) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726117) (lf 7231862342004387381256) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 1144000075715018763) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 8634103132980131954716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512009) (lf 1080990361923141708) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 5637767179) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 7379562419573154644020) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 9372063007504822370404) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 882806692369694746) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 8412417942723020161048) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288703129) (lf 1053942375476985910) (lf 106115288703129) (lf 106115288703129)) (node (lf 6778806309) (lf 1103489671985922086) (lf 6778806309) (lf 6778806309)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 8486313007608072929308) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 8412679177889687191624) (lf 14161600707) (lf 14161600707)) (node (lf 110620845065368920025317422) (lf 1071957875511640072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 963869285364187188) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 819749695819005996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981897982089117834) (lf 1026940568519524436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 792714901499150356) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615582834835) (lf 117653516222471) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 963869282075770932) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040023) (lf 134702523547656) (lf 2040023) (lf 2040023)) (node (lf 3326231) (lf 828753601907441700) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 8486313005409049673752) (lf 2214846491) (lf 2214846491)) (node (lf 104466222563498) (lf 8634058111277509328950) (lf 104466222563498) (lf 104466222563498)) (node (lf 56631493189671) (lf 1103489673596534846) (lf 56631493189671) (lf 56631493189671)) (lf 3293511))) (node (node (node (lf 79791760533807327459983364) (lf 83571944095768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 8412580074508629049372) (lf 11879637129) (lf 11879637129)) (node (lf 1026930679425286276) (lf 8855491107652069310536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773485231) (lf 7010429357724455305228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 1026920779659116598) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1035922479140929580) (lf 11745452199) (lf 11745452199)) (node (lf 1695943) (lf 1117021358502264916) (lf 1695943) (lf 1695943)) (node (lf 1941693) (lf 747680004065984534) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 139647037456468) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 8412679166894570913844) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 1103472078591655956) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 101166210596902) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732825) (lf 8855337958876459368472) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211759) (lf 900825483691229248) (lf 35738356211759) (lf 35738356211759)) (node (lf 8121016421) (lf 5682263782215928414216) (lf 8121016421) (lf 8121016421)) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 10625612834976808763408) (lf 1026904284635693080) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823216672815) (lf 8633977051981774651456) (lf 69823216672815) (lf 69823216672815)) (node (lf 8121098341) (lf 828743704423596040) (lf 8121098341) (lf 8121098341))) (node (node (lf 13490069641) (lf 1035911486239457304) (lf 13490069641) (lf 13490069641)) (node (lf 12416589961) (lf 8855337961075482624028) (lf 12416589961) (lf 12416589961)) (node (lf 47834058006599) (lf 9372062992111659581512) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855513644349823500462) (lf 8781316788803793485836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 1116992772206690358) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1053936877918912556) (lf 16040583343) (lf 16040583343)) (node (lf 1695945) (lf 8412697199984778100822) (lf 1695945) (lf 1695945)) (node (lf 1720444884563640382) (lf 1071939182068498454) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261025489527668744) (lf 1035945568885194759) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11437512784544503480342) (lf 8855419039062914973748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 696397) (lf 1103489670777962516) (lf 696397) (lf 696397)) (node (lf 3227943) (lf 8781559997477323096102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3539307) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8412697165899917639704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325151) (lf 8412697187890150195264) (lf 17114325151) (lf 17114325151)) (node (lf 130307900137643) (lf 828747002958528520) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95118293082253) (lf 85771235786780) (lf 95118293082253) (lf 95118293082253)) (node (lf 15771984035) (lf 1053928081825890332) (lf 15771984035) (lf 15771984035)) (node (lf 8486466154191170060422) (lf 1035947767908483148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 679987) (lf 6272631652368769122316) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 109956800512011) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 9150666019036560490540) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 9150666044325327929434) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 7305766419586253045782) (lf 3482023) (lf 3482023))) (node (node (lf 10671595675) (lf 1144039658134208523) (lf 10671595675) (lf 10671595675)) (node (lf 106115288719541) (lf 8043681236124437119030) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504023779) (lf 134703328296992) (lf 15504023779) (lf 15504023779)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 774704903452196892) (lf 15369347237) (lf 15369347237)) (node (lf 106115490054320) (lf 1080973869248512072) (lf 106115490054320) (lf 106115490054320)) (node (lf 1080994218402152620) (lf 747672311242735624) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1302673) (lf 981879282806915079) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 9150620974244193681436) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 1144042956669141068) (lf 1646729) (lf 1646729)) (node (lf 8523817079) (lf 6493929535256949604372) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733705035423876) (lf 125351037075463) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11289650596080848748562) (lf 8855301945472603127860) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12618104422856248672278) (lf 9150666053121420951658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 891803990382395424) (lf 3260687) (lf 3260687))) (node (node (lf 1946329101) (lf 6641602569237720039448) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 981884780365381686) (lf 12953526425) (lf 12953526425)) (node (lf 1099008066820260004) (lf 1103489672254357546) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375425))) (node (node (node (lf 73735) (lf 9060384779) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 819740899189112860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 8855419050058031251528) (lf 1613893) (lf 1613893)) (node (lf 132507192090831) (lf 7453376393276635529224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731785) (lf 1080962874132037643) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8412580083304722071596) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1144034160575987796) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783927) (lf 6493992585651732906004) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985488019) (lf 125353386082388) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740181) (lf 1080962874132234292) (lf 101716973740181) (lf 101716973740181)) (node (lf 2039961) (lf 1103512759717183496) (lf 2039961) (lf 2039961)) (node (lf 3162395) (lf 882806693040783396) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 819738700702728216) (lf 4228112411) (lf 4228112411)) (node (lf 1581245) (lf 8634103147273783115830) (lf 1581245) (lf 1581245)) (node (lf 135805726941383) (lf 1103512763877933126) (lf 135805726941383) (lf 135805726941383)) (lf 3260747)))) (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 1116976278525280280) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 981890277923455040) (lf 12953575599) (lf 12953575599)) (node (lf 1621361844068073572) (lf 675614713043927048) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 101166882275464) (lf 963856087936237596) (lf 101166882275464) (lf 101166882275464)) (node (lf 98530627489893313900199942) (lf 126450682986572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 7305586270103599759372) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 105562176651328) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 8043744281021662281772) (lf 35737416605713) (lf 35737416605713)) (node (lf 1646737) (lf 8855464093750886432854) (lf 1646737) (lf 1646737)) (node (lf 140204243271870) (lf 7010501420816051503126) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10268893321) (lf 1144031961552699403) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 9150611980239078457396) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 1103466581167652886) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 891813892698193962) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 8634103130781108699160) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 8855464081656258527296) (lf 1581121) (lf 1581121)) (node (lf 129207851638955) (lf 101164196823048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 774698310208405636) (lf 1026906483658555403) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 8412679153700431380508) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528773) (lf 1144034160575987788) (lf 4899528773) (lf 4899528773)) (node (lf 2007251) (lf 7305658327697637818380) (lf 2007251) (lf 2007251))) (node (node (lf 86321931657363) (lf 1026930675263766600) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 819754093328646196) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 891795195900248086) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 6346382606463792283672) (lf 14698127515) (lf 14698127515)) (node (lf 12953526455) (lf 8855337975369133785142) (lf 12953526455) (lf 12953526455)) (node (lf 15772475619) (lf 1103475378200330276) (lf 15772475619) (lf 15772475619)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 8633850931400998748188) (lf 99517413499013) (lf 99517413499013)) (node (lf 5033746499) (lf 981894675970031688) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 7305676339897124077576) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 1116987274648551468) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 7379508371979579588652) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 981902372551442516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 8781325800401094754324) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 128649974611979) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 1103458883646619656) (lf 16577650887) (lf 16577650887)) (node (lf 3227925) (lf 104465953177632) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 8855211858086892765208) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819341483) (lf 1080963973643927606) (lf 12819341483) (lf 12819341483)) (node (lf 1892455) (lf 1103489672657010736) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 1122439) (lf 819738704125280280) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 8633895967397272535068) (lf 15503581351) (lf 15503581351)) (node (lf 55531042086981) (lf 8855464086054305038408) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058031) (lf 5682263784414951669772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 100064618446902) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 900814489111822380) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1117018059967332436) (lf 5302214727) (lf 5302214727)) (node (lf 9372063017957162926262) (lf 882806691967041556) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7895918115861830975622) (lf 126450682986507) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 981883680853753908) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087627) (lf 1103475376589717516) (lf 6376087627) (lf 6376087627)) (node (lf 3293467) (lf 891802892481642532) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 864774696439644184) (lf 6375858207) (lf 6375858207)) (node (lf 12953559221) (lf 8855473083357955145782) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365720846534) (lf 630578716770140168) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1026904284635758616) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372703) (lf 981890277923520576) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076604459) (lf 6493929528659879837704) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 819740897712504843) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 1053928081825824796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217821735768159698950) (lf 139646433132620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192107185) (lf 7305604284502109274124) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1026926277485690944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8855419034664868462636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371))) (node (node (lf 12416393365) (lf 1144034161180262490) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322647) (lf 9371981916323250487348) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913288357382577569822) (lf 134702523662358) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 1071964475802632260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 8855473066865280729112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926222913568) (lf 8855491103254022799424) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062978719843958954) (lf 6272631650169745866760) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 385041) (lf 1116978478555529244) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 8855419025868775440412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512069) (lf 1117018059967332428) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 828759097855049740) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 1117002667811340360) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686353) (lf 8412535051706494795828) (lf 16174686353) (lf 16174686353)) (node (lf 5704818709) (lf 9371999957110039068772) (lf 5704818709) (lf 5704818709)) (node (lf 3293449) (lf 882790193923620890) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 702645109854011416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 981884780365316150) (lf 16711622839) (lf 16711622839)) (node (lf 15772442787) (lf 1103490771363348516) (lf 15772442787) (lf 15772442787)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 810733699934355484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 1080973869248577608) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 882806691161735176) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 98961147199499) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 8043591158634331406380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129206509461699) (lf 1080981565829988436) (lf 129206509461699) (lf 129206509461699)) (node (lf 7986798647) (lf 738671705165398036) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 136347495530507) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 9150485879449511854132) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 1103472077786349576) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 130854232637472) (lf 3227927) (lf 3227927))) (node (node (lf 103364630364300) (lf 810731501447970840) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819259563) (lf 9371909859828724056118) (lf 12819259563) (lf 12819259563)) (node (lf 7449927719) (lf 134703463465030) (lf 7449927719) (lf 7449927719)) (lf 3211591))) (node (node (node (lf 1122313) (lf 83571944030232) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 864776895462899740) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 8855473093253559795784) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411994831) (lf 6272559594774731063308) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1450129) (lf 963870384875814966) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 94563637755948) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1117019159478976596) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 7305793440084505690132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1253401) (lf 131948912214027) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1080962874132299828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698561738) (lf 1103490769752735756) (lf 14698561738) (lf 14698561738)) (node (lf 3178785) (lf 882806693175001126) (lf 3178785) (lf 3178785))) (node (node (lf 104464276209814) (lf 900803493458673688) (lf 104464276209814) (lf 104464276209814)) (node (lf 12685058205) (lf 9150666024534118629430) (lf 12685058205) (lf 12685058205)) (node (lf 1108016365720617126) (lf 828739306377019400) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1116976278525345816) (lf 12013854883) (lf 12013854883)) (node (lf 12819292335) (lf 1080969471202066496) (lf 12819292335) (lf 12819292335)) (node (lf 1630361895557480490) (lf 7305586267904576503816) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 85767007469579) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 963856087936303132) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 1080981565829988428) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 792710503452639244) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 109956263641095) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 9150611975841031946284) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 10404098780955983101962) (lf 1080989262411497479) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 864791189114060854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 1103489671180615706) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8781560015069509140550) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 9372062965723380514840) (lf 125905692565667) (lf 125905692565667)) (node (lf 869299194305118384) (lf 981894675969966152) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726061) (lf 738665111987978248) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 810742494416699403) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 8855464061865049227292) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 1117019159478976588) (lf 13490512009) (lf 13490512009)) (node (lf 1108019663920054450) (lf 909828289194442764) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 702645114753925252) (lf 9328820300) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691421747) (lf 864790089602433076) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 9150639029324633423974) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 765702099425329184) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 8486204919017992585240) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 1080963973643862070) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778560549) (lf 1103490771497566246) (lf 6778560549) (lf 6778560549)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 8855247889082935050268) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 8855401035659521736776) (lf 15235342531) (lf 15235342531)) (node (lf 110621361578709332299202606) (lf 7231979435594699227144) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 981883683873701940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8043600165833586163756) (lf 1433647) (lf 1433647)) (node (lf 1053955576127045770) (lf 1035947767908483156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130775) (lf 101165002129428) (lf 16712130775) (lf 16712130775))) (node (node (lf 118207768879251) (lf 117656804573268) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347856916) (lf 981883680853688372) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761433) (lf 1103489669972656136) (lf 1761433) (lf 1761433)) (node (lf 3408153) (lf 7231871364596804927524) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 8855247886883911794712) (lf 2214846487) (lf 2214846487)) (node (lf 104466222563482) (lf 8855419040162426601526) (lf 104466222563482) (lf 104466222563482)) (node (lf 61029808136231) (lf 1103490773510832196) (lf 61029808136231) (lf 61029808136231)) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 83568521052171) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 900805692481929244) (lf 12416508041) (lf 12416508041)) (node (lf 1026930679425286276) (lf 9150639012831959007304) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773452495) (lf 7231790286609372577804) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570207763) (lf 1026920777309929483) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 1116987273641558060) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 1144042956669141076) (lf 1958095) (lf 1958095)) (node (lf 16376496316) (lf 792716001010778134) (lf 16376496316) (lf 16376496316))) (node (node (lf 18143619751945) (lf 139646433132555) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579116744491030) (lf 8855401024664405458996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410617757850) (lf 1103473178103300116) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 35736342700049) (lf 9371846792941266337816) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211743) (lf 900825484228100160) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040457) (lf 666607513789169672) (lf 6913040457) (lf 6913040457)) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1035911484024651800) (lf 1335331) (lf 1335331)) (node (lf 69823216672799) (lf 9371846814931498893376) (lf 69823216672799) (lf 69823216672799)) (node (lf 7584129097) (lf 7231790284410349322248) (lf 7584129097) (lf 7584129097))) (node (node (lf 13490135177) (lf 1080947482513244184) (lf 13490135177) (lf 13490135177)) (node (lf 101166882275492) (lf 9150485866255372320796) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630687899719) (lf 117653516222540) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762365821102) (lf 6051207673089068548108) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013707411) (lf 1144014369970962486) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1080958476085788716) (lf 1450033) (lf 1450033)) (node (lf 16174932169) (lf 8486484176279750525014) (lf 16174932169) (lf 16174932169)) (node (lf 1720444884563509310) (lf 6125057705276382412822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84122774184073) (lf 1035945571099918422) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 9371927873127721943092) (lf 101717107957911) (lf 101717107957911)) (node (lf 696349) (lf 1103490770289606676) (lf 696349) (lf 696349)) (node (lf 3260711) (lf 1071947978162028582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8486484142194890063896) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 8486484164185122619456) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407411962059) (lf 738665108095631368) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 963856091224653852) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1080949679992766492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466157489772093574) (lf 1053962166686400588) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1666396739890462770) (lf 828752500785184780) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 109960491597896) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 9372026973210245202010) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 1080990363466727526) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 8412616117599299239990) (lf 12416639157) (lf 12416639157)) (node (lf 15772459235) (lf 134703462531104) (lf 15772459235) (lf 15772459235)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8043555121041219354652) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 1117002666804346952) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1026915282100977708) (lf 1433745) (lf 1433745)) (node (lf 130304007577765) (lf 9150638988642703196188) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1117024657037197388) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 125353386082380) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9150449850652492824628) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 9372026982006338224234) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 91265773649952) (lf 3293455) (lf 3293455))) (node (node (lf 10477894764999764770828) (lf 774702703892070424) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711688377) (lf 1026920777310175286) (lf 16711688377) (lf 16711688377)) (node (lf 1099004218327990436) (lf 1103490771766001706) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408193))) (node (node (node (lf 188423) (lf 702645113813434392) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 819740899725983772) (lf 11745419427) (lf 11745419427)) (node (lf 46734412161093) (lf 9150566955237920948296) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192090799) (lf 891787499318853640) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473609) (lf 1116991672695062580) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8855301941074556616748) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 1035953265466703956) (lf 5167996941) (lf 5167996941)) (node (lf 16577781975) (lf 828753600833699860) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 125351037141003) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 1116991671688069172) (lf 99517816152213) (lf 99517816152213)) (node (lf 136353804779672) (lf 1103463281961631756) (lf 136353804779672) (lf 136353804779672)) (node (lf 3195163) (lf 891813892295540772) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 8412535036313332006936) (lf 6375596059) (lf 6375596059)) (node (lf 1548469) (lf 8855464076158700388406) (lf 1548469) (lf 1548469)) (node (lf 135805726941351) (lf 5460866824533992112136) (lf 135805726941351) (lf 135805726941351)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 1143997876692156440) (lf 3422871587) (lf 3422871587)) (node (lf 12953575583) (lf 1026926274868248640) (lf 12953575583) (lf 12953575583)) (node (lf 1621357445350457416) (lf 6051207670890045292552) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 221195) (lf 810733703893778460) (lf 221195) (lf 221195)) (node (lf 101166882259080) (lf 981870486714155036) (lf 101166882259080) (lf 101166882259080)) (node (lf 98531217785703672605851654) (lf 128649974677580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210993) (lf 6125012663782550487052) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 105558753935371) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 8412697176895033917484) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174882961) (lf 9371972927815693402198) (lf 16174882961) (lf 16174882961)) (node (lf 17114775742) (lf 7305649325995941199894) (lf 17114775742) (lf 17114775742))) (node (node (lf 12416393367) (lf 1026940568519524359) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 9371972909123995729972) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 134700240994326) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195179) (lf 891817192172601406) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 8855464059666025971736) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 9150611986836148224064) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071986469458690250) (lf 882780298318970888) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 774704907479523466) (lf 1053928081825431563) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 24741897609229) (lf 8855401011470265925660) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 1035953265466703948) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 1026930672914726923) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 819754093865517108) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380672499858) (lf 9371981942711529554020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3211529) (lf 8781541974282720559126) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 6715317487938654404632) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 9371846809433940754486) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 6715425576528734748700) (lf 125906229502117) (lf 125906229502117)) (node (lf 5570650179) (lf 1026930672914825288) (lf 5570650179) (lf 5570650179)) (node (lf 69826438324327) (lf 7231916385199915925512) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 1144008871808172043) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 810742496027377708) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 1026938369496236116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 828747003763834900) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 131950455947340) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499315) (lf 8412616116499787612212) (lf 1499315) (lf 1499315)) (node (lf 14430036119) (lf 1103463281693196296) (lf 14430036119) (lf 14430036119)) (node (lf 3277077) (lf 107764488110112) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 6715425574329711493144) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819341467) (lf 1116992771199762486) (lf 12819341467) (lf 12819341467)) (node (lf 7449927779) (lf 1103512762401538096) (lf 7449927779) (lf 7449927779)) (lf 3547567))) (node (node (node (lf 1237127) (lf 900803497418096664) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 8855256896282189807644) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 9150611991234194735176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203907735759) (lf 666609712812425228) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187981) (lf 100060658843659) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 8043681230626878980140) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1144039658134208596) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 891813891221798932) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 128649974677515) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 1026919677798547508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905995) (lf 1103478675124649996) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326235) (lf 828755801064947750) (lf 3326235) (lf 3326235))) (node (node (lf 10671579287) (lf 864774696976515096) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720846502) (lf 6051162634893771505672) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3228009) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1035911484024717336) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117047) (lf 1026926274868314176) (lf 140200686117047) (lf 140200686117047)) (node (lf 1630363545429098570) (lf 828744803935240200) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 864776894657298443) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1080949679992700956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007083520195) (lf 981902372551442508) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175194289) (lf 8781343810401557757964) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 1080969471201902599) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 9150566939844758159404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 8486529214475047567450) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 1035953265466703879) (lf 12416393353) (lf 12416393353)) (node (lf 135801968320663) (lf 8855491096656953032756) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658223678075989245982) (lf 1103489670912180246) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375405) (lf 108863999950918) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 8855491081263790243864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421873) (lf 9150666030031676768320) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071985919098699946) (lf 6493992579054663139336) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647185) (lf 1116978478823964700) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 9150566931048665137180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13490512069) (lf 1144039658134208588) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 855785093665898508) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 1144024265575612488) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607889) (lf 8855256909476329340980) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531270608053633044) (lf 9150666049822886068324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 891797393312579610) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 702645110390882328) (lf 1286173) (lf 1286173)) (node (lf 136901614297241) (lf 1026920777310109750) (lf 136901614297241) (lf 136901614297241)) (node (lf 8634112179769926238370) (lf 1103512761596231716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 810733700471226396) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 1117002666804412488) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291503) (lf 891813890416492552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 98965106884660) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 9150395803058917769260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314800843) (lf 1117010363385823316) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 747678904554356756) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 139647037456460) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466515) (lf 9371846808334429126708) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1103473177297993736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277079) (lf 891820483057057824) (lf 3277079) (lf 3277079))) (node (node (lf 103364630315148) (lf 7896017195049270280216) (lf 103364630315148) (lf 103364630315148)) (node (lf 12819259547) (lf 8412697182392592056374) (lf 12819259547) (lf 12819259547)) (node (lf 6912794663) (lf 134703731900490) (lf 6912794663) (lf 6912794663)) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 83567984181259) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 864776895999770652) (lf 11208532105) (lf 11208532105)) (node (lf 125357748953282) (lf 9150620998433449492552) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411994799) (lf 6493920523659648335884) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 981884783385329718) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 981879282807177260) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1144040757645852756) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 891794096388620308) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768341) (lf 136348502523988) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 1116991671688134708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698561690) (lf 1103464382010146836) (lf 14698561690) (lf 14698561690)) (node (lf 3211553) (lf 891813892429758502) (lf 3211553) (lf 3211553))) (node (node (lf 35736342749209) (lf 900803493995544600) (lf 35736342749209) (lf 35736342749209)) (node (lf 12684992669) (lf 9372026953419035902006) (lf 12684992669) (lf 12684992669)) (node (lf 9076870067985174806694) (lf 7231754255613330292744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1143997876692221976) (lf 15235080355) (lf 15235080355)) (node (lf 12819292319) (lf 1116998268757901376) (lf 12819292319) (lf 12819292319)) (node (lf 131407546245347) (lf 675614717204676616) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 42334217805837) (lf 85771235721244) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 981870486714220572) (lf 129204227498147) (lf 129204227498147)) (node (lf 127008023109831) (lf 1117010363385823308) (lf 127008023109831) (lf 127008023109831)) (node (lf 974899) (lf 101164465258508) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 109960223096904) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 9150620983040286703660) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 8634112174264247173210) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 1080989263955099748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 864791189650931766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 134701180551200) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 1071965570348073030) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 6641602571436743295004) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115624304824) (lf 1026930672914759752) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175177957) (lf 828753600028393480) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 819749693805658123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 9371972895929856196636) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646789) (lf 1144040757645852748) (lf 1646789) (lf 1646789)) (node (lf 2040053) (lf 7305766414088694906892) (lf 2040053) (lf 2040053))) (node (node (lf 810733705035423890) (lf 119852807847943) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3557187619) (lf 864790090139303988) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907527) (lf 9150666050922397696102) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 792723697592205344) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 8855139800492854706200) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 1116992771199696950) (lf 12416622745) (lf 12416622745)) (node (lf 1603336999258325028) (lf 1103512761730449446) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244351))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 9150395794262824747036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 9371909869724328706120) (lf 14161633475) (lf 14161633475)) (node (lf 110621361574202983892762670) (lf 7305766411889671651336) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187857) (lf 981883680853491723) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173398212746) (lf 1053962166686400596) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712130743) (lf 882786895388737556) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 117653516222475) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 1026919677798481972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430052505) (lf 1103490769484300296) (lf 14430052505) (lf 14430052505)) (node (lf 3424537) (lf 7305658340891777351716) (lf 3424537) (lf 3424537))) (node (node (lf 4228128799) (lf 9150395792063801491480) (lf 4228128799) (lf 4228128799)) (node (lf 104466222497946) (lf 9150566945342316298294) (lf 104466222497946) (lf 104466222497946)) (node (lf 131407143526599) (lf 1103492972534120516) (lf 131407143526599) (lf 131407143526599)) (lf 3162443))) (node (node (node (lf 9740205143287027277830) (lf 963853892201398296) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 900805693018800156) (lf 12416589989) (lf 12416589989)) (node (lf 125357547602052) (lf 9371999941716876279880) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203773452463) (lf 7305577262904345001996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 1035927978913873974) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 981879282807242796) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1117024657037197396) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 101165136347158) (lf 2089087) (lf 2089087))) (node (node (lf 1261025489527685140) (lf 981902375571374166) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512784544503578662) (lf 8412697181293080428596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 745557) (lf 1103478675661520916) (lf 745557) (lf 745557)) (node (lf 3227941) (lf 7305766428382346068006) (lf 3227941) (lf 3227941))) (node (node (lf 87045020344130017658339344) (lf 83568521478168) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823350956087) (lf 7896107289032050409536) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121098343) (lf 6051198663690790535176) (lf 8121098343) (lf 8121098343)) (lf 3211615))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1053925882802569240) (lf 2617548835) (lf 2617548835)) (node (lf 11732417495893667069982) (lf 105558754033728) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8121000009) (lf 7305577260705321746440) (lf 8121000009) (lf 8121000009))) (node (node (lf 7379382255801213173892) (lf 1116976279532273688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 9371846795140289593372) (lf 96768164659336) (lf 96768164659336)) (node (lf 56630687883331) (lf 119852807913548) (lf 56630687883331) (lf 56630687883331)) (node (lf 9372026984762097385646) (lf 6272568601973985820684) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 105562176585792) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 1116987273641623596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1974479) (lf 8855419057754612645974) (lf 1974479) (lf 1974479)) (node (lf 140204310388927) (lf 6272631657866327261206) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715094462613) (lf 1080981567373705302) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 8486529193584326639668) (lf 105015777091751) (lf 105015777091751)) (node (lf 630813) (lf 134700107284500) (lf 630813) (lf 630813)) (node (lf 3309863) (lf 828759099868315690) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 8855419023669752184856) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551833759) (lf 8486529200181396406336) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407411962027) (lf 765686706262507528) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 981870486713761803) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1116978477548601372) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 1080983764853276748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023669) (lf 8781388846397831544844) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122309) (lf 963880280480464968) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686381) (lf 7084369478396991160372) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 8634112179761805312100) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 882787996645490710) (lf 3547567) (lf 3547567))) (node (node (lf 10537361555) (lf 1117019160485757030) (lf 10537361555) (lf 10537361555)) (node (lf 101717107974297) (lf 8486403093894271664182) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789635) (lf 134706147213344) (lf 15369789635) (lf 15369789635)) (lf 3195187))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 8412490002516081475612) (lf 15369412773) (lf 15369412773)) (node (lf 4765294659) (lf 1144024264971223112) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 6494019600652427411464) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1026915279751708683) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 9150666010240467468316) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829040083011) (lf 1144046255204073548) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121147479) (lf 7231799298206673846292) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238247673875) (lf 125351037075467) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482931) (lf 900818886621462580) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 9372063010803357253738) (lf 14430134471) (lf 14430134471)) (node (lf 3326223) (lf 792726996127137824) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 774702704428941336) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 1035927976699134006) (lf 16711622809) (lf 16711622809)) (node (lf 9003074083391570215076) (lf 1103512761998884906) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440961))) (node (node (node (lf 319495) (lf 702645106632753163) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 8412535038512355262492) (lf 15503515811) (lf 15503515811)) (node (lf 55530505183301) (lf 8486529204579442917448) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203907735783) (lf 8781541966586139164680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288604689) (lf 1116991672963498036) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 5167947789) (lf 1053967664244621396) (lf 5167947789) (lf 5167947789)) (node (lf 16577781943) (lf 6494019607249497178132) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 125353654517844) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 1144013269854945332) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 1103464381473275916) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7305766427282834440228) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 8486322012608304431128) (lf 4228112407) (lf 4228112407)) (node (lf 1548461) (lf 9150611981338590085174) (lf 1548461) (lf 1548461)) (node (lf 131407143297191) (lf 5534653800828964536328) (lf 131407143297191) (lf 131407143297191)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 963853888913047576) (lf 6644097059) (lf 6644097059)) (node (lf 17114341567) (lf 1116998268757835840) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843396968520) (lf 6124994647185017716744) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 352267) (lf 810733698323546123) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1026906483658948636) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 131948912214092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 202317723713584) (lf 828747003226963980) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013756563) (lf 963875882433953856) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 8486484153190006341676) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974417) (lf 8855473100950141190230) (lf 1974417) (lf 1974417)) (node (lf 17114710206) (lf 738672808569372694) (lf 17114710206) (lf 17114710206))) (node (node (lf 101715094446217) (lf 1026940568519524363) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 8855473082258443518004) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418591) (lf 1103472078725873686) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244331) (lf 891820490707484740) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 9150611964845915668504) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926223028272) (lf 9371972915721065496640) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071986469458690218) (lf 891787497707929608) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 774704907278172292) (lf 1080949681536499740) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 8412697168098940895260) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 1053967664244621388) (lf 4899528713) (lf 4899528713)) (node (lf 2023651) (lf 7231889365801174908940) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 1035937874518523976) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 7896026217641687826484) (lf 12953460881) (lf 12953460881)) (node (lf 5704933445) (lf 8855491123045232099428) (lf 5704933445) (lf 5704933445)) (node (lf 3227913) (lf 909809594409762838) (lf 3227913) (lf 3227913))) (node (node (lf 14698143899) (lf 7084252369413516525592) (lf 14698143899) (lf 14698143899)) (node (lf 136902151184567) (lf 100061195894838) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 134702523777060) (lf 15504007331) (lf 15504007331)) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 7084360458003596869660) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277955) (lf 1035937872303784008) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324303) (lf 7305703361494888349704) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302663) (lf 900818890580885556) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 810742496564248620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385788735498) (lf 1035945568885194836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800631) (lf 7231817312605183361044) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 131948912148491) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 8486403092794760036404) (lf 12282388643) (lf 12282388643)) (node (lf 16577650839) (lf 1103464381204840456) (lf 16577650839) (lf 16577650839)) (node (lf 3162391) (lf 108863999754272) (lf 3162391) (lf 3162391))) (node (node (lf 86321998758028) (lf 7379508360984463310872) (lf 86321998758028) (lf 86321998758028)) (node (lf 12685041819) (lf 1144014369366638646) (lf 12685041819) (lf 12685041819)) (node (lf 6913024039) (lf 134702926594110) (lf 6913024039) (lf 6913024039)) (lf 3195205))) (node (node (node (lf 1368199) (lf 900803493189845003) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 9150404801462079504412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 9371972920119112007752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203907735727) (lf 6051198665889813790732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 100064618512438) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8412616112101741101100) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1053968763756265556) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 101165002637332) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026205551489900678) (lf 131948912214023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 1035926877187506228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 134702523580428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 828759099599880230) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 8412580072309605793816) (lf 12819095707) (lf 12819095707)) (node (lf 12953559197) (lf 8855491097756464660534) (lf 12953559197) (lf 12953559197)) (node (lf 1071983720075411622) (lf 6272523563778688778248) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1053925882802634776) (lf 15235063971) (lf 15235063971)) (node (lf 140200686117039) (lf 1035933474257272896) (lf 140200686117039) (lf 140200686117039)) (node (lf 1630363545429098538) (lf 7010438362724686807048) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 900805696441352220) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 1116978477548535836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 127007486189767) (lf 1026938369496236108) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177905) (lf 738667307118886924) (lf 16175177905) (lf 16175177905))) (node (node (lf 29138736029715) (lf 1080969473014235200) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124835161333678096) (lf 9371927868729675431980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 8855464095949909688410) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 828755799991205910) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 1035953267681312868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 9150666023434607001652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 1103492969447112726) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 1071965575314260038) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 9150638986443679940632) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 109956800544840) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175177963) (lf 828752500516749320) (lf 16175177963) (lf 16175177963))) (node (node (lf 385031) (lf 1144000076319801372) (lf 385031) (lf 385031)) (node (lf 1351104630041640972) (lf 8486529180390187106332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1646791) (lf 1053968763756265548) (lf 1646791) (lf 1646791)) (node (lf 1859763) (lf 882806691430170636) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 9060384844) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 9150404814656219037748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 9372026978707803340900) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 7895909108658213191704) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 1035927976699068470) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 56628540137507) (lf 8412526031313100505116) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624729795) (lf 1144024264971288648) (lf 13624729795) (lf 13624729795)) (node (lf 110621361578709332567834670) (lf 101164197330952) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1695903) (lf 98961684070411) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 9371756731943835041836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129207314768067) (lf 1144031961552699476) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114800375) (lf 765693303332274196) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279781031942) (lf 139646433067019) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 98961684267060) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 1103475376321282056) (lf 1761481) (lf 1761481)) (node (lf 3293463) (lf 107758448312352) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 8412526029114077249560) (lf 1302559) (lf 1302559)) (node (lf 12819194011) (lf 8486484158687564480566) (lf 12819194011) (lf 12819194011)) (node (lf 61029808365607) (lf 134706147819630) (lf 61029808365607) (lf 61029808365607)) (lf 3260743))) (node (node (node (lf 9739988966106397196292) (lf 83568521052167) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 8043645193033766928412) (lf 12416589991) (lf 12416589991)) (node (lf 109964384813188) (lf 9371981927318366765128) (lf 109964384813188) (lf 109964384813188)) (node (lf 140203773485263) (lf 828743704692031500) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 981884780365135883) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1026915279751970860) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 1080992560946430036) (lf 1695947) (lf 1695947)) (node (lf 2007229) (lf 738672804677025814) (lf 2007229) (lf 2007229))) (node (node (lf 13745439023113) (lf 136347495596043) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 1144013269855010868) (lf 1499191) (lf 1499191)) (node (lf 14698496154) (lf 134700106776596) (lf 14698496154) (lf 14698496154)) (node (lf 3244321) (lf 909828290939273254) (lf 3244321) (lf 3244321))) (node (node (lf 18143888220177) (lf 8412616101106624823320) (lf 18143888220177) (lf 18143888220177)) (node (lf 1564735) (lf 9372062982216054931510) (lf 1564735) (lf 1564735)) (node (lf 7584145509) (lf 7305541231908302716936) (lf 7584145509) (lf 7584145509)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8412679151501408124952) (lf 12013887651) (lf 12013887651)) (node (lf 17114325175) (lf 1144019866924777536) (lf 17114325175) (lf 17114325175)) (node (lf 131407546245323) (lf 8781325793804024987656) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 80999653353768227677749252) (lf 85770967351324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 1026906483659014172) (lf 15772000427) (lf 15772000427)) (node (lf 7896134315035445444742) (lf 1144031961552699468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811091) (lf 882782497342226444) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 109956263641099) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686383) (lf 8855491092258906521644) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 8855473103149164445786) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 101165136855062) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1080989262411497483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651826838) (lf 900819986133090358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024067) (lf 134701314785312) (lf 6913024067) (lf 6913024067)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 7379472334386467536924) (lf 12148121765) (lf 12148121765)) (node (lf 106115624304816) (lf 1035937872303718472) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175177901) (lf 7231871349203642138632) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 94563100622859) (lf 1187979) (lf 1187979)) (node (lf 130303739125925) (lf 8634112140179386712092) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 1080992560946430028) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 7305793435686459179020) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 119855827861580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187603) (lf 8412580087702768582708) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 9372026979807314968678) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 90166262005792) (lf 3211535) (lf 3211535))) (node (node (lf 2214830101) (lf 9150287705672744402968) (lf 2214830101) (lf 2214830101)) (node (lf 16711622837) (lf 1144014369366573110) (lf 16711622837) (lf 16711622837)) (node (lf 130307497435301) (lf 1103478677137915946) (lf 130307497435301) (lf 130307497435301)) (lf 3309887))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 9371756723147742019612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 8412697192288196706376) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090855) (lf 7305793433487435923464) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1140957193) (lf 1026919677798285319) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9371765739143089799212) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173196812426) (lf 1080983764853276756) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17114783975) (lf 891794094777696276) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 119852807913483) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 1035926877187440692) (lf 169328347742228) (lf 169328347742228)) (node (lf 2040009) (lf 1103492968507588616) (lf 2040009) (lf 2040009)) (node (lf 3490073) (lf 828755800930730020) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 9371756720948718764056) (lf 6375612447) (lf 6375612447)) (node (lf 103366039781530) (lf 9371927874227233570870) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407143526567) (lf 134703328510020) (lf 131407143526567) (lf 131407143526567)) (lf 3195211))) (node (node (node (lf 13490004101) (lf 1026904284635267079) (lf 13490004101) (lf 13490004101)) (node (lf 11879620745) (lf 8412616103305648078876) (lf 11879620745) (lf 11879620745)) (node (lf 125357748953220) (lf 9150666034429723279432) (lf 125357748953220) (lf 125357748953220)) (node (lf 9372026984762366017742) (lf 7453151215494289850380) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5570224147) (lf 1080963975187660854) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 1026915279752036396) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1144046255204073556) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 882787994900365334) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261021641035644936) (lf 1026938371845161046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 8486484157588052852788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 745549) (lf 134702523645972) (lf 745549) (lf 745549)) (node (lf 3162407) (lf 7453376409769309945894) (lf 3162407) (lf 3162407))) (node (node (lf 10625473221738958618640) (lf 963853888912982040) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823350956079) (lf 8043681241621995257920) (lf 69823350956079) (lf 69823350956079)) (node (lf 7584145481) (lf 6272559592575707807752) (lf 7584145481) (lf 7584145481)) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p32754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9238ec8350d490d0e3d3834280331c7400c47198e32006238bc71700311c4e389801883fb038c03181fca027019c809502981fa019481450ad83b242b27f2c0971fc93f7e04b8fde89b3026426c40af812602ba2e1c6bf0b850dc6360837086e71b041b94fad80de3eb226dc09909b5137e04c84de84df01bc13742a5812e0a92250c071094105a6036816882df01b40b7417180da05c2043c06b010d029e04980a6815b024c056416d80da05b20b5c06d02d5170635f85c08b931afc2e445c58d7e17122e3c6bf0b8d0dbe360836e86eb1b041ba436d8d820db20d9c0950365128e03884a2894b01c4252449f80e2127a82fc18720bd3f163608fc49f83115c7e04f9f80de3e7a857c30320a907f60fe8076a15b023407c81b7033542ae2d88038a1530adc853c7af0f3720cc3cd50a580aa02a2851c3ed05a140de17080e7085a0c4a3c6d0370f19428602680e90151129e03884a6a13f148c2bc47bf8cc21c3a3c3c8030f7d1dae3b587868fcb1f043f24763909a1d8a828d051052d3ece0298fb2a13b0bf4344425d80ce09723a1c06b213902f63a180bca13b156c2ab8086a1370134074902ca13303cc84bc4f901b5425618e80daa1270c7c06d474d90521d32848c0ed03a9423e3e8872aa11b1d943e947df87620e6239fc0bd0fbe1cfa83cc44b20f140c681880bca0270b94809508b81e642223efc84f0fbd422604b82f101b51cf603180bd0e7a2134395807b000e4052196c32d01b540ce05e903302a5138604c84e0a10f01bc17980daa10b14dc825501f86f2407a841c72f0f1d420607284eb0e3541fe07284f10baa1c6a3a3c747017941f605e873d109a1cac03d507b80c605e40a950798c26133a38dc4af00c61c6a83bc73d017941d6198843ea02b405412e483790a220dc3525073889e11da835c06320d541c639787a2a0df038c03ec06300f941b60c981d0a0d7010403b506982f2038c16f901ea0cf018c418506580c6010c2588078a0c710b418b501f80c640e4401878704b6004c003901ea073018c3998757207140c68188260a0c306d40ff5023803202f481187168f27200c3c9505f8202414a3edc7c10fb51dae401876aa0bb1cfc05e5025817a40940cd505b90ba10ca0fed04f03f94166397873a8527023c1495047812603ac161904690bb210c3e347f990a21fe2421c84510851d163a280bc8feb1fd4403885c8fcf21443f3505782ea0d6a802d00506b1214e42a88532011415627d80da8eff03a43bf505380da07c41c48168a0a302f4811878c8f1721343c54783907a1e0a827c7770e5f20f4397504d82f207f2825c065017a40cc0ab50498f1a40dc18a4739909e1ce2808d011062902ae04980aaa08f015c053503d811e019c105903d052a1e04822c84f0f1940c681887829493024c02b80ab81da02aa3eac0672079137604c84dc8eff024c02680a68e3f292452c822d156d1c5604c84f709b900263bf87870e2a1c7c39587d900111d063a080bc8e3702f439e87410e2a1c6c39587d50013002403d5043817a12343a09041907a1f5281fc78710061f6281ec20b04b940ee225853f092540e603b800502a140de42787a0a06b026427b80daa05f40bc05e4753907a1d4a819c753206320f43a0502f8e863f1c0a847a58e3e1e92004c009091940b604980aa8e9f21343a7483180ee02f4418872a8ed320a43b4502b896611e2054c0930151406e80d877ea05307840a85027909a1dfa3b2c84f0ec91f4642687d0a04b1d94811c84f0e7d40863b981fe8eab1d544148784a03f054403b901d8e9e406e426872a8e931dd44278748a0331c7c3c3501790ae2076428881ca02b1e1c05e871f0e89404e105825aa02302f43cf8831909a1cf2391c7231061403e2be8aea8f77091c7ea47278e4e1eea806c21b043a1aea394c72910a5402e0b0839ca0131b0c38250078dde0d6c802c8410f5721443d550018d824002390c8430e421f1c21747298e5220fc3775003860a10ba800c34506dd1bce35e86f29fff1b0c3774ffd842a00e27fdc6cf0e093fde1f481331fed3fe63e187b590aa1ed27fbc6bd068e0f041b747ad8f5a10c439087c69feb214c42a87a89fe70cec1ad4ff1829a0dfa41cc8390d491d7e36b870a8e4b1c943af4fef8df210fa7f6c7210f720dfa3f7c8550fdd3fae1ed83dd06a60a927f4c8450f593f9e19a832101b516d601980350b693f9611082fd05493f8e0a685429fc30c440fd84329fbf0be41524fdd8d9e0ff41be4fdb803e00d423b4fd987b60f7c04b821305f60a927dcc4571f713f5e04c84fd08ae13827eac6c1076e0fac1b64fd39fa63f542fb860319753f5666285f919713f4e6598cb10bfa32b27e8c3150efe21343cf4fcf87ce0f7a7e6c3ed0df53f2e03884a10dca127a7e4c7d71f8f20a43aa4fc587ca0d1c1b64fc3812e0f7a10bc0cd01a600e210ac215042e1aea7e0c07109fa127a7dfc1070a591fee42687fa9f7b040409d4fbb85ee1a1a7dcc09909fa13627dbc6c1048e17227d8c09908a23ec27dac4f900e212cc22784a0897301ac27c84b909413ece03580f1097e021a7d8c4f709b108f6128823d00713ebe1f786fa901721444054fad8bce3e7a7d5c5030a16036a7d4c703107e3e9e42a88529f4b1b1c3774fa38d921bba7d0c6ef0d3a0d627cfc21905f209ba159c30d0565) (ReplayFast.packedGroup 6 0x87c11086baa3bf1aec11083dea3bb02ac1fa80a8a3b7019c1038712a3b303f481951d7828613828eac09109da201a8e9c2eb03d61d028e8c13506e9473e02a80eb81d60aec81651cd8d961c0a8e5c5010949472627c8510a38f1f143e387ab10863e828e2c051010d31ce303860318e531ae2fe86010bf231aa8e1c57d1a45214e429883ea38315f468c51bf8afa317a8dec583199146ee62785fd18a546e6291915aa36f166c2de51b5a352036c04a83de928b46d448e8469128946d62358465125546ce66e8f2d8afe3232654c58319511a7642e8fa287073cb42e98f1286f70dec34e8382a3630aa414951af8ade132a8d6c05b027d46ae2f3826ea0b3416404f51a9812e0bec06d51a781ee03f473551a58e2e1cb2819c0652065468e02f8038a34316b437386ba8f1b0b74189878d05250a5616e820905520a528cfc4f30ba212328cec1ed021205c28c0c4fd2301466e1a283f306dd466630b83f7051e0f628cbc55708ed0b26164919581d640b28c9c409069a0f628c8c58b0c9e1c028c7c5610a210f061e0836ea31b0c8c221518b82660dba8c4c23f06d9050e2918574827b050c00f813ca30f1924381518585f610a28c1c6370df5460622b84a0a2ff0d7423fc6a10b7911d623a802308fd45f602c917b88a211da8bcc7b306b145de1a383de8ae316242b85175849a0dca8b9c6e90aa945c6374839aa2df0cc434c516d86760ff41bf44538d6a170c2e0805f08a611da8b5c3eb0df545a61a28370a2cf0fac1b7516590321e528b1c29f1f9d18663248618a2c31694316515f87ee0f6a8aec5a70b81456e0d58574a2b30cc4221515790821bba8a9d15306b545562d485a70071454e34e86eea2a31ac42b9514f8122023c30c432d86360cb28a6c3e70df519be337866d2271452e33780daa2931b1c377885d90ba10c24b5c30d056925264a4858312d5451e3ce82b6a28b0a7c3175143853e0f628a0c213054944fe048808f226d44f6421881ea277210c37751398a1e036a89bc59b0c3544d603387d9208240643a0800f04b944ce04884ef100d44c622784b5093d44be0768059015144b639c87d2a257112c2579129891a449e847807a9f93019429f88351f92055a203c2e1085a101a892c04301ca12c403d51238b5618b2890c2e1085a1d143c38406a23f010c256848d211e01e288ec4fb0d05434604f90d103fd446e0b583b102e144662918572a19b18e486650498552082482451178e5601ea88ac059205944362a684b702da44348635113808201ea865c68721961a12855c5b3215544462ee85e30d75443e17a8336a21b0e141c6910b88b6116435d5025811e0b9c812510987e60db2828c08f05ce414280dd01b04b9441e1bc80f720261d540a8510588aa11da881c4f90941440625b84a4a1ff12dc24f50fd8cda1c2287dc54d02d940fe35786f284bf40fc12f50f9868a0db287bc44f0a9a431a87ac06d03e2036a879c055205943c621c86faa1df1b843864187830e04e2876cff9085d43ae00d80a8a0431d3c81050e98b4a170286fc42907d2437a873c6970df543962cc85bca1c7037c01e8076a1c3159c0cf50df869a0f7a86ec40d01b5436e2d58632a1b3111c24550d78cc6036a857c1f100da42ba86ac16b006a127a869c1ff0142434639c877483fb00f40dc81fca19f0b7c2e9868d0cb143362d28632a07f40fc248473b8e961cea865c5ab0be109863aa8260a09f413c0ff50c980ba41ca863c4f9093d43161ac87ab0f8a10ba861c1531f8e0062165c2cd05961bea860c03708f13f4616f85d30d1a3f4412e50bf8a7e055a85ec807204142ee1818686a17300cc12950b7825e08dc01c474d82521d3400c50b5888e408a859c21504a542c636086bd0791426638e87a8a10707c4840c10102d141fe18182d38a02036a167c2d30df20b3a824c2dd20920a5283dc3ef03a141e6019810b06de094a814c74f205141de3978076a0d3420c03d50638f9610c222ac45508a61aea81ec077203a40a281dc6e10e1140c61be90158f6a1ea242ac05b10a90e7e1cf816a9f8705e4814485586d604fa1cfc6e907310e5e1cb86b3073d2146130903f0919213e0339014909b019c81848458122420241ec2df20fd0026034800890770b848314839812241e241ac4ed207520ce04a8fc2905b01c484c482b83b641ea414c1db20d12096172903c80f7018c03d407780c601da03cc06300f1066e046819a84b7019c12d4295811e0a520cec08d0339067e046819e891f01a4247448d80d2123204fc08b013d133604884cc891701a4245449380d2124a248c0690921097e033825e84c7019c131426180ce09820abc06502ad054e032815282ab01940aa415180ca0542265c0910995028604580a0852f023c14b44cf8122133a410c84510711fce42287f28f7321143dc475d908a1d72406c84510191e5e42887968e3320f438c4815907a20523bec83d0ef91d2e41e874a900f213483b4713909a1c4a3eec84d10491f3642687dc8f971f343e547b38f9a1eca3cec7cd0f391dc63e687708ec31f343b047eb900e1faa40dc8331041203e419880e8e3b215438e481990aa206a3e0c7c11059205e3e08818900b1f044024803900620aa400c803102d1f3e41488008ef320a43bc4343909e0d0a38bc84f0e2d1e9e42787ce8ef7213c3bd46a59076)) (q (ReplayFast.packedGroup 6 0x1b40ff81bd1cbe3aac7508e8b1cc60f341e88ebd220e3ac2731c071061e37dc72f81bd0952398c94b84b11d7d398e0388d730df5397e0da8f348ecf06f43b34e4f811e082c38b476781c202823a5c74b0ecd392e0de90d29bef01ac038806d1c36357418784a901a600ac00d8e2f02ea076c93284771eae397c6fb8049259624dc0de80e10b8207fc2d2877509b61ce473184e301411cee02280e10e7538162ea82df01ce44d42498011002e494a187cef3254e01c4035830f1c5e258e03584ab1c590c3e77992a700e201ac1878691a55a3952187d2c31de63994038806b25923814703819303be12a44b180d100e201ac0148f950d2e18dc31f8691252a393c1528e671cc60b7c72584f50ba60c3a951c0d301823d5c2884e05a54e3bcc962806b25464b2c70252a3a5864a9c25480270036064c09f836b0baa0efc2b292b50b8a4a8c966c07100de1b942f852cb8952034c06085110c7a24da962d2a71de64b1496486fa926f12a449b52c980d6009c00d86c11a9a064c09f52c780da01ac2558e18a58b01ac2558e05032649f2961cef3254e01c4037806b1c8212ac71f52c186f220a27c2c179209e01da779c4b11de53c9639580769de701c495384af1f1e3bcc0c9806d1e4a009c00d8f5502f24afc7c28886a57f180430486071106221444092bd8c7a483295dc591100a1d6295cc06d00d6077c0f48e0aa56f1f9c29a52b580e201b435a86af0aa94ace32583fd23994ac607282df100e40cc395800500ed4abe105884e8fab0b943ea529781a6030494b85109f2b03047ca5265818212a47cac0d30a213dae3bd87a09eaf030400d91dd01563bd631f86fa9ccb12a4038806b0056006c77a8e65095611dc7304963a4fa1bea4a2c1ab069a0f6a49bc945126e119c4b14f278dc6499277ac4b11dea12a4015801b1e4e11dc7ab4f279e4e01c403680270036038c2578f951e56064c0ed813f02760dac0da8f6b209e41aa793c4a90056006c23b806d1e4e05e47ab52ad8956394a955c8410f563fca953c4a925513bd695380711de94a9e25792a6a55300ac00d8476a54f01ac70452a5841e083438e52a3a53e269a950c5a30b854a7e3008607132d407e175901e8be71eac1af45ef8be61abc2f7529d9e3605e47a650eb8022124a79ac0c121d51cee0de873a9d434a7479a81bb1d414a760de81b71d254a6e3618700a533081c92952978056006c31e84788ccf1b7c333473f8122112c39f84caa52b034c0159292a3b307848ec4e219196239411689a09bf337ac6fd8de5037237e26f5d2951bd606ec7105295837a06dc6f4473b81421cec09452938c6e136a948c3b324f144a600b800722514a3e31e85c088db11b43d3872ca51b0fb41958442a4ff01b4035927ea51744b405052898dba0ebc37952878c821bea862c33b2189447e223911ea50b41c418a528387ee0e8293fd27b24fe380c036806b250305d470a527f80da49ec0358e2aa4fb009c00d813b07e604fa93dd27b02f205ec762527b9db605dc77e4f9d84c61d540ab4f5182f23d427c2c3bf027d3e067ce8f810ba23e127cec5d50ba63e7293cc06f00da1b741a6839ca4ef0ff47fd9275885e49ce3e5885ea4e30fa4937c1ab03a149b63d5835aa4d71754764466780e201bc33385f2a4d3103c933c3e3087d487e90e921ea4cb01bc036841f069a0e82931c14d11f94986038806d00d63c7472a81791e9d497e037806d068a0e7292ec3c724ad496e038806f24b3168c2f852578dae1bca92ac06f00da10541cb462b8c5218ac2f5440783ba101a929c2df109d0026004825ca4a30a941a6924f87ce0f6a926c1ed0a9a062c0b5524b840e4926176825c81d301340748086a48f140425052458b5618d2921c6730b5617aa920c0a7247f0fa437d523d8ade067a91dc1e101fa055a91cc06503d21d1291bc45f0d7548d61728262a467079c0ab430f8122184c105884f04ba20943c4830f0f821962918d22521de1b2420f923114da46e49155231a44a1b24877841f245f16145e5522d89fe189422f84daa45748a42bf857d191d48a666f92278b06329a912c6c719a6160c64d5223875610f28c9c3e32325488691092231372048c54f5223823a0494509522193ae295c08f8b6ca43f219443c812510d1487690e888d0246227a90ec11f023a235290dc9e70bf2279290cc3e30df5485e333917f8dbe1c223f6c6e90d751fa623487e90a6a1a7c35185bd23ee0d6a3f4c7e90fda203c3d9917ea42b0e9c8cd52138dc6105438652118a4615cc8c08554a41f0f1437950f38df2074c87981d0a41b168c2e0517b8b86170402f917aa41711c42398038a4130ff4218520780b202ba86dc099012e436a902ce3d1ee612b47ba52039eda3ddc3098f7aa2f345e440852018126025c320824d05ad406e80d807aa3ff0fac1b64ead855e3ab20fec1d903f924ee36c86f2914716142c3893a913b228c2c1889ca3fb18f437d51fb8cbe1a62766cedb1d9a06e473b51f98246401a8fbc80f0f5d47ae1f68093012e0cac8f551f5867604741ad51f387de47928f8c4ef0cb6200c3a251ef813202542bb51ed899218527f8c6d51fe147ae31f82d4a25713ac89551e98d9247a27f6cfed10b1479e8f3837ea3d30dfc37791e78e4e212a8b5c6c122d5427e04c8095213d4796049809503a5478e1f6918ca3c3) (ReplayFast.packedGroup 6 0x3f7e98c84c5051e0f9c96b932926623f7c99bcaa7266b161c6485333980e161c53a5331991a161c5514fdfa65e2aa4361914d0d7e3f7c54f532f8b0e453435f932d99124cae3038509186d4ca61f392d70b0616145498a99152e453436186bf151e3f7e7ef9136a64f026496f84db005644e2992c26d0be10c6e06280d90636136c16a9323804602a2120c32b04814bce1fe92f284830b4416a824101da02a2990c52b036215d298fc41f0dc61c3298ec6e50bd54c6e22b84fd09b54c660d585750d564532831d06310bd4c5e12182d0a58f11449635165a2ca1c3298acfcf07b207bc0d9500586764012989c6e10d754b4e1f692d2a6234b9c377530f8c06181c5a8530d81ae10a2985c6030c0a31ea984c20112654c1e1fe869ca60b00d4011813ea6070cec1ae53018a4a00e282dd05b0ddd4bfe36783fd0e054bf613685eea5f7068c0e952f98dbe17d297bc45f08a21702110c2210426170a97ac1ed021206ca979c7ad1fe54bc627f8684a5df33dc3258ceea5db3fa41af4b2996720ff459452eb829a3c82974c6490c9a33c24e0c12502462702973c5f310814b9601c835525c7149c35d52e18dae43f296fd2d921f926be0928123135d4b7621192db8e1a4b6635386fa86530ca416c52d78d7a1bea96ac64719e9214e42986eea5a70c8c16c52aba5563e8a968c6190c923bc640d885b0e0536267748ef10dfe3bba6c3cd871b021bfc6c452cf8676208440f52cb8c964732963c2430b8d4b1610088ce950b2a143018a82a587090c2e1524d8402225a924c2011241485625b85eea4031b5c38651dd85fa1a1285bc245216d44360c6910ca04b078c812505183c6414283cc10120f121860708860a3a7019c8e94fc983d23f2271cc6c71c710c3e31d830e9c9f019c72751ab83ca48f2639c5f918e515c628d8570a3170b9c149483b81ce20ea41cc4eb107120d60348834a2c30fcc8c54767808a1d9a89fc109249944f618091aaa0ef0ff47fd4fe581da4772758c34720ed3abe31c91609d470fc49004e938266485226fc6271fc90b0631182c1243902b631b80ad09bb13dc26d40ad815a18fc31b91070c7a13742c384df1d26022c04780370046114422b82531d5e3ac475185bb095614244964e93a43a3a4a26fc08b011e22b4445913f1155137631e868b227a251a056c63f0c6e487426e80c7015a40b494f802309bd137631f8637243a137426d929f004602ba90ed249257240b274ac05704a53a4e046808b12c64afc06c84ff09fa0a9401b822109be06ac2ba8e8d1d2a3a4c358921ca57f137426d845d22b54ae60108023255b0a9406c84daa5531c2438786b1254f0f5c2ba52a3835615da94fc6f9252f06ac932c5750d720f7a924c0c5018e0a9401b84daa46b0bf406d521d8bb617d44a451658d660f628a3c22d056d23268a388c70c7223228a3c6410c76266289fd13f045a451c411513da27a022c047894f117e18dc116894b056e459489f513d8c7e253a894c34d0731441e469858311ad43c61e29256a1a3103c385507787ca0f627efd13d0ddd3e562d286390b853e1607280089eaf1ae41ce4f35868e0f941ed4ef381da02b275fc2a9206d398627f82fd0c521a0a004d1290011393610592349c97016c0a04a8d8afa2a3271fc46b236d38e628a8544951b16142c18a8c8da31b4436386cd1a813886710857d0b062802710ca110b0226d270ec6050bfe18246954e0b9c1631dc3238c7c9c17192c3248c7098eb17dc302860318e931ae6368c6b18cd38160c584c301d137de2d780389bd3113c8634de788520f8c1ef496384323f7a340c10920a519fe1fa8ef48a7b07c42144539842209ba241c67f01b21a02187c29f05a1083e2ed9248840337dc257806d00d6120c6fb8d4f12c61bec7108de91bce01b403584831a9e37dc4b186fb1c3a4ae4705830f008a03840de8201054e0fd41f8921d21a10806035848300da01bc7078df70baa13c46a78ef301a203041008e0d040e4a644278e1305da43c419b86951c3d0806035848300da01bc7078df70baa13c4779806104fa384c70282df24a614f429c80bd109a0d0410786a50ef21c9c100842d06fd258e2549297258d120e6fb84af061e37dc953848302ea258a6f5c6ab0d4e1552241d2a7090637dc0358deb110e156443e853f095639826f5c483254e4afa49bc57509c11ca6394870090c3011472546978f020972241d2a71d7e0c3c6fb869702e621844b1848301ee38e449b8deb0d7e4b2c37d4deb8182006c8ee8dea9c73076c037806b1c7e393473082df01ce14fc2789032890712ac07b806f00d6018471f8e2d1c9a396c16f81db01ce10b424182029beb076c07390329bd70f3408a806b1bd6073c44f8465113121866fa84a900d62184951886308ca356a6fac08b00d612ac6fa4de9811a022c047806b1c4237a41e88dee9c43030400d91dc89071ddc3b98753100e120c0a946979d7e3bcc6fb92650d2a01bc03885ef0d2e0f1c193827d077a172403584ab253e388471c4ef380d63afc6fb92a725593afe2578df69d7b07a4755c53f02a53a2e43c858310e5399618684329cbf12c46ed4df79bee397c03884a9255212c47aa409f8e72027a731c1db01c63e1272fce5f03b601b403881df1e55397e6fb830f02f6038c01f8e5f20ee1dda72fcdf7061e05ec071807100de))) (q (q (ReplayFast.packedGroup 6 0x181c63c5373861a08b4862537180aa029a9b7c1690aa94db63228698a25318fc8a643b5874244a41da816aa5e704740fc92f2a6d70f7c1ed82fb05494da619d9006a6cf1adc1ec536594ba161c5b2536380ba11e29b0c1151fe54d7e2d482390b854b9e377822525cd4d7637286baa6b70d3420d83d8a6b3039c94c535796ba161c52b53558c7a4bda9a9c64d09ce405c8e653518afe2a229a7cbaf0afe2f0a9a6cc13269715fc603534988520f629a3ccdb0afe322a9a1cce3267f15fc649533599b24cbe2bf8c88a5c30d341f052b9845a4ab61fe90c4a55315fc648529f96d64a562bf8b56a2af161453c4f698afa160c65047158b061c5255fc12326212a4e2be858319491c562be8af4815b02b438a43af8afa0eba4efc05f08f5207e2be85831955204632686cb0e01202619d85f3906e455a2dec26d25710ebe2c18b5a86bb047c4ef42218d4e1aa42f540ad84421bd431e835d015a485c40f9193075e2a7c55085f9154d0ebe55f9334815b0d74110863f267e4cc454982210c7e4cfc1ae80ad155217cc55384c50c7a2a7c31f8a43045a166c544855f14fa119c2de8809102220643d984e70c2a48745508645075d17ce31e8f69153d0ebe9978a64852314fc74040ad8be62a4c110863f267e0d7498d863d015a131453592950b0e08b42cd863f192632441488c07075e2ebc19d855f0ac630dc09e89fd023a0d6c3d7880f103646dc2738615096212ac64586451c0e3bb413d85ee852308b42cd8241175e0cec90e83fd0f5e1ea43d590c510363e9c3da87c50616139c89b861520ee3f7490482910c9e077c92945f395260d74110863d252a161c5358c930d8608b43038c370ac21bbc4fe8841023a17ca94ac63f1f43161c5794a93844218fc99f835d14ab2d5c2c38a5486bb08841ae91930dea207c2c28a93152f160c54b4a93a42e4a5404c8a930b063e828c9d29f257e13fc9544fa18bf22a42549c63d1ece4cb494f866f2551207e36b920125c21c2426d922d08ba15d41ea86ba86bb088431f933f06ba16142c18a9286bb160c1ae447f90021f621aed1932686088431f933f0b0a18f4547822d08fe0d7454b87e90abe29ea1aec4c50c7a11fc1ae8a8f045a2a6431e8a8f0b3618fc2628fa1200a207c53186150c8a4cba1aec63d151e08b454892ad103e3fa41ae833b0bf2298c1208a9688ff048c4d9847f0ac62a5a23fca8f045a2a64361847ea327088431f933f0b064d1a1d7c34d2326102436e83af12c60e629a3c63f268b16145205343844218fc99f8a538b06161452953418b062caa99fc79d253d4cf62c18b5ca677160c5af53398b062d9a997d31b25f94cb60d784230aea1ac4386532786761b4c38e52df971617ec5c851f7a3ee0d7a96ed27525fd4b6e1a690938dce0e72802c59b06761b3c90e87af0f52203c38e852f236d14ce09189b088ff1bbc420880b0f560d7c1ac853308fd3c2e1168aa3a00a3e8a545c6ef1082202c3d591b70a660d7a2ccc2fd07b1117e199909284831b741d986f2844309042628221242e4c7c54592cf0b32117c5218aa31542299454f8a55045a167490e87af103618542fc8645154e292e36b870888bf09041108a8b259e16645259331263e131455f8a6b0b0e166c5798baf08be324255fd21714d6161c2fc8c8a94d7161c6444a4ba59e16642c38b568b3309041108a8b263e485c2c28f0b25b62a4c5258abf14d62ae4235822d0b320cec8bc85bca5b7131498f8a8b25b63d9c2c1859b1482298c54b845f845a0cec36b845f06b13d9e2c18a8e9e172a2c2c18a5295170fa496f92be88bf1ebc40d87090c8a1852110d2cf04423f7c7b38a8b153e117c1f192d71ed22a9a22fc24104423f7c5458f671486295454f822d15524c6c53a8f69154e1af496b84f709b600dc011845d08be094c2ac857515360f341e786bb0dba3c2c5324f698c0e142453e4f67a59e09041108a8b0b0e324c5ab8af31fbe4c6c644822d265a324435e92d724324ccc27b84db006e008c22e845f04a615642ba8c85079a0f3c35d86dd175e3c2e8ce83fd1e163da429f8f6695173f7c2c1858514a62a2c967d2f709b92a2e7ef85850b062a6454984c5151e166c96e8a970d7a4b5c27b84db08ba117c2ac857515160f3c28a86cd0d761b7436c8a63259e4ab296ec58525b7160c54785850b06181c2848a7aa55b2a642738a90a46f08b490ec33b06b13f7e1f49296901b117491b44e78b3a193430a431b8de609dc34c422184821314147831b04423f7c96e932725b61e742738aa28f3b487495644e794862a2454f822d226e207c411880d0f3a46dc27382b6a64f161c644932b19214b767ef85830b0a4c9c96e931915254c9e54b931987d206ac2ba86ab0df54b76262828f0482487418d82210b06161498c9137103e48742c1858525ba4ab47d0c8431fd216142c18a41045a3e8298cd2ad151d4b769568a52a5b7090490e92ad14a94ae63739128a55b0fa40d581d29fbf13dc26d845d25ae0f442ba431b806600d49564221a5724bdc26d8221042d09061f3824125b64b74210932684834c6c98c83e725ae3f7c18d9265048206bc99c933707ce4cbc8a686ad0d4e1aa435f83d9153e10a42fc932515414ce61f392d70b06161454c8a9714e6453436186ad07b20fdc377884b0f9610bc18282d105aa143c994c0570151) (ReplayFast.packedGroup 6 0x194432793e30e8a1f3c80c85910a2a053441b8e3906f60d04107539787fa10ba646c3fd19194dfe3018c1a9fc7146c7f14c8d8e423e8a1dac3e9277206ac85a8fd907b60f7c1b682fb257e0e949ed43a987520ed4646509988d64e5a7fbc40f087e1a4c3854c8da8a632a21dac55907d24b5c32193f1191a515ca2983b51526515c64683b528a60d1c2be8ff6876b514c2af834d26fe0ed46688cfb18322c0c5e485890a3608b4a2643b58b360d342af945326fe0d1ca2583b50a362c2484c8bce991b1ae48ad8c8ca8af0d1c5b09453068e0ebc1a38b5728a615fc7fb54538d72456a5b0cb610b062dc294fc3af253d513e20790ee87530ea42ac9433a37232a2a13c3e903a54fce36783fd289d41b61f4936b07be074c9f9802101d641b422143a9a84e0ea4a19543f835632a2a19cca90f3b0fa40d5879d07bd4f9e2c18cc4a57f035c8dbd2bf25453cb61d293e687530fa496b864327e20ea4a2981ab194a15f47964ca5994a160c66e43a9a8a606ac1d48ff728b246dc2be83b58b121b3428d943f076a157c1fb857f0e0a2bcc5ab8c37045a50caa1fc51b0b3615fc5d78af321322d5a8dbd453035615f49a14ff79996166c7fb82410a2a160c1d78af521322eca7fbcb6b0482157c9bf43a9a8a606ac0d193a51fee05ac1d49457236e50fca2cc57d289715fc642543f8afa146c2c4857f175e27f4a1f8c06a36f46dc665cccb0b0632528dbcff728b2160c5008bb3029a157c23a91b7289551667fb8bc3142205342af8c8708ea312c233944aa8af514c0d59455903e4d0a1d4c6dd07521bca671c81f19c5514e1f492d71fb24dac9f3856327e60ea41b654518d9a50f4380544f8c920c349c5544da87e507450b8ff716e1512e1df8f1aa8930ff483192fea84f42d4a138ca9995215f49544ca999523382a13d0b5191b4c7ca13857d0afe32345798baf190a166c28d9099281a2d5aa13d31f284e160c6528bb3192a2bd42cd8515213250345ad54278abe4c7c9bf940d16d544e62839138a7330fa421181a307b54e5e2348c44a6ff337457e8bc3190e312c116833b08ce45e28dbc46b08d230ea8c9c66f0e114646210939707b142d6951919326312f661f4840f27321c2c0d1942696232f647858b10a013181c59c4ad795ae2c222f9c5170be5202e2c4851b045a1b0c2cd86ef2622210441f8843022a202c41b8fa70fde4dfc8db833d067e46448048541060e0c2c024840100d242d2a23c6e50d7637de2d68df6a867215c42c880b0fe650cc8db5445845a2a2a941c7ef1f4e146c2c485430e0a0514941544387ee51060d583daa87f1b340a69077287b1fd42a1478fa8562c12149c59b0c2a44dc14782e907b20fdc9df820b05261e3c3c185f90fa950eea158b7290a71b0c429543995fa2b6c5858515101150de420881d226e13142bb5435a6fa4c425efcf0b17bd45e68bc91b6a13308b419d9098a86712ac2a05431846e091401c4b178dce09b42d684950be12b5e58b851715ad2b7e24b85f095af2b5c4048adea85f10a418182ff0bdd50b619d86cf104150ae1e19158a8531e5c3e251a18a4a4682a13c66d284d1f362bf8cb28e6f1f3439b48098d922022a13cfe7087d4b761fe864925b94dde1ad93770a85509605e87cf0b211fa609187e8a4eb0c3493a53a587d200cc9d253e787d24f9aa11c58920ed426636a90992439508619d812306b542e602d90b8a83f0f1449d541da0ee3fd490e4b2f8d9a1b3c5974ef19de2506e2cd8616a5db08b497682b6a3bf477c9b5479d83561e742bb54199a2e15f46745417878a10f2a0ac2fd0ebd504e3d5875aa8230084019813e85a701c4169540f806e14b2a06c3bf24ad502e32186faa7e7008401993f2a8130744a03c1d3280b015409f4fa99f521bbaa01c52504795006086816ca7ff1b7c38553fd8c8a0fdc3af53138a4a4c4a9fdc34727f30ef48b053f7877245829fac2470b89094609b825106e54fce09f81d0a7e30f148ac53ef87ee48029f6d20b0b814fae32492fea7d309cc2f853e7a30a030c879518587be46141ed53e588e617129f1c30b060e02f29f0c2f107b14f7e5b293dd8b062dd29ccc40f27314f6e2148feaa7b3148c9c353d7851e185a9e4c6e527914f562d185c4a7a7126498e53d186760dfa9e7c6e727914f3631e92a0a79718f42e453c9893217c29e3c021006e11da9e2c053050d4f0e12485c8a7831ed412a93bf86761b241be53bd840221b2012c095004a4ea29ddd3a307b14ee604a802f26d54ede0d38fd8a76b13fc52553b38b3a191c30b53b18c1217fc5c853af887a09f421f53ad8c122d3a9d5d02d03a94ea61ed83dd012e4e8a9d3c095012e0f729d2c1a726d54e8e1a9835500714e661ee83db012e1acc9cc53a1881e10f29cfc30d085d4e7617882a4a73709242e25399881e3fac1ee939785fa1c2a3a4c1290e9207fa9cac40f0e194e4e22884daa7231b0c80351cd8d7e0d4c2d486baa3331674326919923994e3e373826d0b4617b29c6c63d25ad4e2e93a8702a713162494d53878be217b49c2c501093d4e0e97f83fd24e94e062c48700876b1b741a683e907b20f6c4b181a3034e0ed29bfc3e90f321f1c21783f707b20754147809b05694bb69768798a6fb04540e8537b869a107c1ed5379869a107c1ec53778f561fc29bad3750c06182463453759a5e)) (q (ReplayFast.packedGroup 6 0xfcc128430f87ce0c3aa33c64128cd516e1f2945aa3e302448f8502f80ca40ba890c1dd2241525e0ed94448f0b1e143988077000e09728ecc08d23b1525632f84daa92701747ed813aa9231b5c38483032401523e0278086a3130fc48c4548d8b824d7c90553a180ba11da8a5c11d200d19b6336914a882f106420b80daa7370f8c9d04b1786a20d3c373925b0b462c5c905939b24450ca60518328a91703140638684a913035406b8684a90f0e6c13983a0a90b05641ce5483893a19a498e50df8d621acc089402587d2025404b80c90196437c01254818dce09b49c3547f87de456293dd27b28fb302c2c18c12a8f717242e185a708ed51e60bd81751c2551de3b2872ca8eb179435d547387de0752a38c19303220a2aa37c2690d1151b631e92a10b4609b4a35824920e551ae37385f0a8d31afc31e923ea8cf16a411d85c2a69707540e9810323594b8e02e813e97bf00e40d393a88da31b445ef52818cca18ba93dc57d269538ae93d8e2b2502380a7c3c6e525c53d7e31e85c29d5b3e1c7568f5ea8a70264a2953d98d624f62a32c5ef168a3f025fac1a917e9518e17882f70c5d51868bd8eaea8bf07b40b5545d80be1702a2dc34706dd51660f6810902d1514e2288038a88b03dc0a9445d88ba1362a1dc39d073250e60f8816a9f173e2472484ad1f15500e35f87ed0d7e4b0ca0147ad8f5a0d62a1bc167073950d61818688834306840e8516d8d9e45b29edc53f23b11fb61a287ec873f0e7c1cb53b98a564e962b9857509b606a410b5015a43a40548b6534d834a15d28f3c6c323ce3ffa9a1c2f30bd94cae1ce92c7821a1aea961c6e925c54ac62e186b70b4e16a41b99297825e00e294ac349069600e2911c34f24454a0e06280c70d11488e1a880389f531b0c7d447298d861ca28d9c067256144e6374852706a21aea805c6e9201543760b08396a16b04cc1ba506d8d720e62828c16722e53fde3dc88589fc7041408386ba9e5b0ff45954d458b4a18ec9614d2184164142689c0a303a52fd6295857497bf1b146884bd9853e0fd494b829f0b4a18ec319862f09fe4b1c26c4b95881643725c2c63b1f992e0629484da96e315f46314b458dca17b2598c6c30d8e344a592c6c30d922fd258fd19d03a12c0e2fc8603171d2bb62bf8b6695cf03b488a4ad78c864b5a569c0c5018610a249ecb45045a2b9a40fc44f0945202e283850f23691e765cb860516a51e3e2cd86148be70a2c8e28284876b17ec69e43a98d9a4a0a149c3b50be62f641da8b250f1e0a4c3ce83a88f1f514c5b845f3876a32ac14983b507520fa4581880b1a422dc45c0456d8b123f8a149c59b076a0ea41f482930d720ce435686b3068e0d3437d881f1fee456c3c7893d15ae1b0c2f9856c927b15f41d78f0b12791e3e1aa83470d720fa48ad868b069a2c7c3c7833128120f5421f481f87d20a4c405c6ad28150a4e2cd83b507520fa45928b711016207c5ec8b3115ae0a4c2be856d8b362b4ca1c85570c0e2bb2149c6c30b362bf45678ad910121bbc1988841107e10fc40e8fa70f6a0fdc149856d0e092cc640f8b71274a2c7c2be8b850d862e54a228b30972b3c2c1d74b8597be2e1258fc3e9172a2c7a5ecc3e915252e5685a868b23e60fa478588d52876502419881a3087e102c89c4b1fa6562a4e2049074903f47cc1f4840f163e0f6421f86a706422f6401482a490170ed45928b71075232ac5ca881f16e232ac5ca857d15263c2c4054b95972a180c5824cab87d210249114b95972a180c5e54b959e16180c5b94b71835641b2592c3b507d22c445814b1f87d2103c873843e96230edc8ac4b03876a2bce321916a9527180c5ed479d96221e742be8b028f3b15f45b843b58f3a0ed41a683470752514c1d78a930e2b08b438a4a9395462a2e2be893d8b062eca40fc57d0c062c4a405c60317051e761da834d068e0ea43ce945326562bf23cecb9515e50ed61da880b0f3a2a4a405c79d23650ed61da879d0e2a0ea458f83b510161e7440f86c3288a0eba405d3a507d24ee436086fb1016351449e857d0b0632ac49f86c30dde210441f83a5103a3e9c1b68607233250c461d8b17194524f638a85830afa166c6558941127a2ecc9ed93f91401202e36083e90df635142be858318150ed658f83b507523cb43ce934d164a0ea454592950afe4d0c3038939101630dc2ab8c84a69b1e749a6532b96d63c2c5e152bfa57e4612796c3e90d821bec6a28f2d151542d62bf8bae9e5b15fc9954d4587d206ac7ec8f2d06d9349617a8428970315f4588cb11170134865b88b0396063c2c5e44b1f87522c7c1da4b958afe2d5c1168aa3175d2c7e85a8b1f0afa160c90b85f919452c7e85a85f9242e4d1a545c6070a12312a1dac3a9076a2c7c6a29459289a50d46908b95045a15f454586c31a49351658f83b507525164918944d286a3514690c57d1a4150d62be8b129a8b51145cac57d17052c9657e8af38afe2bca58fc3b507520fa40d590b523720f7ca13828f013650d4a2c8b251ffe2104a1b8797172a451c58f4b2597322c946a28d13045a1b1c54554598c060ea2a1ac60319fe2c145b9822d0d8650d21dac3a9076a515ea2b857d0b06180c65354578c06513666f857f191d512ea18836ca7b71b0c377884b0f9620fc3f787b51f4e210498383fd20ee4bfc9cb81fb03ea) (q (ReplayFast.packedGroup 6 0x406c6de55a389fa01c434685d305be46a473987d50f121f0432c8611263556861408e76a037000c007901aab3f0fa40ea559d84e639daacdc18d1ced566673681d91cd6565e0c69458ab2b22743468e7505ea20b2ac9c2c315cd564687e80da9d9b1604650433f8c7e0c9c19f4e8f9d1e3b322a5c54b0a8e1aea826c1431f713c2629c828c9d133e8c5f44e8581c6413252fc3e714bd28f651e82ad05523a2251ece8505563c224e1c35d1439154e2a986ba935726ac4e18a43024628f24e1c11d023e2b3a4d5c9c7135604944e1558fa53a394aac6ca0302462d72ac5c447233d56262a681771b25561e02e81409b7b0bb439e4dbb9b76174c2ea8de29b7736f42e88dbaab0b064c6ac55838db2534e32f94d2ab0300542454a5f9f9e07bc1ec49c193762a840918a5886bb27041ae8a5eaaff1adc3138de6aafb415c218557b81e2523a61ccc490b0630e2abcc583173d55de62b95758b06311a530cb9f0b0e2982ab9d17b08e9247610092490b062472ab8c661149555be2c28587191555b6136828a913b391c44e5427874e45a244ec093005a007404a889d284e050244ec093012a2272451c247279922760e788a311393a7e74f90769dc70ab41558ee2a48b0c9c34c508f807a423c9394ed18132025c9224ea18d661adc2f54e679e9605e478c4e358baa399a6f8c6b70b8937be7508ed09bdb37bc71a8ded055237c271ac2ab055a38d2ab5c63d0d3155a673785bb1cf5559e0dc81feaacb09b42f886b7073145de04b8095211b0f8c1ee4e47812e02541f29176906b20d4719d08d235537be6f78e33055e391aa95c6df0b5654aaab1c63f25ad55862d28035053e0d548a290cd1f9e13fc0d884d8aabf025c04c90cc867f0fc411f82d082330cfc08c835aaabb0aec3bf49cd939a278c09289aca64b1aa435384992649556e35f86c116072c0c5c385fd1711556635f86c12ab22d342fc8b4eaab31afc36086070c022e1aaabc0f703d2054aaaad0870bd90836103820d06b1554e84794c0aaa303b4aa7c4f70a2155362c389fcaa9711d46e852818d521bd494055498d5a1bdc41955478d7e11d2aa2c5851501550e626860318a5550635f86bd2a7941d637b9074aa7f17f45164a5d954e048c52e553d99d633f42fb8cf2aa7700cc13755378d7e54dca9cc5fd0c063392a9bc6bf2a6b33a42fc8cf093ab0c7c134828a936f27544db8125141d54ce37383a0aa6318ec2d5862eaa5f4784152552d85363f3aa95c6710bd5430601090c0aa5303948354f6b848619042e1445d8dbe19c42f6433d8a461172189c33d06b508c607282dd0412010415483131ed608c2a93c06301ca0b7405e552587d20f7c1b18355027d546637c81d2a0e341c4835543d8d9a50f4382474981ee076c3a44f318c92185a747d5191e623a3aa91c103020e15d2a90c3a521f1547e32f9122aa3b073c7f281d0aa371bdc0e85519837a3a3a746c1bd036e3a32a8bcf8d0baa3dc2836c6b120d954562ea82eb10a1544e31482a488db010c22484e308da49ce06f807a9f3713e42524f83875609b41424417882e1c327bfc7b90fe60dfc799c6a30a893a7e93992089d233a447bf85d11f053a462ea85d31f3506ee74881bb036e3a7a748ce91037a3cca768ce7d1dbe06e47684e8f9d3a06dc7474f3183763cc2a88c3030d0929162bf8a44aa1f0fbc0e9550d807a398a838d0710625542e0798510aa1312cc6f441878202061aa83c03d00f151e606180d70a214e4e27b939288f3007c23c4ec39d8651e470055058eca1dd23c6c20905521e3234bc2e50d2d11e601a8478aa0705d473b550186621442a7fc6410b8153f61fa863b25ad53ee54086051581517e084945ea9f3013c09f54f782de05b4061801f010d53d689a848d29e70044a78c017109d52f631c94bca9df13d432e54ed80ca019c1c046979c9e1a5a851c63f21451c663a987190a3a5112a75c10102d953a60f8816ea4db048c936528581ca4a1403d54e7860214e22dcc515101216e455154e587de50aa805d4d72446402aa71c2251545538633485eca07f0efc12394e106da1be481f85c2a9c31acc37954df87fa3ea2a6ec3471fa9536e1f283728dbb1b7437954d9848e168c1b686f90b85535e2d6849b0be1535635a85748ffb16440ce87650ff9534e2d585ec8cc713dc331862ca9a3104c22054cb87d6532aa67c4d70ae512fe19893cd0d32170c2e484fb0b4a1a249418301050a0a1c1e18053097e021aa66c3a32001532e1d190f8a9930fb4195843ea98f017ca2950158d9e40527fdc56f1e6d3e1616f8f849fdb1b3c7f68ffaa98b11240258018a0fb018c83e54c3807e03e40db80e3033a51dc03c54c189d6112c24554bf81f207640ce50bf83d242fa8eec62923b93b0e0bd81791d8552f62d2862ea977198434c54b98cc218baa5bc0e500f552d6038806f0bdd52ce2d591449ea31ac48ad490f921e0ff44794e579e3e3d4472b54b1835652be1f483daa95b18a426d54ab824a3fcaa54c33b2295529e0ba8430a94b14fc7bc54a380de01b435b86af0739476e71e85db1ca9445e02091db222d52862788592a34b469403d549f80e201ac29f81791c0d5276038806f00da1b9ca4dd46b0d6e0e828a1c3e722855266373925ea6cf451414f9366a28b18ec8a2549782ea525a85ac3f321692c461f58b1084a3) (ReplayFast.packedGroup 6 0x107c92892e0a07b39c40138f2585da3a0c02584fb211524b638486af0c59205e27f862523ad151e176853f0bb648ea25cc2f720a9086601180868097012c73a85472b6a3792025c5471bca130ca3c85471bca39b407382191ce20b7c03381d701861a2cad08e6f0096081c40b8fb3010e55a49e58023125a27dc79287a30f3e1e0c403825d2b76172c25c8e7c9e4b39b407382191ce20b7c41d83171cf207e40f781cf14fd205e10c85471bca568418281950509012e34583050a8e379410c8285102e55a40254817832a3eca025c2191ce239bc1038305050a151c6f28e6d01ce0b7c0618e7b009612ac73e8195010e008c25c85cb04ba1e043c487830ef6205c3d182350c1620ec18b83570dda39e4215841d0791151e2a38eab81c639b212fc3790baa12bc29f9515002e097a2a3d0e1043239c40eb85471cfa175425794f505d639e47928eab203a01f22a3c2191ce23a0487081d71aca465c73f8091096e151c81e8e831e4a39e48e98783210a39a42a69385006a443473b508585d60de4426825b0b96004c84291ca9e4b07c49ed4547a32e39fc04882191ce23a0487081d701ae033c0648d651e4a3a0c91e906500ee39ec01d9131089e3ed437285470bba4e8c35d523d8122086473881d70e561cbc3b191d31cf207c40f78e691cd6469c91e5197896e465a6dec2ed1b79465e22b82191ce2035c8c08fc11f96172c8cb8e7b008612c403d872b204e1f5473995131fae06bc8eb55138b5618a42f65197a302115c06b80c30a224c6c94985ab2ae5438606b80c32ba63a0c74084f109da39f473f845721c212a48c094950a214386ae98e83016a3a042788e7d21c21cac2768e7f08ae01ec01d8043096e39ec8cb8fc0a1c3409c3b1874f0176086473895130b961f5412e8e73002643847348e6d1d0220ac27685371cfe577e25b8fc0a1c3075c06b81ed1cd63a042768e7f08ae18a487084e0aa273a0427690671cfd086610c8e6ca0cf12dc8c04219abe208640eb8179207a038c7348e831cee07c40f6827304ee39e47358e811cde39d4170808d0082419c73e84af09e241f2833c5e7096e15347cd4219abd6086481bc0e71cd90866af981d701aa39dc13d82731bca39bc03195e90e663a043d290671cf20b848ea8e7f1cda10b475f90372b4639cc1538e830432544a833d5f30e9e57940eb81f103de3aac73491a71cfa419c0a98e832bbe44f2755c1d703e207bc73491a71d563a02af9c72b2bd257c2ad1c2e32b4557a6af595e501ae0354072912500fa41ac73d84af1cde39f429c85e722623a0c2a690671cd15796ace8e6f2bd641fc6f2804106ee039403b872b0e9e57a473b838b2bca39a2af4c1f103de39b4af48e68abc356ac73c503daba640f287bc54d0ac940f681e8e7121ee4f6eaf68e68a1ef0bb40eb8e6d01c643dc6de503d80c601cc0eb9067207a4f6c7348e7903da39ac736808d01c6201c73b879f2bc143de25484af096239f487b8e7aabdf14fc2485067abde39b483381792be341fc6f255efa0fe3794af295ed82f239b2af2d5e51cd957aeaf18e74a0cf41fc74084f503de39ac04681d701ae3794071903d20cd5796af195e4abd33f0c73555e5abca3a0c6f280e31cf2075c06a8e7520e20ddc81c95e78f0e101a838cde51cf210b417080e32b3a39bc0209071054e0aa473982191f5a3e7c1528e7d0b9618a48958e7eabcb37940718e792bc639d4346883b0f465674397906b1cdd578e13b8e76abc309dc73a842d2b471a3418b53db83ae035c0f881ef1cda39a47358e8101c605e40469067a7b6419c73e503d81ae03546f280b305d20bbc1718e731cf239d410c81f103de39b47348e6b234e3a040bc82711cde010403b903d0e560ddc3a7826f10563af413b85371cfa065c2f091311cf61714ab484b1096e27da833c08d23b2419c29b8043226239ea792c06305da174c4278807000e3c927cec071113a036c8d482db05fe0bd47398e711cea082c7ce825d0f121f0486786132b4639faaefd5e10bce577aaf0c537006e5774aefc2911cf9577628084a6abb703cc73a55d9895e02ec05982db089657642e5826f0a7200cc737804100f61cac3e8848b0a6e05c41488e6882e307c40b855d9816644ac02095cc88ff39ec223847ea0ff09ec73b426184c205527cec89d0baa174c73e907f1d05098e0f3806506f23e743a0904b0f06004c1314f9d801a003c7ce55d7811e082c929523b84c61d5491d55d59d06574e27a8e808723573c10141dd83b6077473483911cf157460788de4a58f042c96355cf82e605e40b48e68a3630b748d855bd8a6e14fcade55cd9cee09cc73755cbab4239baae4c01304b9571e03580ef01b557160ee82e1100d570e04782e70e81422e16f82e51cea422c73951a388aa468aae0c06f1aca41ac03b8e6f00760844021803908aa39eaadfce77071639a2adec1711cd156ee2788e80ab730b8473c55b79cea56d61418e76ab67175412e55b185fa13fc3148e6109b600dc89482a4ab5f0aa418a519f871639da23fc5d11cf655a4255919f08fe1832ad6c18b1f6556ae1c38e76899f019c3a3884f0fca005c26752af811e4abaad4c1951ced569e9c98e7a840b1a342e982052b4b023c0468e7307ae39aa102c2df00ce213c3a29011040a082c40182a71ce619641e583d70c220f4c9b54dbd8ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c473c8e73096e127c25085370b9648cc3aa8e4c852f00b40f1c04b1059067eaf18e7082b70de412d4109a07a03d401a8d650212042c0868e6b011a078c18b815b1d060bdc1808e751ce240dc03384cf033e39f474085531449067e0f1815b1d060c04738819f05fa39cc105903d2b65067e0f1815b1d060c047388067021239ac17e8e7304160bdc73a9037062e0364046903d01ea00d43c08783208a1d943a08297033e13ac30884a6899f078c0ad8e83060239c417e8e7304160bdc73a9037060639e406c81091cd60434085903d1aca172c8888e7d1a421dac12e415b83c6056c73a810905ea0bc408583e0894f159c2708e7e82b7133c73e815b1ce2078c06c803504d6153425344cf82b639c42678de500c6042473581e305fe39e481b8317011a40f427987450f4a15ec2168e6c8af740dcad144cf83c6056c73882ff05f239cc73c8e6d085a40dc3c682751cdd056e81b8317021239ac0468e8109ea056c6f285d3206e133a277d0370bb6133e94c95ca82b70c5c03381091cd6023481e874120821d1480c804b02b639f42ed820f109a005c0038377092620c429b817302dd056e18b8067021239ac046903d0e821cbc0f180d90096056c6de84a90a9a43520adc03502e6056c03e84a9093d0e4e254873c862f04248428e6a83ef012c7ce41e39cda0c5c74195d3021239ac0ec85e91ce20c5c74185d30bd239c403381091cd6023481e802d004e012c0fb80db01ba1d1440180bd0ed2133c73e83931cfe0c5c74181e31cf203d401a819f0ace138430895950cb1133e1c98e7f062e3a0c0168027009607dc06d80dd0bd239c403381091cd60234086903d01ea00d42ed84f31cda076405e8745226a213c3b488031d0224dc00b8611092619742c4819e87270c5c74184ef005a009c02581f701b603742f48e71021239ac81e80f5104d0c5e02581e31cf217a47388109021a042c81e8d650f2246ac30883170d76189cabf8e7306ee082c8098781208a0a5a18bc79103ee2ac4343868b1aca012c084810b021a078c73c91ab0af639fc016802701b60374735903d01ea0e4c214842b1fce39d418b87a10eca133a558cd6500960424085810d03c639e48d5857b1cfe44445588e7c8af71894314857b0d7546ae3c881f703c639e4086810b006a3594a1a91111cfa2ac426d8e7e956300b4013804b03ee036c06e85e91ce20424735903d01ea13ac413ce8100ce02340f288268f2300b4013804b03ee036c06e81e31cf217a47388067021239ac046810d021640f407a80351aca1c1c35d8e8103ca1e44512ce7f09da209e05e876923551e4631289368af71c1c1c98de683ef1e442f48109021a1f8c27b857b03ee205e7558de483ef39ac27b8e7f1d0215bc27c8e83039e17bc7368e7109f239f42ed8ab103ee56a4512479183c639e43c88e77071256623c8c4f7021239ac046903d09d217a47388067017a1da407a90e0899f46ac74041e3821239ac07a8791104e1da40f184ff21c1078e41387690f221f8c0848e6b03c60fdc2f48e71011a0434085903d0066359440b85cb222239f46908e731c6618443148e811cfe13c42b784ce9a43078c81e80f5006a082c95787d5033e13ac3c085671cfe411441cc4e10c220a5a40bc7910fc6042473585e91ce200d4085810d102e209c3b480f51d02422c735893700ce18443148d211ce5205e6b28e8109e213b473e8e7f0aa7577440b8552904f1e443f181091cd6078c2f48e7100ce0234086810b207a00d405e8e811aca13c473e9111096e491a3f1c027005a012c06e90548f23042473581e307ee17a4738810b207a009c016803300963a0c3c880dd01b613e427b8e7d1d0239fc2ed86ff0ade48ec41387e329de20e43088e331ce548ee74084f71cfe15bc05a87cf0b251e463c88e82a32f53c42494791821239ac046903d03c617a473880672ba61d144018e810ba61bfc81e94ef0c22042473581e307ee17a47388067021640f40198e331ce6082c3c882970c2639fc957803509d2136a3c8c08d207a03d43c890450ed241740cf84f309de159c73e8fd71cfd38ce92782a48bd3467c086810b006635941378e331cfa17862f085e90d7538ce6b2810d021600cc13785df1d06172c0848e6b232e41fc6f284f301ea13dc73f8e81089612bc719848ca32f009c016804b01b6574401680270096036c06e8d65021a042c019826f0bbe3a0c27985cb021239ac046903d0e3642160f28e80a07b00cc6b282db207a465c741925104de4214734810b021a177a842c02d05b6009c0259085232e3a0c019903d24a209bc33980db247639f407a93db01e23794af695139d7a3a02a3ad0bf1d014f6e01682db004e012c84291971d0600cc81e925104de19cc06d923b1cfa02cc7e38731258703c47368de502f212bc03e5251a07a578c73a82e12bc1465e8cb903ca47740f491d95e106a2421481e80351aca0bbc1738e831ce6179c31392c32bb948f6013802d01e2425a91dd03d05b600b4019804b227a3a0c17191d7905a39d2842d03d210a3a0c8cbc2e32bd54386740908ba35639fa842c4fb005a0b6c013804b01b640f401a801f006635949d190850bbe09bc34186890666107cadc8e748bbf177ca3a5085806a40f416d80f50066043429581111cd213847358e7f210a172c2f38e7d106a3a02842c26f0d12) (ReplayFast.packedGroup 6 0x55e0ef91d482a703cc25c4111a03e39c2084c7790721005e18083031ce24b0473c4011822239f4add8e8102a639c400890372bd5004600b8e6b0022055c1bb803302a639c417f826f07ae39cc04785cb021239a40f481111cfa14fc032903d01ea40cc3a387db2bde0814a818e6c82af054c738801105fe042473481e9022239f429f80171cd640f407a81572096023c14b4157822239f43f181568023054c73881111cfa009c016804b041e004406e90371cea12e417981579d06174414840119cf209840888e7d01ea0424734820f217e1d643ed875302a639c40f4853f002e39ac0878065207a00cc82595c3002239cc24982f90b96055c1378e83073645c437186ff1315098610781111cfa03d40848e69217e1d643ed81531ce207a429f903d04ee081473a848b206e0044825420f82a639c40848e6903d2044473e853f207a0ddcaf18e751cee40dc13d8273040a3794737804100f61cd4130907d0fb6172c875420584f612bc6f241539cda081473a81111cfa133c74185db021239a481e8e7702a6038c107415383d214fc0a944cf82ae133c7364157802e39ac01a808f012239cc0ab8e7e899f081473a82f70fc6042473481e9022239f429f903d01ea40cc0bc9503041f0a0c6f24205a06e042473481e9022239f429f903d03c317540a9415789fe18a40d884e082a744d4a798492802f044473e81091cd2019481e808d03c2054c73880171cea055c81b85cb1d0214fc27887470fb6465a00bc0171d06009c016804b05ee081407980da840b005c27d8e8282af005c74184fb1cea40dc0848e6903c240f4046806502ae1d1c402905d208a054c738820506f239e41bb820f033200d400f8027005a012c74084ef1ce6133c0a98e710416044473e81091cd214fc0f0903d006a1bf42ca85670ade20e473f44ef822239f40848e690096005c7418e75041e3a0429f802d004e036c81b81e1207a023403281570e8e201482e876501ea00d427786fd0b2a159c2b78e7f0c521382277d2830c52422a267d3a31bcd08160888e7d2b7639d481b8204841f40dc00b8e8302a639c40848e69022239f41818e7906f256ec102401782a639c40848e6903c2044473e903d0bb613cc00b820f1cea40dc26783790af639e2107c017022239f40a98e71021239a417882f51ce639e410583790a8e3a0200bc1111cfa054c73885db021239a407a8027005a012c00b80dd01b613dc74088351cfd005e0888e7d09e6054c73885db021239a40f0808d00ca40f43a2874720321f6c26785271cea13bc1078de5002e001c249814d1061149e0848e6902a639c473b81111cfa13cc0f0903d011a01943a290190bb609f49258e6e899f044473e84f3021239a40f0903d011a054c73885db10990a460888e7d021239a407a8027005a012c06e80db09ee3a047e48e7e82a7044473e81091cd203d4013802d0066012c0a9829101ba40dc73a82f3210e12e413784f71d063a041bb8e7f0ba23f22148c157021239a40f0808d022239f481e82911d0639dc13d8de50ba21c6a148c08d021239a40f0903d00ca054c0ab80bd1f8e044473e80f500660c04137837728e9055e08895bb1cf9054e0cc81090222054c0cc815705fe0a440848e69022239f407a8027005a012c27d80db1cda4b0c078872b1bca1d3c0bc95128523044408487e302a508160888e7d021239a404681e101ea40f4148904a82af06640888e7d021239a4013802d0096054c18087e302ae13a406d92c301e603c4736872b1cea37943a78fc302f20ddc8384157821204440cc815306021f8c2e581091cd2078404681111cfa40f473b827b0e3637920a9d0df1d4217ac35a8112822304247348065207a35940ab84cf0b96054c1028e710bce3a0c0888e6b011a078429387450f4a200c2f18e792bc639d434695a307fa196a2f1c1091cd201940a98d65099e081473881111cd6078481e808d0a4e1d14401905d0eca179c74185cb01ea00d400f8027005a012caca93a30bc214ac32c86111fae4382293c4cf040a39c41358027005a012c06e90968223043c08885e0840b04247348317005a0424734815706f239e481e84cf0b96054c2bd804b040a475a1c9d01b0e79081626782050bba178c280903d206e054c2e585271bca4abc73981091cd2055c1bc8e79006a007c013802d006635941eb92e51cd6127c0468392840b40dc0a981091cd2055c1bc8e79040a3a0a2bdc2f505f639d47399037255d149e0ab81091cd215ec02584cf02a604247348e6d03b648f42e582f504d60bec73a8e711ce640dcaeb415382a637940ab81091cd2149c2bdce7906f2154e83f8e708a4f054c6f284e9004e00b402580f101b60c0caea4153821239a4af68527016a02e427484cf0b960424734903d01ea00d403e84a9093e14dc0a98fc70f0a39c42f395d48a4f00d427480f501720424734872b0e9e054c29b90fe899f00d427c84b709410a5e1eb8e7284c340f47cf8e73011e41f20abc4f9021239a481e8035003e012c25b849f094214dc2e581571bca48f40788e6d010e076c135817304c239c20abc2971cea00d425b849f0a4e14dc25081091cd203d474081e902ae3f1caf690370b960424734903d1aca1e1473885e10bce043c7418e6b09ea4762253d1251cf50c5e0f48e80852f042473480f5006a0a5c17982f505e2)) (q (ReplayFast.packedGroup 6 0x67e31c82a3241643a20aac0e7202105461fb8fa882232c7c0cb41098b36202206ec33b24da21047d240bb8c760a7c31940b98c82090c950404b82e604f4715401781ce0a5a007c3ef087d003617b8695066d00261f594cc800f31ac6398c7518fd0016241868709fe18ca001c003000e39c40028e7905c257aa002c0071ce2578c0068377000e39c400b8e69052237947368179000602ec00480dd1cea0b8c16e80051d0639cc73e8f9f2bb2172c2f28e7f223e18acad3400d802e39a41488de51cda05e4001800901ba003473a82dd05c200147398e791cfa12bc03e83d70e5640a47354007800600240608f24800b000c1708e7905ba39cc1718e8305be39c4ad58fac8007000c148800f1cfe39b4add8e7d002e39a46f280071ce20014395874f204e12dc7e091810a6e172cae4882a801f13b474040059cda001c73880171cd20a446f281790012012c00195bb1cfa037403b800f096e001473d8fb51bd2172c29b87851f8e20aa003d5cd002e39a41488de502f2003473a800901ba41ac395878b0172001c73940b98e661e9439587dd001a39d402580032b7639f400480dd1f3e3eb42e58e830d1a568c18a883b08560a9c73c8ad312c61bf430886568097000c1bb804b1ce2005c7348009052237940798e6d105239d2025c3772b7639f405c80171cd2002406e82911bca567473780f31cda05e483581512072077439591a70f4a1d3c0aa853700963a0c2f384b72395012e00480f31cea39b4346883b04c1000e00b8e6905223794af6800280230d1ca6d4003833e000a003c2092361000e00180071ce256940068e75002e39a400480dd052237940318831007600140218041205e39ec73783770021001e00b8e6905223794af68003002e39a4ad28317001a39d400b8e690012037406382911bca018c4038741106246cc3958783000e14dc03e825d095212142e584a51cf9003607980088007005c734800901ba0a446f28e7903ce39b40bc81112bd6005c7348e7900060034738837903c1003600680171cd239e40f382911bca018c00480dd0006201c395800f1cf6012c01d80411cde00461088009018a030405f82911bca004413785cb0072514c2278e7f108a39f2025c00d002e39a473c81e705223794031800901ba000c008804b072220c2007c2911bca010c0f14003801a39e400b8e690006003c0848e6f03c61cac813815b2b3a39c20f1c00901ba0a446f2801100960e4403b41099cf2003473682911bca005c73481e700120374008804b02f210b483581090e6100360068e7882a3054480e906a801b0024aed81e3001a0ddc00b8e6903ce0a446f28e6d02f20544af3875683c70ddc0f0c00901ba0a446f2806301e639b48908e74802f002407981e3002e39d40f58e7103c614dc74082df09e2083c00480dd03c107ae008804b2b36467c0b441e38022012c1cd419f841e3a0200bc54d1cf9002600b80091cfa01c40cf81e31ce20b7c1488de5206e018c02584f903ee227406d82fd1ce6023c0f58741255e1cbc2e591251f6a39ea0f5c1f7001239f403884f90096227406d830303d507de0fb8e7f01223a0c0048e7d09f2005c0cf81e31ce20b7c1488de5206e018c025868d0ba63e7473c81eb23e244cc42683fd0f3e568a0f5ce7903d63a020fbc0091cfa419c0f185cb242a078c0048e7d033e3a0c0fb8e79002e39c416f90371f8214dc131854d1cd107de0048e7d09f207dc00bc2d31cd2002473e8071033e0a446f2804b2ba63a0c74084ed1cfe40d400b8e6c85a7002473e80110096566c2a6816a8013002405c82d28737566c0b54009852237940cf903703c639c416f85d500110b4e0cf81e31ce20b7c1488de5206e0b4c2e595bb00110b4e0cf81e31ce20a446f285d5129220f474041e385a60be473983011d06067c81b82911bca1a34ace8e6f2092078c30886130f4639fc3979393094d0b4e037804b206a39fc1cd82d31cf90e6e037804b09f20e6a169c2d31d010e6e44e80da85a701bc0cf82911bca012c44e80db09f63a0c2e882e3041e21120f1c2dd2b5d067e73a819f03c6227402585d30baa3a0c73e82f705a5078e1488de503c601b403780711cd23aac7388e7d095e39dc13e8e6f040e010403d872b0fa2409c12e80bb2bde3a021c8d5cf1cd9078e1c88e83113a0a4402581e31ce20e6c84480db1ce6205c17a808f0faa39e43c195d323a63a020f1c89d05223794025908703c639f41388e6f1d56101a0f1c2f3113a078a203c2911bca12bc02084e90022012c03d872b0fa23a0424895ef2b7e56f21cdc2ed113a0a446f2804b01b213a41cd8009105a39f2004c4af00110e6e1488816872322740258152852f0b8c3a04291ab6e568414b8e83113a01ac078804b052213e406d8e6f0aa61a3416d90371cda174c103825d1fa21e0c15487a31ce620ec17d8e78852f227403580f100960a4427c80db206e39b417e83031ce639e421695a10f1a39ba148c0f1113a39b4035804b1cfa0a4414b8e8309f6036c18082fd060639c47398e790faa1e0c3d18ebf2b950a5e73e868d2b4211fcad48fb2852303c444e806b009617542e88e711d060c0482a426187ae39e2107c1df1cd9077673a95ab1cf2077404a92e083bb083c0ee8377206e00441a684070f7a1e1c39790392b820e54734420f82f256fa102c5a50b8d) (q (ReplayFast.packedGroup 6 0x264c296c34728810ed6296817300da01ac013801b24fe04ec93e86c1123a034c06880cf00e201bc28486fb0bb610a42be8845127e0ed435890cb0b0620e437f8954876b0344060806f00d600ac00d8029274a0ed414545db8a5a05cc013801b24fe04ec930806d00de01ac3de80d3072e3594a4c90bb22b615f441c85db132114b60b98027003649fc09d9097123a14242be852d22b624fe2c1893e8a5b01c4037802b004e1ac435a852d0e1217c49518e611fbd41c683890a392ea160c4a850978aae2472845c3790d3942262ed8fa8a10b01b4035958ea0ff0ff4422507980da01ac0cb8e2b277941c693c855f01a2033c92b8429120e495c038806f040223a449a83fd0de61b64a8b892ea0d71b8c92f490b80e201bc2d5867125f1241e4858583120d419e35c852b20c70a8c1ef505d8d8e1b24479505587861e1a825c1fb20b603940c150498d7e47349725045806a009c7fe90b72a41410e850847f21353fbe9ba8d312616350a797c6f708853cae7f78698867b13f419e8fc09d4b062ca7b4bd385523a923d3c6c717a511be3e987a708dd13ce03484f320853ca67978f2909da3caa797c4f109d63cba81ec6bb0a5714ac29480389f87161c647409f813e1f4a413cfc3104d40e673c947700ed40de03d8e7f007e000a27fc4ff295906c60d881138a56044a817c2072b65322e61f8c8b08d232b2815c3e307b140a62c3858314f9407e61e858714fd2a5e54b9336a03b0a444de812513b5406e2c38c92952f161454b4ee39dc6000a809cd411a9217dc69c4851963a2c8c2fb8b1a80ef00fc071817b00ed2136428884c938719044e1946724153ff61d2919a9ff30edca3f4ff5a0c64b2a7f5c6b30d6e17b23c8c79108613f9e27f84d89057090c19393cb225e20aa7ebc585150d3e7604982ce93873e742e0435d86ba270c554811d16ed2ad62be8ab49fa300b409c4c0b83f22a920a0c0350046050252eca5d0b02161c6054fc997fe181c6114fc38cea448a7ced155049e17227abcfdb2b0d3d4e254807a99c32a1c3038abc94ef1604670484388621f143e387ab1086454a53ad3511539297653b857d14e926fe4df8a5d023e04745ba49bf943626fc09289dc9e4b2b242c28d008f3b4c3c3ce4f218b0a285278ac6b706a24fb2173c2eb05ce3db2783d22d0ae505c667685851579042e08581709d7f146c2c4854097a71b243618bd29d574e9c7f54de983b237a2249c24709251dae0ec876a82b70bac0ad4e8583b63a12750c08f2a4d12fe31e84be8cc718dc3314e69806639a2194c3ef0651399e35a8e66852716dc14945478d52151a1cdc6e507350036079800c88bb16ac22e4e87aa6e5502741c0df2a0d3a0619590a29cff00f49394e7d8dca535a73dc4ff23b939e60db94be9cef18dca5c4e75875a5342012c03100491b4637686d08a4f130c2934e738c7243a2738c6372a3d39be1f992b097bf0fa45ef4e6d86a24caa735c669292939a600f93b89ccf14a49ec456d8d9a15b2726c0e52255387600f9078804b007401247ed8d821fb2368c6c30da1380695d94449bff18b43198501246937f6784828a9be3016c7fe4de981c2559a6f3c1ef235110d621a86fa8c530bf43149140893f12dc7dc84570286127a41ac2ed10693796255958a9acb1ac47ab45478d5e1adc2a34d47889e40aa638c5f918e134863dc837c98ff0fdc7f84c7587864e6a639c3ef0f0d31ae35f91fc97b31b64950827324b12c7e1fa956295631afc9434a3da8da4af2512c23909c1270632083ed06464c5a4c5c7a51f3e0f62428c8511a7a19346a148518c92192c69d484d9a8235243238d46908b399c72848399ea63c840bc8e58873f0e7c0b4483589e6176c42848318ae613549a680da90570f9c16c48298a121592413c6330c5a0bf4343473d8e7a28f47434817829a0e02403c6710ebd1f8e02e8fdb027d1f761f481ab26d51ef67a08f1102f238f23d2c2ff04dd1a5e0f784288417082c34b47a1868a500a3c8cff906f9081631c82048f1b18143018c828f1732c42c18ce88f0f0cbc221478383b607fa349c6930df51dae0bd94c28ed304740918a748eaf1b7c33dc67b0e1111ee02e930508f51cf604d8a3d1e0e0abc78a473381360aac756471ba216127a332c021006604ea32ec137025e37da32dc9c10cb6047c09289d88cb7285408e8b6e8caf1924a0d462b8dbe1c32309cdff1c020aa46fe45e989ee13622f2c4ed235d178e0e9805503a1041e08393008b8f0f9c14f956117b24c522cad09d286a0f62126c3bf231107768aa824d03b915ee08181b28aa704740be94131fe5151e88584a2876b18dc31d8336800f001c70e83b50c0e180469443b59c3a34d42db8e1d0769149e0c8957a89df0ef485a44e1a2aa171216bc63b053e0f9c16b424b826e092a267c137002112e6a46935f22aa482c9e144a7a43a3fd497f449b8cca435a249cdf10f7512462e285c90d6e1be41b943a78b464f9209ac345074e04d41b8447f87ea0742203c49925f90e6e2d6849b0bd50e462e186f921f10c5e1f8823f2a41092e125801085cb160c61d42d398760ac62c18c4a852f00d4011813885230a4408f812314b50a46552811d16e5098e37c843a84c30f8c21e420f87de10f20fbc63f0a2107ae17292ae83cf0fc41a5812f22e9078e15881e1a14e0d620eec6410b8d) (ReplayFast.packedGroup 6 0x8d40a6815b0b0605220adc23500c205d40bc891d00d6009c00d813f293e38220a4c3a511d501861da80cf0bb6199c2ab872110921c9442087ab046a14640a6825b11de0e9446a80610242060c020835e80c30aec48383b5019e176c33385570e42212c3e5825b046a14640a688ef074a235421888410f5608340ad90270e561e04219886312d20524100807100d60184a5b8717090e38ba12dc2350a3205240a685db0d8e0ed406789070cce155c390884b0f96212439288410fce20fc15d82010a2a096c091877b0e5a1fec952815b0f020d0c2e788368ff7033c3338557120e176c42e87208ef7241c2ed80cf0cce155c390884b0f9610c448382010bb60aec06786670aae1c8441f88410fce2124392884b0f96146411a814d04b6048c1fb877b0afa236a3bdc91d076a176c37683c9107a1d861f4894484b71b1c12d81828a33033c2ed89070cce155c39088410f5620f44ad851911b2048c2be835b108625f419c83f72961096e8a4851505d64a9429a825b0866010c813872b296d1cb64c283a524c51c863778fa50d8a261228cc2bb046a176c1da8907074a422c47942bb846a176c33380cf00e201bc2ab85090a3205e47a182bb1e891466038806f00d63904721853f130a17f44c342bb846a0aec33385570bb6033c10081e90a7e26144ad86c50dde21043f38393022a048c46c8011048e17e44bf43938afa16443ff904121b2122c28c8534857701c403782bb02f23d0c2788f44857701c4037806b1c8613c472042358cce176c11a85090bfa226211ac06f00da08d477c80cf00de01b403582351c1e01c478989070bb6199c48e83b50402009c00d81fb03ea05ec760855710aa04fc4c289691e0a0e947d286c70a2a010447e883f0afa01ec3da87ef0e560dec2a187fb07fa528211ac5db0cce033c11a82bb0aae26144b48fa50d8e145441f87ef1c7213c42a142bb846a0aec1c980cf120e176c33382010aae26144b48fa50d8e20fc3f78e391f0a416a1e5c23f00210e4e48385db0cce033c10081fb03ea0e4c2ab82eb05be26143908fa4857708d42ed8667019e01c4036806b1c360f2c2ab898512d23e943638515109620fc3b087ef02fe150c08a84f105750f2e2ed8667019e06043b0884b0aae3e944c242bb80da01ac6a780711c3608d441e8201120e034406081fb03ea53d40f582eb05be0bb47088e171c26387c1e586930576075211ac07100da01ac11a85d51c3508d648388af03f60ed448e807100da009c0bd82350082175476488551e1908d6100807b0e5a1dec2ed891d076a01c40368027003617e42ea8ec9027e0d5c42a8f0d040e08d2457c07100da22da2edc5db0ccd20f63338557115e20f444f48af923a22bc2c28878915f199c2af8907019e01c4037806d03f216144b4897512b622bc77c88b78baa3c02457c9071f4a212439280cf12d21b14431891d004e006c09d83b5040201c4037806b029a052447783a511aa487c988904b1bf63b5476f8487222d199e067891d076a0804483806f00d64ef449786670d820e941df88e912661b4c457924d03f21a7482d930707ee0c1449a83e51d62255414348af876a080433383bf019e24bc1f988af040224cc63585f9125522be1da8201019e24bc33383bf126617f44984667819e0ed4100892f0cce24741e4806d249215942be86e9242224a2333d2c5123a4ef4100802700364a444749249027e0ceca1081230f521ed4333814d0ab2249a333c6d300e201b49358380819f01c403780cf0cce4c2436c85f10d6a492410085850afa225c8ad892891130cec36783fd25fe215c42c94490f561ee482b837e8ccf033c2edc55f2145033e06788890cce176c03780710bde19144c48fa907ee527448748898402241c45786df24b62224495855712fd22be03780710bde191406980d121961b9c37288f329be2622444c8890c06155c4c348898402249c2edd2b52599033e067866712161b7c92d862b1e4e0fdc4838fa510961f2c037806b0bb622248018286911324741da86ed0792241c11f8889133a4e7c4624889876a1bb448e83c9047e241c1498603115e23fc0fc869c8bb7247444286031101033e03780710bde19144838fa5107e3e9c36380cf07ee52744a685db29be1c042c488f511de456c49f45db92f224741da86ed07920f942c285db116d033e03780710bde19144838fa510961f2c41f87ef0f6a1b1c37685cb123a080406880cf00da01ac7d48889132610a4482814d1fe2385c1bd8f230d46150c2788f85085d264e48e806f00e217bc29b80d301a21b9c41490ca92e3091c7ca425f89e2097a44cc89912e126462fe8996929b1ad4358807100de17c244cc583129921ce1fa864125ad20f62c18898876b0ed441e891d10f12196439858710c92246448858711d5255606886fb057e1c3c3109140923b158448e493f8b0a2242423d5b10ae50aee15d8336908b077c0ff483d876a24742c1856110e50ed61da817300da01ac013801b027e38aa1dac91d120e0344067806f00da01ac3de926120e20ed441e8979108a23bc214907e908b01bc036839729320fdc8448968907b20f483588ee907b3e8c4238723108a155c93084f110c601b4037806b0f7a12a44ad853f0a12385477e897101c607d441e8dbd0d1d2116036806b1cad0ed6036806b076a395a2edc3f70afa)))) (q (q (ReplayFast.packedGroup 6 0x19b225cc01b0971229600d8bde913f006c73748998036514a3d0c01b0f41225e00d8b949123006c94a480b8036202a446c01b2445221e00d9430910b006c9d1488380364ea2440c01b241521f600d91a890f3006c8da432d80360cb2337c01b0cdd21b600d90b6847b006c11e40db8036036a435c01b1f5500e600d803890d31984384483d891a09341f491e5107921761f4867f23060a4a41ec2e5100f006c7a8932d232509360f5824d092729f42c38c36849b07ac5fd886907d24b5c6298c4d049a2d2424994fd10ba2bac5d0822d061a43142fb83f7100e313a249cc370afe20f4625424d986e0fa496b824d0c86211c249486983d6314c626860318a921962bf8c3690c7049408f89ce90bb107c9bc86210ebd211e72382cc908711ac4f9483da5464ed48db424d868e093241ac347077a46223ffc201228907ae24683e905ca3d440d5915b254607ac93242e58afa0b923fdc575170215da3f6c3c30ac912362c2848c8fab454438447d38cc21c2415d87bf0d624a9c73b4389871253a23c4c3a318a51dee2c18c448e6b3134396c58318791c8636083450e35199e2c28a828c4b180c5b845db876e0fac8c645cf8c7e4912295c6370cc224b228cc6e30e1113fe019940e892715fc625448f856230ec2be8c36856315fc158448d8b0629ea23ecbad1e162bc2219c3bd1f890b3600d83e503560b348ad813720cd0e8e2c18c428727315484c8c6c86f3006c29594cf00710b361f2926e85771ad435785730c4a1c2212dc6210e1d092e95193190c463f7a106c6bb0403006c85541eb8a5213fc3844147825a033a069c671296503461258060819f006ca2540c18c6e52ea05ad3950d4e1ac4207862b0e1e0f8c423916480e31594370814328b24842037c67122fd01b631d86fa80d7006c512406180363f7c8ad829b0a5500ae00d8137252d00a6080816a804f4b1c0b5401b80c200a41e280290abe24740308029004e006c015820110da49fc09d893b125e51fc81f89310bee24aa015c91d019d00a6015801b005211f4030801b0a32009c036813f076e01bc0358247051101b6030843307de0b3419180c100364eaa014c2cd0052006c28c802700c20edc09f84330646030481694728053096c25482cd00c20c8c068807100de01b4035802905760e4c7e281471e3a3c4470a8f1b088e1754021820d01a6242c1528f170faa1e2481387db0e56123405a807a81a752d4038806d1e3a01bc78885d500d6385416680610662034c068868522d63bf4310861f1cae3ca40718f1703be07aa106c2cd0bb6269a0a3c07104b601ac16682bb0726018424984a90662034c068806f0b9e394c72a8e3d0baa111c0a383a3106a0834a4c86871cb1051e035806f1c7a01c472a825b095210cc0da814d06f2051c0a5848f1ca21f4c3ec876520321f5472483d70336388a2e7c06b072601bc03687bd0726018415d84931f8a05e42e783a3028e0534219820f059a0aec1c986c104b612a421980610646030400d908524c2010c22385d5091e1f4c3ed8e4f0e6a3d2473f83d71d3a43cc92045cf859a52642ed877a87470b340308331120623e430188fe87270aec28c872d110d0aee00d8519004e04fc037806b0512089493f8519110e21a455182ba84b7146412d93bc85770e8c435425ba612173c28c806d004e006c93f8115027e15941c985370402498492488e91f46210442487e70e4a0aec12d44338cce155c21946678a32009c00d866702721fb493f87ed0e42146433387fb0747528c030806f059a0cc428c807128d60e8a3fdc87d0d8e1fec43547ed8a321fb443247fb90d20cec90f90068fdb1c8403083ab20ba199c44887ed114a52a446c47ed8fda223406e889e8fdb52a42c288d48e43006c01385190cce04e406082cd00c20c8c0538887119622cc472811d0e42000a333c061076e199c1a391668ef70b340308331135226842fb89a68e5b14641668061066222141db806f00d6180c144824711011c8604e89508ccf1464013801b0275176e12380610662199c2ed89910ccf17e430189a48bb70184198824713391466166806101a603042b09500859b0b34030806f00d60f0c14542cd80de01ac14590a300c20eac035806f050e1464333855720ba1bbc41f87b5059a23544ad887911de0ceca548ff10bb6227a166c5190aae417400d8667004e04fc112806101821cb41f79473205a0b3437d86a70e411cb637788410f56487c2c2835f11191c8628c850900c20894038806f07de1bec35486bf0be21c84551955a8e4323e42fc88fc8ccf0184037806b076e0a2a2edc3f7001d0e4ea5183928a334c2428c85cf80c2080492483c307560edc9de88e9119e1b2406e857d2952249c49491b92499146603083b5086708044908585112d0ed61f784428747221c44285fd11050e4e030806f00da0e8c6b287ec868718ec31742c182f205d46a642bb82963c7c0ef817c84b701b40358e5709e20e4a11ac09d0571083603083a324a9056e0a6833b26ed033e013801b027e41e2030c061123a3a2a030c83d0cce24741da801b046a155c030817502f24b24067895b0afa25f40ad83f324e206aca9281d30df60b042bb415b923a009c00d8149827e49c2067c23500c205e40ba82bb019e24741da807100d6009c00d814d029225a447783a5027e17547034149876a) (ReplayFast.packedGroup 6 0x48944d285851f4a2864424884b023a07e439287cb2622416c2188183045e08b417092849207158448149698352180c3038969155a316c2b086031442265c5bd8a25a44a334c4dec123133b1bbc9889007108216ec35192b692d306a43018969133a26f40678a5a937b180c4de85bd154926764ce81a9132e180c4f9cb731387160c5b1499d8352265c136899c934b27c460d85bd8a2a048c3638fa510821f9c2de499d8c061b9c4e18fa5107e267467f834d07d20ea466f81ab13492676373899c93873e9442087e70d8e180c28a857d0b7a04540919271144d16f62de931092d315840d4860712d11fd62c28b728c4b1b0c373946b0bda120432285410fea4a6a2dec5bb0a6906a631285bd0c4a06a4674857d136346e468b46259362270c3048624939f155c00349c3835218244d88a7f2a8615f48dc8c5e9363155c0d444f38b121b1c7d387ef2536174475f41a989e606a42decabb0b0a33a2279c5fd09e606a455b86ed0b0e3f4a279d31f09e51026557857f151d0986204826089e70c5c27985bc934f0d344d383a08b7b06a45558585199913ce37386090dda1b1c279878d04da16f43048c01035229fc376878d13ee07e41a6899120b60fdc18683a115de269ea2f924e8b7b182460083b10b791fe62c4851b07320e741fb814528791ca637385130d6a1ae4a3583a1090205142a245718b0a15f455744f384da1b9c0d48561019e112c5b68c151426488454f8ced03f23e949c8899110920ce41fb8725074205140be40cf874a033a268c58514ad112e2c28f6686a30d44a4241a98352112c37680070dc62274386842509a1112e0d486ed000e1e2c368889d0bfa342469683ad0bfa25242548c27134e34542c4856114523e944298729108220fc42583f707fe10043fc87ef0f960d34a578ebf033215c47f0844b09e5269e2fe8c27130e26420d4c78b0c121b9c13681a903d615844ce44d18e1a109c43544138b06280a0d4c26d0c121bb444e81a907de0eac21e844307ee1044209832f01b60eb43c68c5909a2317c2c48852875b0fbc1d589b1087906a61d68c15075a18244d3826d0dce06a41d68cec934f158462643ad8dda22741d68173134e0eac107856513631044209886a934f269c4d4c5831819269e0b9826d0dce26840d4c1a907ee26420d4c34d035252ba4d2d321281126862c18cb4875b182444e89a10756083c1da82f508260eb443589f6875b0eac1078413076a0bd444e832f01b6265c1368609075a46fc268ce670ae6134426a84dc934318244d08c010ac227ba4d0c26d0dce26845188a1f0d861bbc4c8883f07ee0d343b083a91445268630486ed076215843c685bd93220fdc2de499d869a0fa49bd841f0353517c1d041138352044a4cbc6e71d260fcc1a2889d1ffa41141d2952104da21b41cc839d1cfa50e24c3c3f70ec119ce209816a875b09b437383ef24260eb4042956d05120c8c33986b50d5216bc8598e9502620752339c3ad010a55b418e826d0ce6261a4c9d1c7085d26467ff884b0f963ea44bec68d085d0c5e20483ab0b79033e7e28245062e0f94360834d113a1b9c136839d1c3a033c474910b28d500261a2800912fa04041ce49878dce17b44c3946a931351ac8859480930f125c34249859cda50ea4bfc26d279d19ce44e86e704da55b42f6831d065e19cc4bf841301b525fe44e828b072e0cbc0ae80da826b091409a497d910e532a4bcc3e726cd24ae4b4892a92eb0edca2d83471faa08dc12285db0d82041c4ad88e50cba16ac096894c92d3180c62185832a85256e083935c92ab1494472494d868e0f8c7ea83b7048a3f64a2d8945820604ea495d01f059a24ac7ff88410f562e946268945129a4d845a649518786110a4a6c57d24e2317a4a2c347189a16142be8a7f18be4fdc8dc85648e930fdc29642cd859a407c54286258b0a550a166c2cd0e6a24ac49481eb0c4a3ffc420881d0f5606ac01283e922b63f7c95186b9051e1314a209185226e09342f1811500363fcc5b0448f82ea1d22166c73503d60094166848e8c4b1894aa142cd81a20b34149493f8cbe45ba49ac583168d24ce0ea867f149124c62c189f2925f077c27a8651125b07ec2be9424925707acabb4929aaf22e823bdc77b18a9249e2c28a8489271234249478d83d631bc3c68c80924b19cc33a80da924319cc92184fd2245154e0fc8552923b0f0c946490f9362161c4f9490b8dbe4e52483c319064a036a482c0c50602021c14349038b0e310a02cc1d500b20b22370c2010c6919ee370867a82b71b540ad480785120a1407780868fdb424406d424d83de07420f5c24d21e207aa299c8630a6507ae126944f049a31d40f58c4903d627d462a86c7049a315440387ed24262d2453e94a9174122ce3328372907b0cbc45947eda89e103c3f6820e900f0edc9cd424d849a20f44928c370afe40a44038c4a8037006c83348ff803640f247ec01b209123e600d8df091eb006c4e148f3803637fa477c01b1e2920c600d883091d7006c6f3445f8036117a0cfc01b033d138600d84e083bb006c0ee41078036041a474c01b1bed239600d94468cbb006c32e48db8036402a24dc01b0935236600d903491ab006c8d148cf8036531a0a9c01b02a5232e00d9590918b006c8aa48b780364b92459c01b2129105e00d8416915f006c9dd466d8036)) (q (ReplayFast.packedGroup 6 0xe121cbc26d07620e5c0c5956c97fb0e941a2824722122a325efc3f7041d28f630485fd0012243c5a74989848e54824bfcb73121f0e941238fc489cf0c8c1da439989ce18242fe800902ba0e644878557189d243e004815d0732160c2ab8c3e90230fa48cc44e78012243c0ae839912fe180436286ef108220fc40e8fa7147a33fc67b84e7102213142b58988947b160c2ab8c4293ab28642c18a0892ff33c44bf858523722b024c4d11919bd25fe4c48cf0921f1ba435f889d0c723e547398bfd26be0d3446a47a18afa313a1ccc6e90d7e22742d1826d271e25fc92c8e7d093a44e43d088db120a18e41cc8684920b092411c803887330bdc9ea83991209236e44e92a126be092401c47a18dd209b492c849d271e22741d890dd11b654441248f948b9315f49134497a5ce170a1cad1ad25c617121c6c5a30dce1afc92c85ed092e0e120b1c38d02c6009a1c2c6e729125444013953282bb14240ae41618b0e29420aec00928d228f42e482490c7a2f7c9af889d0a1e141c487869902c20e14739849b1fb63d5c1a680810f4205741d88a8e82bb27540ae83950be52756376839704ea065c2b2468989261804ab74385801251a451e863d0b920924487869902c2141ca1a868901aa09a41c28fdb13aa05ac88d818b051527563768c3d072d0e1637685c10d6e1abc3ef856482c3141c28786bf113a1ba461381611876059404380db118a275494783852209243e2838009049218f45ef889d04e209fc13e845f187631249478f57185e065c025890e98931adc35788c502c60e7261dc167184d17260048a3d0c7a17247ca947b00a630ec34c82870a0e51ba61dc0090c7a0c7c19985c90dda51a451e947b00a62f7c7ab8453113a141c7da80db20a230ec61ec3b10ac930ee61781971c56243a617c6ed02ba1592613c63d0a0e114c8b984a11f6a4572610c08507620a325fec6bf0b4a44e25efc3a5068a091c7db85c306e2169c9d04b95a6520b524ddc3f7086e4db47d4490f921e180479089ba8f431afc44e88c511aa4a3a11ec23d0b4e1e825c0cccd0afa340a2dac5b51fc52df637184270e192dc668a857f19592d7e3008b4c9697112c5354aef8afa308a535ca6b153d2abe8ab8c14955b26e4501809d1391289e2c18cbc8013289c0044a93822a49c2542c585137b160c54849a7aade2a82396c5851375121e2c28a588013121c0048601189a180439640098012121c481cce50b0632b2424cc270c023002243c607001217e4200cc4f0627160c61f418396be160c5b7411983f23e9442587cb086210041ff88490e4a20fc3f788410f561b1408e914b0232060c825931106261a8c02091a520fa121c2c685408feb0c9c187478da3722df22a8c3e31525143600f902c884b31bc3008d2c883b178c816950e8837148c9a6426384c61a62203d305027a39a40d29406869f038c88f41518a0a05420d4c42501b5020620d841d01b50146a2f8f3480131b9c0d4889d04da020473e834f07560cc4004928d050a55b4028888d073a101c79790b2869f06a490b81a901020d3c1368e7d0dce534c28685510bde127426d91190f19154628681a901020d3c1368e7d0dce534c2a8878d9f9215f4394cbfb0c0e30522a8c66909b64462286c5510a1a06a40408fff10961f2c1368feb0e520fdc21783050d321be420d841d10151ca61368feb0bde1534a99450d8352020413685ef093a39f437394d309b614322a8c1a9010209b473e86450cd219ac2a88fa907ee22741a6953302ce189628780da8aa339ac286d11928a9101e35a855128d50e6602f93c4869f06a404084070cd625fc35a826d069e126444e905102a3143406d40cfa0122cfa040c1a9242e02045138151019e26f47d2883f0fde265c1368a850d8626f40d486e729a619143358fa907ee1ca41a689a72a66517c75583e10dee54ba0a8c1a9144e2a140d492170102289c3fa899702a2240a040c1a90102289c3c69217073209b43128aad0c8a2a162838a84955b3ffc41f87ef1f4e264c36186e71f524e241fb8fc90e5215cc2ba8fc128be526a312c1a90102289c3c68993242e0e641ab826d076218947e486e704da534c73380ad0ae51e36513878d151f1bb42b24a8584da1b9c7f585ed0bde1aa438d478d835209b41d8890307ee1e340c592da94a7294c52a4a7ba6722dda513c509035128964d08cec882355344da435199ae160c64f434f8cd2125c2f7408184da1b9c1d58331251a3e0cab6805101020d3c588825281030eac198956d1f06014413686e7113a0d444818e75010223a420894e101b526f65a5860716f126965a4860716d9265e5aa8607171905463228150932730843038bfc924f315c3038cec8ce728c430389fa873330143038c2e869f00cc1a783990ce60e72481c3b104da1b9c44e87df2aca0e5c7f5850102ba19ac06d845f010255b23fac3b104da1b9c1a8889d12051e763d183148f1b09b4ab68289060a08944c941a98dda1fd44e786ed0fea06a4303855b0c06155c3c689f918a61b0c30386ed137a1e744cb8926931315f468f47f58dda1fd40d4860312d317e467887f98b063f4a3fac7f912d206a430180cf0fe9240e3608345026a23a44c447f9862e240a312c51b0dce1fe42c486b70c49240e0d486030c0e240c62d85610c0628945104903835225a430386031206) (q (ReplayFast.packedGroup 6 0x1a2c40846d18f1a3ffc42587cb07ee3ea442984f50a6e1b4439089a516c2238446f8b3f0ca210c40ef892c921f18243c6881111df4cf44d2481187c6102c20680090f1a3ffc41f87b507ee3ea43228441277e09542f78feb2636446440594188f1b181c408472180121c844d285850afa1e3452b47218e42110246dc3c300120cc4a7287df15463ffc112883f27820a123efcbc50eab1614533472d8c0e1cb21d8c0090dda1f7c49583b10b9620445a687550da120460048fff10821eac1498811134a22362c28a509023298491b8aeb295628fa3efc3b10a6e172c00486071ffe1f7c41f8fa70da226944eb8b611666238446f8b3f29be4c1c49790768da3002436184410676401c3688721260e0ff40ba91e88fbf002430386090d861d543b0cb8917ca33a41d48a2c8eab0cc43aa89a5001e13423aac00908820cec19886c3200e003c91043b182e6172c00486ed076224ac1d6872d169a1c845d2472d8526124a1d8c1730a6e172c00486070c123ffc420883f10961eac7d387cb0762110439089a516c2238446f8b3f260e4bfc83b939703be15f4327865101ce5092390cfff107e1ed47d388410f5614dc19d8aa306b61b4497f907722da3f740f494450eaa492a368cfff10821eac60a94ab14f219a68dc8aee88832f142c28a67237215f45ea43b187860eb45c48be519d252ac1078aba875b0f0c198844087530cec8fc43998cd212742f743978d6a3c1c38443918b0615fc57e438d87ea2ac2004d31f00110e16055951882c752f4866867709b105767f1813a80af015c02d81d482b3168c92c844f270d04d61468387050d046608c85fd275904665a88601171d044e2c38cb8801305740048399022604640b983851f2a091c09a8b7316ee17f40ac8b6e826b00241c28f95048e044c09a85fd2676046400483851f2a091c0b9811307324ce40acc0091f2a092473986390b4a1afc44e86e704da4e3c0ac92590c8a113c7d488db111a0fdc0b19532870b044c1cc815d00120e142fe86090722243c5b7838d16910e461c28009022622741cb83a5068a091c8b489890722536437c8a3d0972040ca6a8bfc872f044c1c285fd072e2e4c2c28a5907522d044c8857d07ee1d845bf43a9870a17f408983970b0a296451e889d07590e5e1c281130c1200240ae8399071a24d21c2c11302ba00244bf81358012243c36841198226002408c8f95048e04d42fe838516de274c1d88158870b046461781350bfa002408c8f95048e044c99d41599ce618e42d286bf0dce09b492c8e6d089e236a09ac00902323e54123815d022627ca08cc11302ba002408c8159070a17f45b7813514290e165b981351431056608c800902260e142fe815913b20e941a2824722121cb20acc009026a044c08c83850bfa4cea09ac13502b10e160ae89d5001205740898119072e18041c283a902ba00240898473138605661d8889d048e05621d4c00907521b46089815d13850ea644e8247026a509c09684e0870b22745a8838513f10e5e44e8b8f14660e161d28247026a0566a138391025a231208cc1130732057400486e704da4e3c1c692590a021c8408c8b730c122d2208cc009271e0574a4586e704da4964280889d2912036c17b951107320e341d4815d00124e3c373826d24b214041cc872102260e5c4ed4113873200241ab81190bfa044c0b981591f2a08941c286d10dde2afc42087ab06be045432d83e924de4d1a1c2c009184e056608c85fd0732056436886ef107e3e9c1c28cef19ea333c324918727120fdc66d8761134d0e16368857d0dde20fc7d385850b0632dc65e8a911946261c8c34159870a044e08981190c1217f41cc800902b220443ef8a14902318e44088e7282b3044c08c81590bfa285430487df8ac2313a0acc60907320574004889d0dce09b49c7838d24b2522ca4489f50a02036ca8882f7072d044e08c87df185e002431c935f0bfa22740ac84b911de15f42c18585140a328c0898a908fbf04642fe83a902b2160c2b08a0489e7160c64c41598bfa1824189411382b204ac08943a98732057400483a9071b4e3c373826d24b21404a88889d162e1f7c1c643a980124e3c373826d24b214040ae948b113a522406d82f72a2218241cb893082330d5c1cc815d00121afc44e8b310232169431c8f9526be08941248a09157e33fc6698fff262220fc08a8291069a0ea467884f324e2337a1d4c6e704da23fc1d48cde941304640ae8c2f187e04641cc8c3b0c02057450480091f2a08940ae8b310b0a4c4454181150afa49c46314c3b823230bc0048f95044a0e640ae8b310b0a4c44560811502ba15f49388d1e985f0024613ce730c720e64408c6e704da24848989258823320440ae8c3b0906309c1ab839919e233fc4b7897319ee4ba46698fa50c0220fc7d484f307ee337c6178c1b02321d845524c2f82e60eac107813d05223622408cc3b184e057461788110b06331a408c12327223ffc19c8841107e160c2c2881d1f4e32fc4088a949877309c1c2c1730732057400486bf0dce168c136938f24b214041c24c2782ba309c61d8c3f99e22864300856118a530f637c84b8987730ec0ae8c3d1413160c2b08a08987b18040ae83a298770574617c5831971309e1cc815d00121afc44e86e70b4609b49c792592916522428080db2a220bdc1cb8385869a) (ReplayFast.packedGroup 6 0xf3c2468609020e033c00484550b0648c45dd8aa326d2089408a92a10df207440d585c888ab002422a448d820e18244e1447d8b062eea22ac57d164a160c5dd8ca715264da21e7c5850b062a52083c0cf0172041a1cdc7a90f6a3f72083c0cf279a091c06793cd08aa123490b8225257a51a431e8009020e0e6c23e86451f5202b422993330ae60ff49a7439b96ee2a8c5e7410788aa2274067921728d24f3424692bd00be18f42d186bf00121b949af8107116e4d540a0839b1cfa481c3228273266644646359455079e3a3ca6f8a64891b033c451848c820f4f3495e805f0b461afc3728106891b033ca34863d015a114c2b98a8c88fb1a6413895090bdd115606783ad8c7a0c5635f9218820f115445b40cf819e07ac30386090f16485c067c10700121bb4067892b1fde181c3048d371a1633a45f2899f13360c5415383ad18560ff4a6f865110a50eb65f283ed0646176c5c480dd12a228b218ac0090dda033c49586070c1233a42c2857d1576345c7ef915b12c6399a0fac3fd1de1033e06781f50c7e041c0048315075a2f1449384ef0e510eb606789a1020e07d406783150ad618fc193858308fa303218ac811123a176c1d640cf8c0e07d431f8009062a24a4067892709de2fea067c6072aea041c0fa8315019e1b0433f86070919033e0048607125218fc06784efa9be191492240cf8c0e264c0678c0302131454084431583ea18fc083832b251a0c54277878d124d13be303881118ba31f42ed85150b3620245aa43158c0e00244088bac83eb041c547872d062a07d427793fb0bbe249c2c28ce08bbf05cc535915707fa537c7d1869d10a613d442581df0f9610bc17180e70b0a22ac45490bc89df00245e2875509a31b041f98133126613ba18acb1103eb1cb40fa81070b9600243d383b10dde21043d58315124e265ca559369157a04542be92711a350c5618a88ef0dde20fc7d39369022a49c45c08f690e52508c66c4315862a1bbc42587cb107e1ed47d388410f562a8c9b484d129561ca40df930689a30cec5558a47115629e411394df260e41dc9cb8fdd09ea039c2c7925283eb041c37681f50ac90ec62968bc4875b00246868927132e19cc06e8be883eb1cb400481070f4e0eb41fb94e503ea0c5626889a483eb00243ef833b11b6401c493812519c1041e08381eb0c12181c0fa8ce90b0a15f44d88aba83eb485c083c3150d8207d41f3889d0762177c493823f0c9e31bc3048d370c7e041a327c23f0d820f9c44e86030c0e320431f8327067e0d1c00882d9053601544ad865d1fad177e18a81f500121bb43d185df12562e943b0863f0c9d177e3d1831503ea0a9c00486ed0c12177c7f78be5133e266c7d1883f1f4e176c61594df20ee194632881548bbf0c54360912903e9041e19382d901d20a1c13383470022015408385df0d311e8e18a86c103ea0f9c00486ed0c0e3bd44954761913a25d2327cc011ffe212c3e594df0c8a4e5c1828698876307d441a831482ab3e8c42587cb29be13d4983939703be055218ac64f062a249c4cb8673076200241d48be8876300243038bad07531b241d443158d86193c0fa80090dda0ec418a892b0c121d8218ac7a3062a3ffc42087ab107e1ed45098b6d102223a439443158f460c9c31f868b10220c5423e8b3e862b3ffc42587cb107e1ed47d388410f560a9c29b89a920ee508418a47a380120c9c31f86c307ce1bb459989e5178a048c988822505b203a414687a3079123a67f9916d02ea4c1a408c63f251a1e8e4dd94c88f1b26ec933464f8c9e249c4cb89a10012181c63e8bad0b361b244ce86d18a622022327c17303ea0a9c29b80090dda0ec4220864f1ffe210441f884b0f563e9c3da87cb0da20b34304878d18551b461d881f50c9e3ffc42587cb107e1ed47d388410f5605cc15385370d161b443c6d077062b537c27a9307272e077c07382e3062a1e8c3a9878d11c2237c808478d9fe651148b646d183ea0ec4220866993523052327c009178a15ae004852d8b062ed2220c3e7078646321d8c1f507ce00243768607125618fc19383b11252110423ed36d29bd11063038fff10821eac3618729019e300ca55833b0b3629c441b851723723f221d8c63f251a0cac4dd843e83eb07d449383b10b0a1b421d8c60705263f5a0fac47d076214dc00486ed113a1cb44ba81f507ee11042b582cd1fde1824615899f133633a42968a2c8ad7002422085370ad625944b08a1319ce1ca4a6f930710a6194432781df03f64cbca12456b8ad6537c32285830afa0e6c28384db223232822b5c66922ad14b6a6f9307125e214a0fac0090e5a22744ba878d1d62258c73e828f1e6a1b9429b88110a5a25944b08a130e523e8c1fe94df260e210442986450ca2193c0fa81fb103a17b4a1285970ad6186a408c89d185228aca6f930703f2191455c85ed034e197444380108a5b00243c68eb112c60a3c37285370a5a0ff4a6f8fa3260e214c32286510c9e210442585830afa077c2f6881d0f96165c217861b01ce02444a194248a5b0f942c28a790afa14b4611478d87ca2f142c2857d14ce14b45ea4721818a09ac2f9447d876222741de86c1068e3f14a2d8237048a04b4474895a87630ec423e89268da315f455e91b91a3511f64cb89a10012181c23e43b18762172c00486ed0f1a1b44487892b169a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc12884e108c604540ee87bb1092042406785570d921bbc42587cb10821f9c1f985fd08aa305c5809347061a1d2421744558b0614d428a8c988837160422a412d913a033c1a48247025a04242fe865101720e9c95086f906e60a1429c813a83bb519c0f3888103b90dc623e8bca8213033c2b08108825b091c1a483bd06e20db40968c3c85cb34dc2fc8d3e824306ac8c241098a16223421280cf0012042467485f919e20484372849908365132090c109084a142c67485f919ee166c50c86d112de25cc00482e519a605342e48b7306763e949558809154647a441f8121022e147411487b50e2e0e043c082eb04b91726212810919a6142c67485f919e22864368888d019e22747d2883f0fde172467f856d1152337a2e4c3f30b7b1b7c1a39191273221aa084c1090a161094067888d00121bb42be85831fa6329c3728499083504262858425001222bc2de89e9146a28b4510810913b516f645784250a1617240048b3517ca16f45e845c9915e10942e448af911a142c212889d0afa160c6588ca7115303441494713884a1bb43fc460d876e0ed41918af28a17033c2ab80cf095216dc45485cb0c1a204c05c850b0012109417288af179633dc50c897312de334c5b98b0515464da4113822b022e1c4c2d0851d101122be28588ae9153002421282e50a161bbc41f888d115e2f2c67b8b7319e2323c2ce93270afe144c8ad8cde8b930ea44e1450b911a2274067834904a2172412383f306e604bc4628f6b09c2118c08a850b0aae033a285c009084a0b9444680cf0dde21043f388a9191e15fc66f81ab0a1643ca1a4c6b706920d2c44093f491b705348b648b380ae0b0e1619194915f109400489c308fa10941d489d4915314d42c185151935228ea74843c9123342c2fc8d0e828f0ef41f2814728b51e8e3d18a52881310242c38ecc85370a6c11147a38f4622342fe86508f471e8c06784250012044c2b0833b0d924aac55186ef044a20fc3da8891114626d4544857f153a4f542ab84b509822a6c0a6838104aa49642f782870d621b7c17b92f10ae5228e0918583136522463648585295210421d3c249074d223621283ce91072a3422a85870b02321a424c4bd27a920ae0048be50bf22faa22aca8d14e90f3e1e784549023192469647a7946227941fe89ee8f4710943c5c78b14d6180c22a478b879e180c22546d180122f2c3018bc48d2f130c145468989f61a12336c6c1247d0a660d78576835b0f9c01a801f115e220c14c81ad01b50cb631f889d065a19b434c4673879237f2333cf692669194654289a68b932274123889e8a730d541f2824726d6040c00841b186aa06c2131c331051a0a2c29c830105fe098a2cacbbf0b062f3a243c595048a08dc243441b8836148c5fa936e8b2b0fcc8848375026e2242243c3f3005622441b744258a12033a1f8c58520350e8e99985850b0629ca19fc34707ca3f1419f86971fb10cfe1a383e51f8a45041ec431385ea4f82142c3491165044e0898119975e161c53241138b0a160c53140cf819e044c08c91bb062617f41d14119819e044c30486011972160c67841138226033c142833f07e251a40f58119090e3fe42ca85f9084a212432694de8b2b51a41498c6687e3124c19fc113113a165419f863d048e227c7af86b704a10cfe06786010c0e240a142c00907e218fc19f823f064e3e7c16c8287050a0ef407445958c02033c34489bd1541121e0048ba50bf22e9a08cc0cf18e231a2089c0cf0232044c24391bb019e0024376892b0c82161433983f50d7e1bea243c1130232121c1fa863f019e51a40f5923f064e1ab434c85070b29121e0898119090e18fc41544878c7e033c0f583e7064e1a649418507213a2e5416841198226033c243955902322d3c5a485f9169a18f491f888c890f044c06784870ca246ec33386d10bfa172463c46d18ca24aac2be811524e23182243c113019e002424383e9052631ac6268c69174a319c2e4c59d0da24aaa243c4930227180430380cf02262e1caac811916de18f491f84868227180430480cf001217245f58cf10d920cec089857d200e2a4c68f41138c12180408945c98c02181c06780090b920fa46358ce517c21b2419d90070afa04549388d148b93172430080cf134d172630080cf00121e2c2e4478d88ca322a3c5c33b0d92401c09289bc8e5b24d45a44673950217f454143978d5e0e5a333c0cf2a8a17f4333465180122e9c2fe8baa8c9f2f1c2efc583176d044e0898ac08b931614534456b9e162d1a277c4ef152a15fc55944ef8b0e160465342e5a4622c92083c3d50e19033e06780b9019e168c35f86ed113a041c17293f5048e13bc24942e585ca041c5a48009174230dc249833b0d92401c2bf811524e2312a083c0cf05ca041c2d185c927ea091c35f86ed113a13bc2b545c985ca041c304800917962dcca7180cf020e0b94304800917962dcc95086f9191e161c5528c8f06761b24803857f022a49bc66f456b8c1211567e18aa485cb033c172824708aa1bb417280cf0b461afc44e93d509df4f1c0088347099e04cc246c95b0ac9115624982e5019e091c067810705ca18249ea92a10df24f1c1e785830afa329c0d5834726d50b9622a8935019e11542498583091a1b245519369044a045495086f903a206ac172448d80122e7a22ac1070c12) (ReplayFast.packedGroup 6 0x22ce67e86491a0121b643688b319d5240ea9a8cfc91eb09148e84719851a1c6414448ef819e21346a08c3125fe2fb2459c46508d232ca436c46708d2324209dcfc5048a516c09d932111050b961729012888717dc51c41fd888607f2408c1b306f2190a390c28b0e42262a3e6c0cf152d110e304860714590fae06a80c3066d06ce0d991848777516484183da86cb0d942b0810a876f34e43248d3085cb0b942fe86031a590d961db945b06ca0edc1da831d1c8e042c221886a86cb537472383eb06ca08fc4a6810b048a04ec08183df05420eec43542178b62026410b86868ec3188c1ef46358b6218d2370c64710211a463e68d188b5346f468045a79976161c561446b88d633f2269c6030bfa2dc2221c1a307750f069f38cfc8777103479a4375a38633f21b6ca0b0b06286a162d1c5010e013c1ba410b87d60edc221833129ba091c08585590ec2001a161cb1b0c0a2c8a0ddc6e50b56152c2f841339bde37e425681bb000604cc0dc8ece82bb3e1c4aa803882673b742568ede82170fac08583b702660f041b64133876e042c0ae83b504fe42d42b2410b82ba042c1dd82c3207e04ca161c3b507d60dd445994728267057409b812f021611d41dd820f076a0bd48f9813307d61b042d383650586074c0f786fb058a190c10086f312761ac41eb83b90f0e21b443c84d308c1169e1dd8fc48217057408585648923171424885a90b4e00aa099cff902b9042e099810a8bb751e437043b99f820ee20feca390c0a28ba0aec3eb0d820edc0fe85db23fe0dd435986b7009e06440ae45db83fa176c47a85648bb723bc0fe443b926227d20fec1fd076e0a3411b81fd0bb60edc1f5843b0ac907f61db85db07d60c740fe94cb050a1a4413782888d23507c2b241fd8bb607f42b2436f86de174c2ea8f9686df3dd42e88f7a8697240c72085d11c8907f62ed83b707d61bcc359836f048a04ec081941f006a128c1238475208e0d2c21584930d2212c40fe45db876e3f142ed83eb0d82460c1db83eb123a110a21dd289283e10ea370c51109f6236406686e0923b091c2b1831d04e20cbc72380070a2251e4487c82d09f617ba1dcd1cb0c6901461c48050800b02647dd80050b62085a04cc62f0c620264100410b87720fac085843c9207174c71a48ff81be038c74e48f5876e0fac1b6c6f30d661e1c8e2836c87830ee41f586f303221acc1e048ef87720fac13f84428bb7033c2ed48a98d82391c1a388fe86970fac1a583451151042e1b7810b032d10ee14587a50875080e071820283fb3adc94e8f4d03fa3ce2472d1cb1495176e47285db129923962b18a96915f22bc2c28ab4915f29dc55348a986da0dbc02d8fbc913f031c252488d80ba4d8c01a813a91031b641df86f290c73e8452148499092161c52248499482160457a4831844a0ada402ca8b269d1c2e180870a8867091c21943fba67a2db20a7c3fb029e0dfa3fec0bf01960cda38bc71713c51c4e38984108fcf16144e347bba22215523b4c9af0ed227b23d1c16d1c5514e61238f5f0b4e18f49af8fb70a724e840084291a03a0a4450c478187e22aa23a4c583140d1cce23485348a67218c2998a508e330bcc13747178b06278229cce470a7212e2389c5830b0a26ca2c9c8050afa164a368c58313a10946123863d04a2227a363cc110b0630220f3cea303ce23d2327c57f136506860b681a102dd18360df8e64835b002490d4147868e051a016c02d03591726376892a80c347bc03041078d66041a2dec0351cd10e3e0f58c6e82170e3c08545a181fe1c62285c6d51efd07960f287fc893f148c418449789f2127a0cfc097033d11561828732884b039cae243af812253121cec3e707390d2ea75816d0696459a1d3c1f92411088e1338222873b297c9a441078d72041c2ba437383e621aa14dc46908ce27f212ec5ad2625081e84f852311c905961a286e7074a09b41ce86c102ca468444341dd829a3ccc7f8414999a2053450b412d884618aa082c1ab24e25024019810526d5045e133829a82133fdc8c340cf819e158408485fd022e00243278009019e04b40ee8109022e1e8c2d18557029215f42c18bb317722cac4f08bb106e6048c36385952722125c32483390df2510c7d44149822e04b4067800903ba1e8c1d38baf0afe05245e141dd8012045c08485fd0c9e033c0968247109104b600481090c06045c212852d0da104461f783c30221045e067856103ba04b436481090bfa180c06786ef107e0ebc4b28b6d14262584673833b15464aac0238117040e155c66642078f6a05347f88381040e0bac12e87810e2e168428e871c875f0424301812d0b06280c2c18109025a180c1d48b5c83bb0774084812d0c0611541d78ce70b0632ba1d7c603113a033c212860d07e6142c60a83af0b7a33b2285c603084a18342c18c0d1ed20dcc1d78cb488ab1094096878a875f1924a6f41dd825a04242fe860319ca1c4c096c0cf0ac207740968aa3044a2124067434995264aaa096c0cf025a1e8c0ee83a706922d5c2bf814916d50dce3ab91b686930ebc0a4cbf5029107760678561025a04242fe80cf030607746778557142a0cec4a486c915464aac3778047108220fc3da94ed199e045c0a68ff10702081c175825d0f021c5c2d0851d106d07762c183a9140904b609680cf048e22741a483f306e6)) (q (ReplayFast.packedGroup 6 0xa3c1b492cb10ae217c40e87cb27662fc451b83a715890ee609d8363068e0f940288247077a0a144c5826b82760ef41f28051048e0a14008834703620d9436093f51f6e1ad4357864123be2514027826a86d3033c2d3436380a2091c008813b077a524c9ea429986ca04ec0d880cf077e1c820fac4c1096a178414341b192e2014602883650532033c09d83bf109a0ef41b1839d051e06c46a18d3d1a6a30d45f98d490d9607d20d8c13b077e0144172836502760efc1de805105320d8c1ce828f1c8e033c4268369077210cc06881b107fa13420d8c6cb1de211840d88ff488672fb469d86cf03e90ee66988d2b17ce16749f590171e610e7611f8011068e0f941b2839d07be031418c82cf076f071c8524369819e30c42fb8c2c86c70d1c1f280cf109a0d8c1b48d431a7a28e461a8bf31a921b2ca2483fd03f23bc4563828f287e0f7a1b4c363068e0f940678369195206ac95f43698bee169a1b3ccf30b0632ea14cc691108e0a64423813b077e32a214cc05102760efc14c4361941a160c50e429989a6240c2be8d1f0bf2345a10bc0cf037733ac2c18cb2836307e4562405183620144067813b077e391c1b480d181a232a208bc5af022d06c609d829906c20d9c139836b00a206ec1de83bf06ca391c7ec9459076e16642f78495110e06c40d38216876f45040ae436982760efc02887cc85330d9409d83bf00a20d8c149829886c7033c1db88431a6a2c6c5f38d39185a49d497f429986ca06ec02883e5068e020c09d83bd002201fe332936b128a01fc135c287273a0ee41ec408384d6258c0ae405182760efc041805124e21d82028c36507ca0d1c028867502ba1884446415d87b2099c214405182760ef404180110d8216ac1a382451c8e08dc0ae805104e606ec2f78495110e06c4441426787b207bc1ef4083886604ec34883690376099c041827b213612ec2f78e4725f62492133c1bb0d22227c133829904d604ec09b836906c60d94723893507b6068c435489f82760efc348836306d60d9414383b929621d864988ca88e4330742c18c0e8dd732742c18cd48533125489e8ed1005506be0d7876105311a4609d83bf0f162a5a1dccad3221d06ee09d83bf0376001a166c5470771081e27c950a837704ec1de83bf03760a0413d82cd040e00440278087017e522c32e8b450ac9081e1f980e9040e0752166c13b03760a041df83bd04f60b343e6448d977a303c1fe8cc8859b0044103c3630dd506ee0dd823f002204ec16681bb047e0efc09b8363077a1b04723865d022e12320ddc2cd0376081c067813b077e0d1c00882370fba0a4c348420783760b34097813702760d8c1de83bf0d82081a292c0f3221e4f8419b4207819e159414982070d2106ee0dd813b077e0b341de8565026e1b042d583630dca1aec2928e470e42099c45b488d8d8222061f286fa908730b45f3878d87fa34e22a5c73d02ee37b2219c3471c8e16ac11f830f228a0a7c1928a5f12490b3609d83bf152e0b3406781bb82760ef41df86c1068e004413981ba859b04ec1b48363019e16ac1df83bd0d820b341fb83d90aca1bec372854b0c4217aa166c6c102760efc1de8365059a033c2d58363111a15942a5889f08651c861b183bd077e1bae36081bb837615921dbc3b71a69134653785871779118651b84611de228ba230ca371472192451d44338866396c2578f98886712c42558e5c877727d442189f6867f21b421986010f190b160298086813316cc04c413b87ca04ea10bc0cf115d02661008217012e026209dc3650d8204ec1dd918322520cfc28483471f8a0c7c062823709a20b1439043bb82760d1c8c48fc508c20eec2af80cf046e18d63ee8ca888c30d1c360813b1c8e121c1dd855f11021184375880d06ca3f1412291890c6a0f6c1ec81a3054221aa48ec9c50b06271a31acad3123a40b431a44618aae0eee44083471f8a091c8c483bb15ae001a1ddc34728b604ec8b083bb06ca1184abd892f113f2b4c493851088c304eca2d812f1f8a09147238201090e22041a3916106ca091c8c483f707b20a84496893325ae55ec31184750de637f43588337113e1182499c347027645842b2492d9f8a22041238559000d24ae30285fb1465220609d8365125622047238347090e46248b08933067e09ac2cc892d0bdd166606c95110b3124ce440813b1c8e121c4998579195124be0da83db038e24ba49acad3285e40b497d49339c8e04ec1a384870af2536449845e18bde522c2f04931a456180c333492f9ca23d2c78c950d1d6924b624a8564925704ec3608e47068e3f14a2d8487048a04bc4aa4579835614a426b85788c6b16c431a862d07ae5462493c0d92619247685d8303261906ce0d992e925dd20462e985d11ef9189e06280c70d0d085e24182010c4e187406582168cd7426c0ea45e185ee0cda22cc6cf0e06348442c438f98ee320c2fc838e836733fc96a8cfa827704ec2b081b2886718043038ce4836710cc1a386c11c8e04ec0a3910b08b2115ca2d883506ca064433585e1051606cc738831f067d06ce01a83eb0ae606ca335c55b0ac61baa219c13b086620d440885630cd62d2c32885f9152d19ae7e283650cd617bc138826b0d3218dc19f4811827623d47238147006a00dc2198835068e0d9436086fb28f220421a7c4f1069d19ae32f866b067d) (ReplayFast.packedGroup 6 0x292a310c80d09b917d625284a3018e08622f0ceb91be612b475b45b180c601a472a4385870a3d8a2d7c4fb149516b627d868684c30eac13044ff8d6213fa2d4c82d0be9169e019801f04a516867ba84f11ef1096e12d8a4a8b3318e47d745398c9634ca002d4630009124637384908a57000c77182af1dcd13fe35a86b91309134e5cb85f717211346578822d16a9133e3f58534892b016c1294491a1260404a1d448d812e024c16a448788d2119c603446b812e3e721c7c0e121a5085e00880c1819e227417d86ed0182085c17d80c10646003c067863b08d6028c1f792d9113a0e3c4908896871f180c37685b712d1030617d80cf0c0e0fbc37685b7090e0304a3f8509230618dc1c789bb20e9121e2db860705f6123430189f30c06121c1b8448d87de50ac2b085c8890f180c78592ab160a048c4e54473834e04ac0e8446186461182238c101281111ae1f7844126964b4a230c3ef12a1006e0d5915b0bc6006a219c35528110f2e82f868103a10cae37285550d6a4c7210bc3cb29ca18fc19583ef0a12003c33f86ab0d4e1aa433182170652028c9a54217842e036c87a824d260a12842aa8564884f0a7c0ae438f87960e3a1dfc29f296619d40ae42fb8c0617e41e780cf077a194417d85091ce2197c2d5827128c90ef61de83be883b07ac60243e583d6311a1dec3e5077910662c2889a87cb181c284849285f718dc8fd42178c6e035417d82168183030406741f5801207d21e5c637127d0eee5018a1308ca27da14dc29b07750efe1288b4a877b09443c543b990c6160c9a243a796da3fcc5e243a5a3d6143c2838897299101ae010806a83bb1b540ee439d812a18921c9c0650b410cd600890b280d700bc03543218c6e1a62060c52b01820c8419a88d908321efa1c8c67127fd0e1671b84ad1ec90de61f4937886d3192465b4299a23a1c2212ec3e90186068c88a81d2847f0eac107423787de1072111c1910cd5079e2398471114906c61c88af4835f19ec20b41a98c821afc7e641658022294a0a3c1e91c01050e27f900c825f557c0304117884e06a2041c29f053221a2030c6790cee036a028ce73019d00460308e4707ca0d1c00883a50dce09b484990012a4204040b281e680230144a06805101060d1c72380610d8208dc12e8143035e04bc11f811700560042097c6c100c20d1c0288083046e09747238143035e0f940978011099e1974015822321de1bec1eb8384825f391c243834707ca0184443812f276d050e0288083046e050c0288083046e1b041a3852300c2516436f87bb2075020e03086df068e0f9472386c1077a20d40a393f911ea516c01b85ad036222a4041423780a2018436f834707ca391c2b29191025a21aa0f3c189287506be0d788ae82773ecc14341378fe21512030c061026e04ec09b806124ad04de0d78061068e46247e28237026e18d409b8061035e079c654425ba9221a0a05fc0bf010d04de09b806104b604ee36e813a826f018409b428590da0e4a133c46b1989058e0b18451219904de92b825a80c3099c1b48137077e06bc142806119510a161d280510d82099c1f986fb06f20a144238f51236e43f4321437984ce0da41b583a500a23e5429c82851ea23f7c9518e610e110da61e5801104ce0fcc52481d486cb09bc3d2870a86c7202c1ec42998d5e39da142c3bf035e32a2135c62f0c6216c426c4267877e096e0d78a96848f3b0c76c8e2902ee3bea0d7c1af048e09467ca80ce848b3b8c7704217893618ba0d7c1af0d82033c31b888083cf391c2bc8486835f033c72381af1f8a08dc12281e7126107d65f285fd17c106be1d280cf0dda1b041f29183035e211c49841e7a6420de20d7c6c100a20f941de83471c8e220c37d81af00de01c40f3842110d5079e12d83d8836316c436f8671221617aa097c27308b903462c18b06813b197c2d593d280ff02745714051868e391c02880d104a20144068807f0d8204ec1df885d042d020e9b580830af5034603f80cf02760efc54b408381aa0a94133407f80a20f94360918280a30144097808300fd0146028824700220d1c1f2813b077e0d940d880cf01a230d46a48bf3077a28e46a18483109a34f497f859d10ae20740f393d70739079e97f885f0f96215c40e83fd1a862c8c30b9449051e10bc0fc83df05520aac56381c71d4d04be142836281a30d940d880cf02760efc028829904d603440f38083109a16a41a383e5019e0d9c1b486cb0e06215c42f881d0f964e7c5908afb27664d4c14784c907be06ac58a408380a2091c2678e47002204bc46293f503ce0d1c1f281b106ca020c0fa40d184d606c4067813b077e0a140688d410bfe320a068c1b1019e04ec1df826b1c8e03441b2813b077e014412381b11c8e0a6413582850922120c1d38247099e0044097834707ca033c1df93c72742262c3ee8899089e17fc7488c7b188a132463243a7819e2fb44778b1d07fa49d21b4c3fd091a160c5e6428580a2091c008812f099e0d1c723813b077a0efc36093d508ee25542b2426b84d606c4067813b077e3c92135c3a700fe014414c824700220d1c1f281b102760ef41df828506d2262c239826a80ff01441238011068e0f940d8813b077a0d9405c808300fd0e9e14c8051048e00441a383e5036204ec1de83bf06c60ee402e8369819e25141ed83df07ee))) (q (q (ReplayFast.packedGroup 6 0x17607e8f3703923d041068e3d01be06147b9805d036a004c3968db7097a1bec7bc81df033211d40ff8f750b6e31ac31c87770a22033c40a84fb06de18fa0ccc4b309f2351ca34851081fb3d041068e3d030a3dcc04d8013033237a40e9877707e61cbc3a98e830952004c3f193a11ef206242278f111eea03f475e420d830a3dcc396805a830b061406f85271c7906161068f110a4e06d40098e3d1e8206143c1420d836a004c7bc804f1c7a3d040ef820583fe06163bb872f20c9013e080804f030a0d12064c191291d027e19d839b1fe5016e0c8805a802b0054a9f8a2e802b17e422140139e82004c71e80151e2205d42938ee4802b05cc00a945f0a6e51640f68095002638f43968009227e016c7ba8f730b4212ac86c84c30fb247142f988011eb2054c2dd836f0c1d00560098e3d02e6005400fc72d013e007c2618086813f130c7bc8ee50e5a016c7b980491e6e06dc8e280e9010e004475481cf004603840508f771eb23dcc6db85bb013e05ac0b68fc101ae13fc7ba89370956081453f409f809214dc2a68f750b42111c25590d90a6611ba02dc4c100a6201c13f85f2802b004c71e817302020044a7c401382e601cc0bd87bd1dca040400a80130a9a43ec0b5849101ae4402009c01500e605ec77287bd02e6016c04f80130183004409e4013802207c40da80d701aa032479b8f7903be040407192e31ee6010c009816d20da4d3498294051d52028426c8f76802701cc9028f731ee23cdc2d08f750202018c6db85370a92153c0608ea900aa004c10691e11c65027e03985a11eea05ec77287bd0202038c0b9816b0a6e00449718f73240a010c89390d880b701cc2d080151ef2077c0bd8ee50f7a0404071806302e61cb404a81ed28be0e7c29b83b71d52022c02d81b525ea0f5c2b38f6d284a0ba48578f7a80b7517c2a4853728b23dd40808073007a0a5c7bb805b25c6087c7b994c109c64a2a02dc5370dd202547ba8db71f8a085402d823d11aa0cd47b99205054e027c86c4297a8be1524a2c86e9012a04046db880d11f23f14045945f0a6e07b408080630e5a4b8c10f8f7321b241043a082db11b100561a68014843f04049718f73007a01cc25492050a9a3f04863945f1eee0a5c79b81b50141005600a8ea900e605ec77287bd020205cca7590fb0a6e3dd42d08721043d0d16008813e843f03041a38f728183111c847848a802b01cc7bc81df02f63b943de810101c6018c0b9872d00aa1b9c0f881ed1e6e0d14a7590fb015216847ba8537011a3dc402a8093036a004c10f8039088a005424590410e820b848e78f6e802b36dc254920501822b9a009cf75011a3db417390252b861d1400a801320821e4c8c5848b054e2b9c902434580aa04041a246e780aa1ef408081730dce0d161a2813e8ec31dac79b434780ba0d1c09f473d837a4084a4b473783163c42396c0f301e20a2a390d20500224b8a385c3d71ed91b9e7a08e3d0f7a05ec8408ee48d6b08947ca46878da60ff4325938a8c270a7c7ef4599861a4ab22a5c53313ea29f408e8b48825f1a1c09786828a571afc2cc44d38756478a25fc6cd0c924e02190c0e32179091686d8924843b1b4c3658bf683072ca45aa40a18892138c2f287370141030633f947880d708742af806b002203045a993b125be2e5ca34801126c903060c180c1002208c42fd83fa84630044396418384e6004411893cb030508c61d993c704de0c0413b956b0022060e0c182310b061cb42ff8b6284632dcc2ff8b48843b01ac0088b65002201ac9ee418789a62e2a035c0110dda01ac139825100120f240c38b870c0e15845a741878022094458185f90c0214245a640c18022060a035c273075601ac10b8251064101ae139827b04ee0eac1e183c50022030403581868437152c2958244830f2b544ee8f9f0856061c10d823102f208746f6423195aa3e7c1188f3d1e8e0ab410e8e9a84632b547cf82311e760abc10e8e9884632b547cf82ab05523a5c10ec21d038e423210dc145048e086c0bc81771da608c476b421b828a091c30981751c4e0aa4712418795aa27747cf8187097e086c13786b50dce091c70682a91c21086e10d902a8dcf277418086b5048e1b9c3468f2b172d1b9e781817b1d951ad606a80c528b205a400f907b014d12fe7cf873d28b242320c3cad51f3e12fc39e94592102035413780212a1e061a25fc00f043b01549b88139018a54ea060c3c500220eac7cf82731d022704269832080d70eac3d28033043a0f140088b9104e603040358f5f172e17fc25e8b5281830f141d582ff04e60c8400880c11722239c206840f09a617dc0a884be86430f140088b8b00220eac10b827704e6033c58183210c6e19845c689bb001e0ef225fc011097e085c1288b5f170d12fe0088b9717222d4c25f85fb17151a463768009042e0f220f2c56f03c91a0600783d72a1d19de31c92188ceb090c128437d844a0942084c6cf02120df205fc01d017d19ae335863d259e12f4739466b8c7a4b3c73985a52ae5043e35d8215021e233a275c069012213ac3a0466583aa074c08194f88cc707c4014405787d231ac02b82128c6318c425584b11c5d084e109801104a5190611686408cbb08b4872464180222cda090d34d024118fe257860e8c6b1d3c3e8853f09e2560475e46319eaa12bc71646258d2a) (ReplayFast.packedGroup 6 0x4bd403c91190ae6481429490c6815300c401e8ee500a63dcc024805b1eee3de427681df0122004c39680f7091e072481981b51d5214dc29f8f752646431a050ce0501fa02a204bc0531ee6016c7bb8f7909da00f4772801301c2038c7548e3d1c0a3c4407b8202810f072c3bf405d8e9639e2018c0a11c7a025c261872d0a6e007c7ba90c70046021c16d84f90062036c02d8f771b6e062c02e8f37037207bc7548f7105c20b9c7b7955d07d2061202ecf790166016c7bb803d1dca06dc2b78e790ec61dcc0c8401f9ef200f407e853f00ba007a050c0b3007a3b940298f730092016c7bb8f7909da004c05b84a900f21cac25b8f75223e18d4788816b01423dbc44e815306dd02de0298f730962014c03980970a6e02cc16d803d1dca3dcc0248f7900261cb403c87310ef202dc7ba84f9218e00c406d80a1032e043c0da80110a9502de009803d1dca012405980790e560b6c02d8f7709da1cb4240911f0c6a172c788816b1ede02841b784fb0d2a16b409781ea8143016c7bb81ed1ff6085204bc0b3007a3b940298f730092016c7bb801301423c4404b8e3d016e06247ba9205041906262a684b1187102de01e8ee500a63dcc024805b1eee3de42768013095201e439587d121b212dc7ba409781423c4401e8ee5012e03e479b81ed0479025e0508f1102d63dbc13f8f59016e02cc0298f731ef2077c02d8f77007a3b94009872d012e3db417382e904123dc47bd83af215e1de404a80931d1a07fa04bc0a11e2205ac7b782db00a63dcc02d8f77007a3b9404b81891ef60bbc7b881f1105a3dd47028ea909c61d9c8968de48313016c7bb8f7909da00f4772815303da3cdc0db81e482d71cb417082dd05c63dc47b68f7b012e42ba050c0b700b63ddc0298f73089200f477280491ef2077c048801301ee525c86181891c7a05ac754806901423dba034c04d04fe3d6410480688143016c7bb82e105ba0b8c7b88f6d01423dea0c4cfc70e620622029c0531e2200f47728f790332525c3a98777043e004c14b80b30f050a5e7bc80531e22066401e8ee501ee016c7bb84ed03be02440098db7206637d407080e31ede3aa471e804d1fca06120ccc5370a7e066211ec0950e5a0b6c06d84fb1ef60bbc174870b1ee1014e02995ad1c7a12bc7ba854d2a110666a848f7480a7087c02981992b5a38f20cccf7903be00f47728013007e038c827807880a73de401e8ee500263c440298e3d007e038c03c872b0e9e18d411e4053897a1cb402981990e8630e211ed4971eea14dca84421f807a3b940da81bd225e3aa20e4c4e30e7503ae41d84250f3d01a60758f6c80b707247bc8f4103be016c754803d1dca038400995df0a6e153439e8f10803f007c788405b9e82016c7b9803d1dca004c6db84f700d2115c25b84971f824604aa892bd2526156c37d829b0022072c91042039d7a14fc3ac87db0956436202dc21f1d52016c10181c8843f12f48be4215807a3b940f687611e810836aa98078840b1a54a3c4203896a3f020e6c03d1dca004c29b854d2aae3c42087c1911e81016e25e84510a6e00f477280130392043c2a68f791e2207a4a228fc70e623a0c02d8e3c839301a47a0410f89520724254845109fa3f2c8c0872d1b6e4c6c19e85ab021e553c9e68474839341347e041b99e2205ac0ed803d1dca004c0cc8f73033b138c43041998a6e3c44a8494a51ee905ae01e8ee5292e1d4439c84e50ecd02a6a4b8f1080d33dd427b872d1b6e05ac0548e3d098614447bc80691d520134816867f214102a60b58f7509ee00f477280130e5a01cc07181890e561cc43e88779032206d40de8ea9015244bc77980231ee6481426d8f790b42111c31a848b1e2214dc0f6919d11b20a7c1f3935a8323004c4228f78831300f403b8ee482d700f477280131e6e03e40db81d902d638f401f80e303221ddc3ba872f0eca01e40ce8189240906460b58e3d01c600f47728f3703b206dc00981fe82d73cdc01e872d02d63aa4026951d015106262b38fb080d33d0404584f100d200f477280130e5a077c07081bd217a07fc16d877711b21d4c0f68f110a7e51120b5c03d1dca004c7a08de90eea1d9485640fd8a6e14fc02e945f1e2102863968f79007a3b9400984fb1e8223ac07381df1e6e06dc2b781ff2a0a39e202ec53f0e6d016e0298476807b05ac07e803d21923dca01ec19100b6017471e81891d5200f406f80131e823de40ef81991eee13b422484e301423cdc0e48203039a06e43f041cd88563ddc02d8db7099613342b3857b03de3dc42168f6f001a0fac90183d121cd0726009877703731cbc87140a1837202820ccc16b01fa016c7e0855b01810646396816b1b6e13e425b81f722990626396805b214905ae07e8f7500b6017471e8f7902d63dcc0c881890ab63c4429f84af1871064602d949282d73d047bc81df00b6017471e80e30b4203f47ba8069002612b402180790e561cc439787d10c6a1de486c8f11040614dc080818929d605ac331886f16fa3dc43a083ff13f503f602d8561018101760c880c080b7016c7b9805d1d523d040e38f3703b206d400985271c7a038c102405b80ba3aa47a081c71e6e07640e68055036a1cb40cc805b002636dc07181ff0eee1de439780fd1eb254a47b7818585921bea07ecae72b260af47b78f6d0b423a8202dc05b1c79)) (q (ReplayFast.packedGroup 6 0x97e01c88852a59093e3178fe70c65092e0fe843a839f35fc37d40bb939a02ec5328123149905a6a2c908102d214340e7423d802227ca0fac1f50c0608f441541f5849607d40a68d08849717e42fe81f5047b0534448423b802a004404b8123043f240ca9c953c802b00545198a29043b180c1b3421b9dfe38b40bb8edc842b0cec8188ff280db0fd4036420d80220f22104cfe904070df490e40718b4601c20ffc64907fa4fac19d86cf10ae217c3d5881d106e1f2c7f98615089a03ec2188531037e1d320fbd1f70cb902a632f80a883e71b249e841e58c22033a0e6c3e908e5072e1fa8d12838312a419f40998b5602620a7c6d5029d02ce1a680b30b8d0696494815984820506004877a820f160c5d040b5853e1ab494080b4818b0fdc1e2820e818316748f640b587ce109a054c6d92b0618dc18d407f8db218e449080a880e31b640ac85c4807b00f4116830d057201c40e1835e80e31eac3e281c11cc900f611687990f363fa43e4860d06bd009e0388027007a01bc3e64071a4e2004401e952300fe01c495195871c964f5203fd523002200f48bf867d00de18ac3ab921723de01c42bb857303de0f5c35580db02a603b40d583cd1c960b3ca054071807a01bc36f80710d561ae43104071802200f4037915b0281009e01e875700de1fec0d5803d0ac6495c03886bd23de156436f917f0cfa0e5c013875700de1fec06d80ed01e203cc2af862b020e1aec1eb80c11cce09cc16783b904361c4a038c03d0abe485ca3c403da3de07fc03886d72402524401e850f119607bc0e6403d80e2480401e83cd00e2157c05a81f723de15640ff825b28f2524406d80f1007a06940f580ed0ac61af447287ed00da004403f81e5244101fe23a80030c62072c0f280c503f201fc60640c5818a2ada0f2c605079d072e4958aac834b480431c83cd25ad00f6101807103fe096c2bb861f03ee47bca48855f28f2036c076857501e200f42ac88e5039e114cab981eb02660314a7d8ab6818b17ec2ff8aba80e34cb410191ef0cde080c038856103fe00f40d286b10ae6001c2b0918f018a1a0c30f917a834b00f40f2810723de4c840d286bf0d7614a448283bd152d06960388561000d00f60ff86af057600f2038d31f016a004410181f723de0f240e5830129ce09bc010803300e2142443584bd098612dc2ab84e11e1201340068e2b041a06e40d2847e8397004405a83c90026080c0ff81f70412035406180710a1212f426184b70aae1a0c0268e731c5607cc38381ef041a06e423f81ca841b3bbc7018eeb1dda3b6c00a834e83e707cc0d281b91d8a3bbc7018eed04be3ba2104c20323de054c00880b507921a5c03842038e1e108438785190e121ac42ba8a4b040647bc0f7886b00e1080e0fb92711496158438787090d6215d41eb81ef0d6610841e6836325b2080c31c87cc8407292c00341ff89ee13ec3ea41f783ee07fc33c81e50a4e47bc98f932d02a603040c98dfc83ff02d40fb87d30576041c2938a4b0a321c2438780110d6215d41eb862f06861be421085251bfa064c1e4403d807a1a0c38441f783ca07fc38484fb03ee1fea0ffc6b10ae600440a0c14109b907de386803d0e1207bc1ce868283cb3d440d5870909f600f40e6824b053107363e987fa83971c2405a800d16fa13ec01e85110abe19ca0e4c009012e07240e5836681bf037c82c90368397048c00a41c9801254f20dcc9bf05f648820dbc769149d06862fe86010f11018603087fe81fb03f456e419987d24b5a0c8c261042d04e628481390c7a114c33585728313152c32d8485136d061e2c18a10830b51742e1416b913a117a09cd469110504be1288ca882531034933410f8df61ab41ec40fd8c822f9a07cd4e90e190386a7581a0817b2494a5940bb823e0474596405d83a6178c076805c816f03a433240b38b4a02ec11d824f2ac2135c01c405580aa040c0e381388153168c2e0913117b1029e36889d2814300dc0118252812f2c0c0c3408781ca0a54020906880f329b43258a6880d3476c72c405b8db2483495086f317b2017c839405387fa4e2a026d459280215d201ec70906061c32018c6c50439007e06282f72aa9004e0098f40803315349c240139ef2077c02d8f77007a3b9400980531ee6012401880190952130c25b8e3d1eea038c03c872f09d500660298f731ef2077c02d8f77007a3b940098019033a3aa200cc04d0062014c7bc81df00b63ddc01e8ee500323dd404b84eb003e1d4c050920480330134018805b1eee014c7b98449007a3b940248f7909da077c04880130e5a36dc04385370a9a07347888fc700ca03dc05e80191bea038c7b780691c79007e018803d1dca014c7b980491ef2077c02d8f770026025c27590410e5e01e4a60801f1c79021e863802309f2017437d81cb229a029a02ec1f701550136026805b1eee014c7b984491ef200f47728f370ade39e43b687e50bca138c2328ea90ed6410c71e404d807a3b940298f7300923de402d8f770026013479b80f9036e15bc02e8128809b014c7b98f7903be016c7bb803d1dca004c6db819d1d5202a407180e71c7a3dbc02682c90df60b1c04340a9802600f4772805b1eee3de40ef80531ee6067475480a91e223814018803d1dca014c7b9804900b63ddc7bc84ed03be02440098e3d00c60c843a081b50e5e) (q (ReplayFast.packedGroup 6 0x8947dc828f2a560ad615a85fd17ad0ad610487990bfa0acc612429d84261a2c0f58bff061a002406781a104a22e8c6308225218a1b7c33883f70e210866671821303c608640f581e318ca09ae20783e3275e094210cc2191952092606786bf0ced086667182191a32484c1248561144509265ea83a919b1086690982170bee242c1b3421380224a7a101d13b0f8d078e2af82d2838b1524a00415d82ba0ab41578dbe82bb36ac1558dac823b3ab422a82ad1ec1043e37b843f216100d6a04813c8033063425b854d003200d488686bd0ac9041642a836b2171006625b8018818b1a8ca1e40bd857e084a059c1530e1d02be83082fa81230bcc7cf815c811f440c0788218811b0fbc20681a3025207440e991cf2119022e0d58bf503a650242bb85612aa102265638ac50c922b22015c08d001200ac476858311e100ae01588411f460232015c011011a00240448225011600ac046808f0ddd022604487ab020a235c90e88f0811f023436488f08113022405e808f0c260b72047c57d0f56023408e921d001223da045c57d011202f404683bd0b06184c4a040898f2e00440458011017a089404488c111ae08b47ca89648113089404682510b060222045c2b50f56023445d921d001222f2015c02b127200ac045857d017a25042c286131135022e04481c5011615f411280110f56234c4a0858506be2a4c44d408b81121e5c048808b011e23044b5813912e502264a387970116023c45f91470022234a015c02b0b061eac3cb80bd011a02244b28251044a0ad4460801111ae487405988f0805720fc7d3879701220234045808f0b0600ac17d88f1015e4bfc37e8645018a23048a382ee818b02f4048842b0c760a7c4bc861304d500ae2c180bd0112022c047834d05b6161c45086130af20fa40d5927111820f7c08a92ed054600ac46b40af92f6009c16d4091821e0234377808d00120234364809111ee15fc4764091811a0414101809112021b2408786ee8123023414e808d018a041410b810f01120adc29186e503c602e412885a3049223f473e8273011a024404580cf0af2135c0578eba83c7078c04642b7811a03140828217021e0adc7d28980856f03141f1808d0d7e1bec31c80ce853b17f44a44203840615440624203821e03140468217075a078e7d188fa821f031408781e304060644046420392ca160c4a341e3802221043d58261075a023447182031201043e42080c5011a041410b81e3056e0a740d482a711920fb44cc840f053e043a14ec84103c60adc0468217107e3e9c15c88fb1332268c364829f058e0fdc14e42c78e064b2c322953112910ae6046867503c50ade1f6808d042e2074048808f0c324ecc8a789490c8a0ae455889a283c7023410b8841103a024404781e30c324ecc8a789490c8a0adc15c89a2856f02341288225103a453c322808f276625240488619056e233415cc6df21a10ade3cb82b58116023c15b41e3811a085c0f188c711920c520f1c2b50022078a15ac08d042e21043cb808b011e0adc11282b505721e5c047808b056e089404682170f560ef412883ef11f63fcc0d5937c85730234128898e856b02342bf8251128d078e046821710821e5c045808f11c220c40e2c2510119047646b857d11b90416004808c818b24242c1890c817b033c046c0c5011a0b240f1408d811a0b8408282c71181023615c81e3011a16142b1887a811b0ad40f182b9011a022c04781f9023a02f497681c50ede3fa48fa831b048204e447d431b8482240215ac01103c6161446b41e3820a078c44982410571078e0828011111e031444a82e11116022c04781e3056a42a490e42b5861a22c411681391155078e08282e111160044447833b11420ae4048808b011e078c112822d11563e5445682b50f321e547f488192842186c433859d078e24ec4a442e185c2041418d88a70afa228218dc5810b0e2502135c92704d50b8601382e10636161c4ab431b85c2041401388b885df004446b42e185c218ec15c82e787ce4b5a170c10505c20b9c17782b9020a024404786191046206c3b8885b27d60c6c2c3824111250c6e15c8105011a022c44d856310ea00440fc9107023a0712177c8ad0b0e252a173c3e705721af41739129129d0b9e15c81052ac6161c45842e1820a031444a82c98b0e2422082c10512a604142c18976852b0c3434340bd8116023c1644099a2c60a7c1aa83dd08460182002c0a3014a184c0d181a7053e0c3c05e829501320012082c1050abe0b82082c01102090b6e2bf895e820b0fa496b856302090b264b594291cc904168838105118224e42bf895f03560b24a0489650c7216f2082d1070116023c2c1857d117e21d408281230c724bb44a340c58572157c06282db05c223042c188be85c321cc58f82e112462594302897285c3160c48f89470c0a253a16dc2db05bb160c20c42c78b0a222a062c2c7018a0b6e4508587127103162af810b058e15644ae88d70122023c49c857f12be009c4bd86cd05922594295813912da25cc06292d08593022c0478a9325d90b1e2af810b220e158c163858310e90b1e2c282a70116023c09192ed0afa160c44d855f0216158c4a383ef0a56041608289408577047c05342b992ee160c4a9429d970a1ab48a14299827a0a5e0dc81ce803b00747e84295806e18ec2d9829d049d) (ReplayFast.packedGroup 6 0x55dc01e806f0dda009c0cf857f024100f6abb806f24ba10ec36b86ed0ab2009c61c819f067a048c432402b86ae00ac2db81eb020e134457880a3083a1be40ac8bad067605043c4803d26e6058c54383f7051e0f740d583e50afe020a0a0c02b0b6e07ac0838af102b22eb491b87af101e0d5c268863707ca31f471f8c56820f028c0838bf900de05043c486bd10ba124a0a0c10700562ba41168599020e01bc090c241173d041e01580a300de09042c18563087601bc575834f174208b42ac9015029a30e207cc14d030500ae03782410df201bcab187890c7616dc05180f9173e0f94620891b17f20cec324859b27d60ff4253818310ae217c11782290f561f2cabe802a81f31be403795630f1216dc0f581210ab2158c61c843b01f2028c0378107029a05040c1d3eb1fee45b20a0c583069d048631d858318a1028e037941f0802028c39a86f9024217dc3c440a38df2028c090878900de0f14a0f81830c72483c5d486d70db6120c705814083071be405181210f1201bca0f8611078a495c7058483241e1b6c49481418ac630e405186f90876228c9754121a7e201ba051d28900df1dec067806f01461dec00485c8821b03a4a4781d4816b3f0447985ab0a8d028e037873503d61dec31b8141042e0bec051866d0d561ab405a810d05620fa4090410d973e15ac57440f98b06315a069c583068901be0ac813900221dec3c480d3125203e41538251044a06840c186fd004e01bc3d0810c83071b24377842b1082212c3d587cb243a060c9cf4161a5660b6a07cc77b0022034c494878904a2089407c824315962bc4253868d255903e63bd82510dfa009c0418243201d034e3bd801101a621043d5892904a2089490e8b39168e14ac0b040d38ef63e8c49440a38e6a48fc17d409986a6418a030c3e90126028c0528099034e068c030404d80120de4026837504d6033c036823f01a60e343768007139e1584106801501f207d46c9404d86ea0de402680270dfa020c06786090c0e0df468b404d819e0de41be857d0012033c1ba823f002201341cb8bc515fe33a45b6830d0dda0dd410f845d072209541fb82b8872f0dd4013945686fb1afc31c923e86eb09ac43480ce84d70044013929f06ea09ac1ce839706fa009c371839b0e2a199a1cec397004e1b8c128822507372a8c40243978dae07fa1bac6d70dbe0df401380cf06ea0d9c1cb81eb0bf647021cbc02706fa1bf4254857d01050dd609c80270dae0dd436b86df06ce009c37e83970bfe020a1cbc57d06fb1b5c0ff837d004e1a9c0678639247e220a1bec0270dae32a4013933506fa181c0f54393804e199a1bec6df0dae142410f426b8d5e1acc8a187072289050e0a18364823b3ab408e8bd31d6508fe135823e86f3009c441423f804e08fc1b7c2170ccd02ce8f980b3001d08fe1b78415047d0dbe1f1840f275e0ef21b5c17325c61e8a16dd2ff20ee13d41fe833b0f961ecc393842f086248747ee80e703be0b6a1b1c9831a0a009c688907707fa482497f84f5085e039c0ef82e305f90d7e2798cce869f09040264345809a0d141208c1c868f30741a2c009009b0d1c5fd804d18360d142ff8c16868b0d1460e804d18360d1c3048bfa868b013460d834717f60d143028c14868b0d142ac834e868b013460d80b915c22e740088b3d0676172c60c8345183e1b3c32485591822158c4f6814d06be1c04a28885710b21a7c28e851f0f5620743dc8f31243a0e04115820a86bf01341a28c1f068e156460885891826016c1d186f922b606aca3c86b923090d3e03f893a868f0d1c2af8c1c868f0d1c5ce8251044a00445518b3c868f157c60e8c1526fe013609c8c15068e30740268c170bf6157c5fd4347982a01342fc8c16809b14240268c1d02721ca2026c0a90abe00442b18559183209044f68c11173a053459e833b17f61af409c8c15180e11d4243857f182601348bc822d15c219fc09e87691d8d0d16013927a868709ec038433f8f6a4fbc7f8433d86763fcc3d487b518fe1c3219ac63925ed07fe0138ca8805700ac0ff40eb805603aa190c02b218505560158154863700ac85e431580564d6200bc02b002d0bf6015942485df00ac1c942e18056408a16ec02b27c50b6e015929885a700ac91c42c98056474a163c02b20650afe0158746856f00ac3a042b580561d12159c02b109d08660159010832f38ac0cb836c8427189c24185ad09f6553c41341b18dfa020c2fd81b100222dfc10981b104822f5a0d8c6fd242e06c2109c6fd03620cec90b86fd036255c410c80831a3a2c3c116821322f10a760f7920084331bf40d886bd2251084e2338ca283bb1fbc3da93ef03b907860a98a4a836348ac302808399c606c404181e11a46157c3c441e199c606c4041813903d6157c65440838106078410981392455084e00880090a122e0c5898d1703c73c2c5ed4083819e020c91541e18f1204e40f541b1821a067c33a819f0c0632842c18cd8833f078c654410d83c60434654416383c20aca086cce30432084c0d8829d056e043430180cf0ce217f468a410d84a2089408680cf1ce619c40b1828f05690436371834d083e521c086837925ea0f82086c6bf09be0bf435d9141021a067a15bc5190c06033c15b8c2317aa0c342fe8d1508ba095415c83f727fd0ae687693be856f033c1288eaf297a))))) (q (q (q (ReplayFast.packedGroup 6 0x3604175902f096e3612029c561003e0a0c00a8277009e01f4029945f015d014e00f828304ee01f42b08015009e546c02980af9a9e355435f86a90d4e1af425b85090196357203ec561003e005413b804f0d7e1aa435386bd00fa367c05780531b1a12dc2848da5019717c42ea81f506cd02be37b8d7703a205dca2f8d8c80fb158400f8015009e1bdc0bc817b00fa0744a2f8d7480fb158400f801502f2038c13e84a9009e1bdc360930500a6363c889872b0ec601f408181c725c6359c6ca85bb08da365c26e809d803617a203ec1b50dee1b04a048d8b01ea07640cd40538dee1b04a2f8470802b1af41b686c104ee1afc35486a70dea002406786912162284c198832f002a16142f689b9011a091200fc5610952368400f81d700fa3564071803520de1cc407e877920c100d66ac8da10dee1bd4360805302f607b40e781010069024607186bf0dee1af41b6906f009a0024395873101fa03843bc81b51b263a14057863508561e9c4298a3080fb1af4360804f0d7e1aa4353827904fe004c6d784bb1ba617542f8836706be01f40d680a7145216e450a407d8d7e1bdc35e836706be002407e80e10982364c6e8814d0b762f8200fc6bd0ac2013c00f807d005203bc13c801301960d9c04e80908197013c2b0801f00fa00a435f86a90dea0024067816f28c6364cae3850503e901f62b086bf0d7a005418f8150803f1af42b08da10952013c00f8d590052038c1b6807d00121cc40b780fd0ef2364c0da8782803f007c35486a704f22b7cae340299b421bdc37a8d5900a605ec01481ce813b17542e98dd30a02375a048c09101b5014e0838d92809f014c027809d063a0cbc0a0889d0196057c84381630282014c1978277113a013c04e831d02423564065815f210e374c257802b0aba023407e415f8d521a9c37a849d12421a2498e4141809e1aa4353814100a61ab437b815f106620f20afc04f013a1aa40acd3c928f1034e0ac84b101a5056610d8d5b02f6360a090c053065e013c354827905064f242ad948f01fa03a4a3940fd8d7e1bdc35e86f50d820a62065c6a7035d027619880538196056402781210d7e1a9c02980cf013a534c01582791ab212c4aa54053809e032c09083270666227418f86a92906485c0b58daf0d16172c29b83050d7e1af436080fd02be2e2c616860b02ce34e44098dcf0d9e1d3c81390f500a6492c6c98da1292e027a0afc6bd0d82057c49e416b809e048435482710d2a2d120afc15f033e156c35e836d0aae05aa0cfc6bd160e340495c8bcc82d700ac35f86f70dea1b040918469039e11ec6e8415f8d7a1b049ef41218242057c027401f8d521a9c00f415f87d61ff435486a701e6054c9a183368243032c02781212a92057c0f88deb02c71264a3c415f8632241c33d84288243048406581598ab642c2090c04f0c56013c06583190242373c0ac816302ce155c0af41678d7e1af43c68c2c82c71af460e83fd1a01057e35f815e82b31ab40ac415f805611d42348dd082431ab4315812102b3450c06741218d7a1ab437b8bf3179a2fdc1df8bf10c92375c2be92f122322f72065c0cb009e1aa41369325040a2d1206cc6bf0d7a1b040dc8d748197013c35486a70242032c00fc0d9003d0486090804f04da0e640b54141893a17c2090c04f04da4c940798121019a1442090c6a90d4e054c2d440918d5a1bdc189404f809e0242083c1071ab1024635f86bd139d015e02b864d0c8e34da040cd270dc234a202bc5391a5d013e44e804f00ae0c7c4168dea80af013c02b80ef01221aa435e86f5063e0a0c2a68dd3002617541b380cf09362364316404f80ae03bc04886bf0dee1af437a86c105060204090815f009e050414b41219bd61d0c25d80232205020635386ad286d015e198855b01221af402b889d06ce0db40908225051242c418f80811aaa056441681671b2205e46cf4159864e00346dd408186621af402b8367064e17542e980810a9a00346f140818d7a015c1b385d30122156c1988333113a0db40908225051242c435386ad074237ac0ac80811ac50566198832702b200346cc41598ab61af402b836d02f2369c04886ad0d4e0cc42ad86bd00ae22741b3836d0242089414490b107420ccc040c501010104861938121216209f46a98da90baa174c6d98db50a02117c0b38d8f02f23672090c6bf0dee1bd436082891ab2004c2d385d5235a374cac481ce80af02442ad833106660c7c35e83270d7e1aa437b86f50d82227400480cf041a0a2405085a7235a073c0dc8057093e093a029c6bf0d7a30b45f380531a71024613c8277012215740158d59096212bc6e88fb51ba5024613b833104f20bcc35f86ad0dee1af437a86c11ab204841378021006604fc0e781b90282364c0bb836d009a02420a0c6f728b20742090c277064e09e435e83311ab200241b381210a9a374c2e8800d1bad048635e800906da364c083c1791b41034e6a782c11aa1028e1fe833b06b61eac3e284310b0a00f2037ce3b1e7e05e4787403d87fa1edc3e288571fba3fc40a7842f20ee4bfc17680e70b1a0c6a015c49300de066411880a30056034c5fc402b8df200ac39a8ab1020e160c57581070b0600f437c802b0e6a01bc9c687890c720c340d292dd18a1041e01e86f900561cd4558806f271a1e2431c8c4115d20c3496e81a4807b) (ReplayFast.packedGroup 6 0x8c00c81950052008c00c80150dee1af4360828101d202dc4df803504f604ec37a80150dee0b6435f86bd1af235f46c180030b760abc58d403580321b040c7813c8053008c00c86f701e2130c0ca8281021a0ef2011c019098613ec00c80f10a221afc35e8509005611d46e881c110da197c0674019806e1afc23a8035006e01540158023003212c4014805309ea13b46f08ddd2302197c98d40539b4600a40298d9502f2141c28780151b9600ac031868b0d7e1af4355807b1bc222740758dd90606036c0f785751b36125c6ee856f2072360c0c9836d0c0e288a03dc0150dea4db2014c0290055015601b802300561afc2588086806f142400c40358032142401186bf08ea00ac2588dd0804735840118d4f03d2006435e8037105205cc01a84a9096e12f46ae8d5b0a7e13c486c87d71f8e5114ac28d4c806b00d400c86bd0d7e11d46ad82850a0e44047e08e71019d00de0118019002a1afc35386bd0dea37ac27c84b7005611d46ad828500121a6401b81c129a6033a011c0190d7a008c414854d006b006435f8509005611d403d4023831a356200fc5f70439006600c80150d7e1af4360801f0056001c146828704da008c01a807b09f2179c04881fd2162034c09e8511002a1afc35486bd0dea03b419486810c5e015406782c281231afc35e80070bce13e401580150d521bdc37a81930a22156c0768fc105b207543168963077a015416140358d7e007c23a40238056005435f8053031a01ec087847920a5007e00f84a9004600d4180889d003200542b0886b02520a3413690b080ab00540ae8d6d1ad20aa46b54035860213ec00c80150d7e1a9c37b86bd0dea1a0c2d6828d0c22013438683871f3e09bc168802110a202ac0ae8d6d006a35a2011c4b7003e227400c80150d7e1aa435386f70d7a1bd436085eb0e120b94146802301220b641688f9f184204d40e4838b1b0e01541b94091803212dc00f86a70d5217ac00a86bd0d7e1c24172889d0dee1bd436080910c5e18b47cf8c21026a07246c39305013a04f2048c0150d7e1af4067896310a2213404840238d7a1afc00a86a90dee1bd417c826504d20b4431780cf10a2008c048cdcd1b6a0aa46e3401f8032007a01bc5e7227a00dc250408788ea377a03ec2ff050d01de35e8deb0ac9014e35e818d21ed01264598cf8806b352c0438d6a803f005414340198d521a9c00f801900be00d413985f10d7a1afc25e80068033006435e86bf0ff23a1a00cc019003e12dc35486a727d10066015807b00a613e400f802b002a1afc35e84b1000e01dc13985cb1aaa00646a7807d28e235346a880f703b601240b986bf0d82156c9c28fc1088a02846af820b033a355c15e8d4a80fb00ac00f86bf0d7a1b040fe80d310aa041409e810303961442029c01f1ab6014c03bc6bf0d521a9c35e800704e617b2029c02b0d7e1af400382730b9600646ca805303fa05e46d14053802a372c6dc82df00c603940b994710f0a360c6d18fc700ee525c39585371bbe3f040ab8ddc803f007c6ac8dd100be00d46e984af097a00aa01ac6bf1a8d008e35486a70d7a1bd47cf83650c5e213200fc01f002a37246ac8dd7224a12c4395802b0fa2379425b8dd2803f0054145802309f61afc35486f50d8208441808035012603b474a80db057a075c00f863300a61a0a00fd5510952155c2b08d591ba6007c0488da0806b0c04108802308c6005435f86f70dea1b0401a807d04a618a424a803b1b9235646b78dc1039e00a415581c301bd01f600a86f70dea123416a8e7b1cc204b4231807b10d600aa01ac03504de014e2e580151b9235646e98dd50086393201ac6bf0d7a09b46b78dd509c63f4a011c0150d7e1af414585e7096e001a00ac0152a92008c17b8035040a20b201ac0350046005435f86a90d4e1af42f88695000d00d601a8052804700d4011805384f209dc6ac404fa78e1c62011c053002a013c7cd80530046005401586bf0d7a001c6dd832706ce181c58c40538d521a9c2f682210dea1aa402780151f8218b401a86bf0d7a09e40678475050a356a01ac015006a081c00a804f006a3f0401186bd064e3e6c7388053019e0342029c023002a00ac35f86bd15f6181c57b4035802a00ac35f8475005301cc03d4023802a00ac02786bf0d521a9c36082a70046028413f89df04e24e1c251807a80470a9c00a804f005200d402990c7004601f40558d4a80fb00540278053218e008ca84802b096202ac6b84053806a0054015805315ce01ee03d8e5f1ab901ee25584af1ab5014e6b984af1a9500d6141909b1add00a601482a700a6005401586bf0d521a9c35e807b006a376c2588d5d04f217c40e0407b85e2552400a804f218e3f044168f9b006e51e473882a480a7005401584af002a00ac255848101361afc35486a70dee1b0407980351ab636c413c80c90be236e46c181d51b4617540de871e806b0054aa34029802a1afc23a8029002a013c35f86a90d7a1bd41428053006a3f0431980ce80a7005401584ad054e013c35f86f70d7a0a141de807b055a014c6a9407b802a013c37b86bd1aae014e1118564806b36cc1568dc4805336c41568dc2802b552400a401f806a00a200ac4a9009e1afc35e86c10ac2007c13b827d05060054029813d037235e46bd8d771a9a0104071817900f603643958389204e)) (q (ReplayFast.packedGroup 6 0xfd406c934a81f303e419280f90256033406b81e08257157c312851081f3292c27d846b025e1b5c16780f90e1a108c09840f98022009c2af80f90ac600dc17386f9016e106a07cc55f018e04bc2ac82cf025a03e423a812a81f31b5c07c824107a60a1c7d6875e825704bc2ac812d0abe000c0158563059e009c01b86d700221c341eb81cb027a04cc09a941f0c62193c546812a826b031c16b825a8263036c43e9414825f15642b1855f01d20484001c0270dae485c1208002825b009c36b82410172000e001828682570e4c1a28605181504a62b180271c4104862af80ed0b5e1442087c22d03ed0436013806c8007000c0a1410b800616d2083c003225104160018fae8203000c42e40fd800610d207cc0030e3503d6001921881e7000c8c140ef80061a4a075c003116d0396001923e81bf000c87340d980060b2a069c0030df5034600186ba81971b5440b40af95462f2a04dd271006d02460158607008d014e7d1833b07fa210441f884b0f563e9c3da87cb05b64bfc83b81f3272e10c4329865520ae07a4185831a808f014c0488011008e008c3ef4047808e19a2043d27100d9011e0da8173009a011c46f8b33171a0ff47d1869d10a63ea442581df09ea1f2c9cb80e705c60c6a023c173009a021c41f884b1f4e1ed41d8804d144a4aac551804706761b24a7687cb260e537c1fe885323ce0b6c9cb8fdd09ea0b8c0ef85d704ae039c15b82ef10110246029807f00220fea03fc04d010e20fc3da88410f5601fc04882a7015e026c5e288e9068902be043884b0f9620fc3da8fa713ca21fc3d389ef20ee05849df939705be0552048c04d00fe0d5c04388410f5602440da884b0f9620fc7d380af13ca21fc3d389c913de41dc2178fa90d3a077c1858307019313d418d40af809a021c42587cb107e1ed442087ab01360d145e2916d241205d47f9409b809a026a03fc04d0191014e085805300fe02ba064cbe914620ea467640af842e0284055c413142502861b78217047e021c42087ab012202741a48bc4813b08fc10b809b810e21043d594210a59024691083a71fe61d52043cfff1d1101fe03f8087000653941f783c3076a083c2ad878704460bd411b811107ae04c40958faf0bb6190a043c053077a089455182170fbd0216001867e80ff033c03bc003170901b62be803680a7042c0298217005618245c440538006042c10b80cf0c6e3ebc9ab4037806e014ca3e4037806e02142b1818700ed00de01b8085078a139c03b8c73046e0fbc043806d034e083c1eb85630ab2038408580b7005638ac1b59305280a46b4ac790c70bc211947c58385055a2bf203bc08500da042c01b83ef010e15642b18bb316b6321c64a8a0106761b540a6926d0f6e0dfc1fb941680db157c042405380224a7c02985630109018e2ff802a80a7024404d808700c60214029868b027201dc4c68cd90246028c04e4053810e201405080850122026c036806307fa01fc0919421013e1eac03387c50ab2028c217830d00a501fe0428cd919be24ec18692dd0ab201fc66e40a1810e01b403180a119be336c14a8bc28143021c40280850122048c04d80632842027c3d487ab00ce3e9c3e2855901464bfc1b1864b00a5026e04d808500da08b403180910abe00ac3f48cdf0b3209045e1409b8006217401b408386760ff43d6406d80c601b40438adb11860244041808480db026c04380850abe000c3338085006e01b41fa956300560284055860517b502ae91580630122332c07c8ca481431564042409d8ab2340a04dc037071a0214048808700c6230c56d808395fa048c05185591615018e01b80870136020c031838d15b5018e04e8083010a0244671809b006e0cec4398afd00c6508204ec0830136021401b855910e62c2a041c085013604e4914809119c6020c2ac8ccb010a021c402833b061a1b5c0a686d5013a02843da81dd070217fc240825524b2336a050c7c3105e10bc9fe868e813b048c19e409b810a338c0d886668123061c500408f81ce0bf2043c241010b000c0428ca9019e18dc91f8036810b32a40678ca9002202140438d171706023c589800903c5021e6548085010e0024301860918462f5404186c907fa023c5868203273d023e001806d006d005600a921c810b48a4654804d025e08e465486392abe00dc33a80870012014430483e9005612e404281e704ba0d541508ad3124e21e2043c2611952085c33380370a56033c65440858b4a18e48668335049d01ee234802a80ef2f5409c8bda80c70cfc3d4405582461454a1087b10ae21fac39940539a0604e46834037951a321c2c38a9c80470bec557804d004500d618682348047008c17d81708047323401183fd019e18447d194df10a64c1c41f868d05c6077c27a80e70f6a1964014c7c110060afc169806706f5008e01186010055008e00885fd05f6142455d89f325e61584516401986b600563d487ab1f4e1f144be8702800f039c0ef82188007000c00a86f50d3200a4011800300321afc35e818b0aca153411080068047000c00c86a90d7a00d401184c300ee159413d8b45011d008e0118035803200d40428003002a1bd434c801901e21afc35486a70d7a001c8e485ea806b000c00a86f50d32006435f86f70d7a364c26185270496073c0ba8da08007000c014c4c30031008e0ca80188007) (q (ReplayFast.packedGroup 6 0xec3d28013022239240348e371be60ab4412411180563d3c7318f1c81f3380c0158eec81e315642af941f078a004403b813d018b0314775881f1dda05c470180f1058903160b58f9b1dd902ce2ac855f283e0f140088077027251fc120813d04c611d42fa8eeb02d63bb203bc0b300ee03141e2941f0ac60f8c008865b22b2018c14840c580ee0322059c01100ee157c2b080b280fb03147f64077822a51cc03080ed00ee01f42ab85590ab61444a3c810b09f213ec655816901bf0cac06cc06301b901f6130811528e603b4030902d0042292484d83ef03a2467408880d903de01f407c941f0e3101f68f98437078a159403e886a81b304540309473213604441f781d1233a2924573820f087e0f1413b80f50aca036435785c50256037c0bb81751c5a16ec71241779c1a16ec70c40df822a05ec0bb821b0b763bda06cc503096e03d408a831d28e60184573807701b2432c90a80dd04760d2c739817b02ee009c781407787de037c08a947300c2426c52485070a1e0fbc0e891f3001e07bc03b418793ca00e44f3402b895a00aa03ac075005505c6257802a82d712ac0154167896200aa0b2c48500550586302802a806f15dc01b415f89aa00da0aec1ab006d055e294803682ab148c01b40cd81ae03320a9c061046d054627c910082870e4c676414180ca0c82066c0cd02a504162db829a81030414064405780ae160c040413b97be032209ac57d00ad00f61fe87c5007a10c2099c06d0b060d1a098c467005504be0018116825b15fc2be809080ff15f4023405380a6160c03f400980124aa2095c009037504a60049432824300244284117801207fa085c009078103e6004819681eb00241b640dd80120d9a06dc00904cd033e00486ea8193002454b40b3801226fa057c0091099028600488b4813b002466a409180123242045c009177902260048afa810300245b2407f80123302036c009181d015e0048b7480a7002467c405180122f32026c009160d01260048cc8808f002468040398bf600aa01ac40f011a02ca013c00906620124008857d0b0a00dc04483ef0115006e2ba803680332fd401b401580ae0202004c0090cea00d2004c015003602ac026801b144a009c3618009157e08941de80090afa00dc01a8613019d002601a81071ffe009c00d8ce900fe0d1441f884b1f4e05840048bc4802b00d433a80350032033c03680148047039c17180c88033005400d844a802b00d433a8015003600240234015806a1104026801b006a19d46768967004e30542848ce900122f14067802306760ff431d83f50032005408a822508fe00140ea40358072033c01a82610a56044c01c8251044a2a8c01340358072033c31c80e500a200d4013803904a2089400481390b0a2a8c536405180a600e40288035004e0ee41288225001216142c18a630b3229ca029c039019e0134085405180720944112804d004e2a8c0048594806b002401c8251044a01340288c93004e2c2409c8cff179e08243cc80cf0c72039407a8aa9006a0d12028c03900a209241a24051819e00e409c80091ffe212c3e580392abe009c3618251044a08e49888aa3015e2b64029939f1cca00ac0df83f700a2079c53240538c122f2a01cc027009a006c01c8aff19da258403f8c1500122f1401181b500a501fe01c807f003629aa03fc01b0072009c0088cab012215840508a128073009c00d80db0012024401c85570ac201fc06e809d13c903767ff88410f56021c7f9407f804e013400d8a3117d20374686403981b60fa406791e500fe073401c407f804e006c004807e810f045404340db80362d2a013c165002203e400880270a56036c94f410b8a56557c31c867500121824028802b0972069c1aa83e904ba461207cc1e516c1009e008801b07f5005636180148037009c17d801b00da033a013c02705f6006c0428603191d009e17d801b019e184c013406d8c2601b204cc573006d006e0c882fb07d20a4c0798603009a006c915403980da0fa40d58579013200e206dc0cf009a006e01283e900350066361801881a3119401540bf85d20c6a030c1a909ce134c0308091074a0f140dd802b0c0a0f0203bc07d01b50186230801109a60c8c261812b00ee139c1f7800f078a47cc14382ff10d60934203836f195100e62f1803880bb192421787c90e461a3a02ac06105ad009e2bf8036801b133c3d840038006009c05f85590ac600449828fbf027a292c27d86d70e1a157c02a83e9033201741ea80d10c3a096c2d18642800702fc2ac85630a4e015436b870d1496003409c92170cc2495c0858855000502fe05f8117027203e208bc0bf0726040407cc3e90242075206cd1f3082e03b4a3940bf80aa1b5c3868a4b001a15642b1802724ae0e2405f80f90252091c44e80d9241e13bc1868a5c81b3292c27d94910dae1c3428780d881f301540138848817f158c36b870d149613eca48855f017e03c406cc42301b50036207800c80ab03e402a828124ad015607c82430022158c07c80d9022e157c23a8054822f0fd49a540558022158c09e802701f2157c2ac86d70e1a04bc52584fb01b200ac01b889d025a485c287832d022e0a74099864f072617ec52c8aa106be0154534412d804e157c096802a825f292c06c802b00222394a8485dd07ce485ca7f934b025b13bc30284088257) (ReplayFast.packedGroup 6 0x22406c80d529d2030c0178dfd005a03e2017c03b002601347524015894a031c06b80b4800716140014013820a00ec0268f9b00a6004400a805f025e0d7401d804d002600bc02280a70312395401f8f4f1cc60494023404580220054025402f8026017c00a803b00a601340088f1d00960622009c0530022005402f865b00b2013402280130baa0054029804d025e00bc78e404581d200447cf827504f2047416789aa805f03a40398f8d1d7203bc022802f1e9e05d40de81db136a03441c7405f8022014c00a813d00760134062405980220054029813d0076013409780c5009f0d7405d83fd01e6009c15d80c8802b00540858105009a013c00a8069009a017c054805880bf005402f80890d6603941f483d90b7e02f202cc10500a6013409780ef0f4a03941f480590be501a60298011009a1f8a00ac1050076042c029801102a202243578015021e01a47159411092a1c62087c5c50b82292437c934a80d3013402980691f1e05c47294015809a00ec0a88053010a0e34078810f00d201340978483002a20e2087c03b00a6563c78d8f8f1f2214fc1af8a1f0bee2882085c04d00a603a400883e90cc903d665f8cc70c9a32e2019c0f5217500be7c782c51ca90086019802f00420804151862e815308e48604027804e06da004c0a90011041649d80088207009c692405b80b6002207ec0270f4d03e601383ea81eb009c49340f3804e1da2078d4fd001103be0138ad281db009c8c240e1804e0e8a06fc0270a790376378800881b71b6c00440d98db20022069c0271851033e0138b9a819b009c36340c9804e0d12060c027122502fe0138910816f009c48a40b3804e245a057c027167502960138c0c8143009c615409d804e27aa04bc02713dd025601389f08127009c5a14091804e2cfa046c0271865022e0138b2681131bcc0044081804e2b8a03fc02715c901ee013891880ef0024140834280e3002413b827d00e101be5e5806d8012157c0b04047836a011a030c15d1f9d0156013834507fa2cb2007c00907660f1cacb800e80a7158c0044015802a01ec0d940518dba0022001c0470012000c1f840478012158c023804d8abe0022023c049008e0134389802700920d149798112809b009c00886cd068a2cb405383fd029a07e403e92090b1a163c3e387c30eba1ee42858fa703020dfc1bd816525fe01d41a082ed056501261208008808f161c642803b8ab20022013c0090ac600ea00ec0330b4e1c6200cc15d295d00161f493a70c76015414f82d712f20c3c1ee80ef000900260648117003a0fbc024868b003214ac004895120aa014c2ad8561060a0c74013947911b20124347882f1f4e033c00f84bf00fd00c628a86cd0e3900760648117010200c40998049008e0c341f4804d069a00740298035019e192404886cd0afa4e2c0ae915e809301b4085404780da042c097804d00a600c40238049009a014c018806127e6022a023c047068a4fcc028406d81920fa463580188037057400d40498b060122030c58300d9017619d86cf0f21006600c804d825a013202bc0c3034643ca026c3e902ba039401b83df0c46007a01bc15d0d72006a00cc12b00320a4a018c019006100d61f4805d07ee025c1ed4019825e0062012c649230e405c3c74019803204b40ae4019825a0fa40e98061004a029400c825f02ae006a00fc15d006d003e0e2801a8013013401d83ef003e03cc085852b0012003c8f9808d081621ac0b0812a803f0024934803b006a042c004800f076a0fbc1e591f3011a102c344886b003e13e406f8564803f02348f98009001e102c43580350076007c02b810b07de004444b80ed28e61f8c008934b27aa036202bc293025500d6004800f23e6143c2838896803f00ec03080c8803b04a40644009803e0074372803b06620c5c01a81450aae01bc02b800880df0554103855480af00742ab8331040e007c00e86e5062e00d40a285550afa055201ac0110076015c01a806f007602cc03b86cf06763fcc3d487b502760dfa01ac035007602060248583008d0076037801d07c610f4206831d10d6020200ec03b002247cc00e408180761592037c03b06460cc401a801f063a0cbc00880f5075609dc13e8437050610e48bb80810112024c06b80950d0a187430f8f950256144425b85f10d6200c404c80c901c204d4116857d00de011c2c4809c812b007c13b843722ee024c06b832f066248542884093863a243c41e40898872034a040c43722ee09dc00f8081107a127406685ee810309dc01a801f066202042d58158810352240b185ee803b025404980a1003a3a3a01ac90b003f007c01d80350191013601d80c8803f007c01d8080806301342c18088803f00ec008801f00ae03741308031015e02ce028808b8b06022a057c0dd0c72014c2ce8331015e01dc7f9833b0f5e1ea438e881b0a26185426280990a2e030404840978afe057200fc03b06460cc4008812b01ba01dc0908097003e036c0874069820a0eea01dc5590abe507c1e2801100ee00ec90786af018a04f41ca8c730206054a01dc0b30ab2157ca0f83c5002201dc07881b507de47cc03080b7076a083c63980fd04c251e407081530c8611d441e81a707ae184416684e9019a16c401d8eeb1e9a394c78d958f1f263e24a0281db11fe02fa01dc01101f204fc8d694050042)))) (q (q (ReplayFast.packedGroup 6 0x164123830d15a1006e00d80491659006e0249340800300040248011006e00ec0088049000204bc00d803f16c2008453d8b2f00962dcc52a8b690c92461c42b8859103a1ee47f886a10672185430b8b5709920a3c030404b807600440248001025e006c01f8b61004229ec0088049165e160c5ac857d0b0614540a6943d0b1a163c5298b63015e23441c6918725ba2d7442c83110612009439f850a8043011c0108047008b160c022404780aa2dda022cf2d16cd00fe0088001003603c4529401b800208f4026801b0022000401f816116d900fe00d80110002058499e401b8022006a01bd3411659006e0268001025e29ec000801b009200dc01c8b61007e2cb49f98ace807f160c59593f3159900e609786390b4a016c1099460806f000406480218b0602ba00dc049000204bc026801116e615f42c28a5b07d2057400d94790d7203b2000c049004200040648583019d008602480390042000409781130afa057407283e900ae00dc0764039807e00e401080010b060e34024806d176900fe0008049022500e60108001009211f2010c021000201245e5811901ca00d45e48639007100d65e5803f15b20c3408c8baf0afe00dc01a403f82320e3401cc06d1789006608c8bcb01ca00e40188ad9061a04641f483570c722ebc5e480350afe1adc00c8ae7021d00e608c838d006301bc5e24021825e00040248594800304bc19d80010192008403d803b019a053436a851524da1d6c3db87f102fa05fc7f880cb0a8615140ef80e305d613c42c982be8043000406480210f525082010c6cf0002032419d87b50fde00ec0668031029a3fc4065851524da150c2028403254a15143ad858d0bb205f40bf80e3056500660ae81d2800300047f987a90f6a0cec1ab8173025e00ec010814d1fe245b42a983f715520fa4015851b02ba10cc00c402b9fe61ec4392814d02fa07ec19d87a90f6a3fc41fc814f01961b543f787b3254a1a940ad854509e2176415940219fe61eac3e287a90f6a3e9c66b8cd312b245b404f86cf20ee4bfc1fe8fe12596005c0a5858b0ad20bb495282b280033fcc3d887eb0f521ed419d812f0afa00ec00085350d361454a768351002f3fcc3d587c50f521ed47d3916d013e41dc97f83fd029613d4176842f011e10c2000c03b1fe61ea47d387b3067614bc025804d002e008404f86cf25fe095435286450002165c2f6835e804300ec0978350802f1ec439287a90fde053436a8545005605fa003c0070a120124000864b06e1001e02480010c96001c00b803917c9005e0248007000219343258bef0c72172c91780e500f1001e09c804900021934003803917c5001e00080490c8a04e402985cb0dfa18dc34c8007063e011c022834b1f021bfc40880df0ba617440c38f1302f23d0a000c011002e000432580930a12005c000864b012604e401c8090802f00ec000801100a6029c02683fd0c96172c322801716f605340b2807d0b12003c0a880510705005e00080110c9a2d8431b80e514a500060008015809a00e2000c5d30001001e27c91810942116c31640018042005c32280010c96028432680d300a6025c31b8699008a011c01f80c1000e194c32a85cb0ba2173402e822b044e017c00a80678076033200ac33b0d96172c29b80cb002a1edc1a58f81106e01d42c7851d0a3e0b8202fc5090141017619d83591c623d743d48fb50f6a3d6c06581670aae0332010c0170c96193409c808d0c8a18e402e87a900421ed42d28eaf01660cec97b818500a6025402f80cd01b603aa02fc5d30195017635a921c802f193432585cb0dfa005c029805d06761ea47f487b500d23f7202ec139243a08947ca8a35284206ca00bc00106761934329864b0caa1b2c322805d00ce175c12b805f22da01a47f48821243a3fcc115801724ee01ac29d81e901fe0504290814680d749dc28992f328422a7c2b4801a802f000432286cb0caa192c329864d00ba01a47f4921d0456019c2eb825700be45b419d882101fe144c7f983050616005c74f81e90a7615a417082c70036026422292f315762ae40af92930d31005e0ed905705de005a034c6cb0caa194c00080670bae095c02f916d07fa1f1c42c8431085e41dc18581df067601a47f987a90e3a14ec2b482fc80d305d40df831a80bf0ff419d87b70e4e1ee43d5883710be1f1c90e8ff301f641dc218842f0456077c18582dd05c21f3c28e85210b2101761fe833b042a3f7402e87b70f721eac3e3842f060a06fc029805f145a5084674405f86ae1a6431b80ad157232bc2bf801e80170c3c4bc9145053e040c35b8a5e8003193432586450002002c05085cf0101002e09c808d1a8a01fa003c0b7027202fa000c33b0c96195436583fd000e0194000800b016253b480a87b904661f1c3be879d085d001e32583fd0676194c32a86cb000e174c7ee40078e4e1ee442f87c70e0a10c4003842e805b0cec42b885910be1eac3dc87cb06b6529c8b6401d803a00b2009c077002501660388012801f003c009405180d6004a025c0dd0025011e1418012808b09dc009403f84fa004a017c25905c61162011c083283a405425392ad03be0194011402d997a331c3238cc2803b03d43258368802701440268053005a041409c80130022022406d8ea502de05b400e80d5064e37f2016c03b00a6004c0b780d702da) (ReplayFast.packedGroup 5 0x5e097878115121044998811902620cec44491790c8a08b42e78862802b028c00b400d8002038408080c90b060292003c015004204bc007804900a600640118557000e006c00680248037343400d80cc801b048c369833b0a2a0534936875b0f6e1fc40bf817d1fe2032c2a1854501c61224164872f1ea60104021800d2605001e369833b142628c404b887f01fa287c003938325fe1164017851510ae216442f8257285a1eac3dc87f30f96167c2ec8ff3029e10c42a081270236039c2c682e08047008c00c8021067604bc007804900a628c404b80fd000e129c9c192ff08b20894182885704aa1eac1438ff301d20454acf922080470084007801900460096064801b0285008e00c8021025e003c011802500763432012c0190042008c00d806680471b4c19d8515029a059493681368043012400783b10002012408081128037001c444401994a6000409c810107f5003e09c800180a6000409783610032006c00780010022029c0108049004e089401286390046278c2c280e51359008e2cc87e70045009e0248001001e006c00c80211f2a0096012891d27e61c5a012c749142d00860078001071a1c4a00dc0010035003e00c800f025e000400880a70092006c01d8361015606d401089fd13c227fc438833b07fa1b3c28a803d26e620dc4e2859b01e2281a010c1b50b06278c43b8a0f06760ff43678023007a4dcc11787ab103a271c7f980f1142e060c2fb8109004a195c26380f70415006e06485830139006600089d480270ff47f9809f0f521eac7d387b50f8a4bfc83b916d085e10c400384f505c607a407383150052401432c400f8e2600060088049001e0004097817300260d740008123025e045499f809a8027003c0008123002600645e58001001e048c064802d25fe001c16d87f702e60a4408a803b19a615b404d40198026003c0008123019205cc00d8175003200b497f916d0f721f1c4be40198032032200dc001001e048c0648013009a00ec0b984310f8e1f0c3dc8fa700360584010808322da236c11281491f2a3332010cbc900722f1200dc0c9230e4fac3668bc08027003c0008123019204bc0b9804f07fa039401a8bc90c7200c2007c00f025e004c024808b008a2cb2009c12f001e0ddc0b98001009e021c023400f809a05cc00d812f00020454010814d001e0a445cc807d0b12026a007c12f0002003c576817306ba045404d400f803600840a6803b02e6000408a807d0b12003c031809b14aa196c08f8027002605849104013822a05cc00980b900b2091c18689aa804300ec000811516f62da403180210afa003a010c35f019a05845bc80130172)) (q (ReplayFast.packedGroup 3 0x2852005c005025e000c0038cf519ca003400c8049178e2224322800b0b9e2c041169015029a00ec1af400b801a001c67a8bc707fa339400c8cf103664dcc0788b00800b04340248053003200340038013000a2654514801517c1001600385df00260064006833b000a507495684a70106401480a921d03be13d417180e700ca1ea415a87b51006433c7ee40058032001c11680050b062be2002c2250026014c001800d002e1fd400280330015005e00380190b06041c502801d11110056091857d0029004e0038a268007014c0018001000e19445a5800d0032002402480170e2604bc34580190246160c53180131531) (q (ReplayFast.packedGroup 1 0x325c28a802b00922ed2000c001000602140028001000600241494007800a000c0008009000e04040004007991215fc056801e800b001c002800b00a6) (ReplayFast.packedGroup 0 0x134008800f000e0004029803b0b06003400c958d1406)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32754 : (runProg 6 (evenMask 217) (s32754,get4 s32754 0) p32754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h104 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u108 (R u104 Z2485 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z782 u48 48),(R Z4851 u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1563,Z5592,Z1563,Z1563⟩,⟨(R u52 Z2674 52),Z6737,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u84 Z184 84),Z4026,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),Z4997,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨Z2873,(R Z6898 u111 111),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z415 65),Z4359,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5272 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5788 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7195 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4599,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z5393,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6134,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3500,(R Z7615 u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4873,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u93 Z1594 93),Z5619,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2749,(R Z6764 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z269,(R Z4083 u106 106),Z269,Z269⟩,⟨(R u93 Z1064 93),(R Z5016 u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1814,(R Z5726 u102 102),Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R Z6939 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z454,(R Z4474 u106 106),Z454,Z454⟩,⟨Z1217,Z5308,Z1217,Z1217⟩,⟨(R u57 Z2100 57),Z5832,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R Z7256 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z626,Z4686,Z626,Z626⟩,⟨Z1393,(R Z5444 u106 106),Z1393,Z1393⟩,⟨(R u57 Z2524 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R Z4926 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5659 u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2816 126),Z6811,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4215 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,Z5048,Z1112,Z1112⟩,⟨(R u108 Z1859 108),(R Z5748 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7040,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4523 u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1250 57),Z5347,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),Z5868,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,(R (R Z7413 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z667 46),Z4750,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1436,(R Z5464 u106 106),Z1436,Z1436⟩,⟨(R Z2607 u116 116),(R Z6454 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R Z3931 u102 102),Z88,Z88⟩,⟨(R Z942 u20 20),Z4954,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1706,Z5682,Z1706,Z1706⟩,⟨Z2853,(R Z6860 u111 111),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z336 7),Z4291,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5237 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,(R Z5766 u106 106),Z1923,Z1923⟩,⟨(R u121 Z3056 121),Z7083,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z529,(R Z4565 u106 106),Z529,Z529⟩,⟨Z1316,(R Z5369 u102 102),Z1316,Z1316⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z6018 u111 111),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3439,(R Z7512 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),(R Z4802 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5494,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2655,Z6626,Z2655,Z2655⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4856 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1580 93),(R Z5599 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u52 Z2683 52),(R Z6745 u111 111),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z194,Z4046,Z194,Z194⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5002 u102 102) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1782,(R (R Z5711 u102 102) u106 106),Z1782,Z1782⟩,⟨Z2877,Z6906,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z424 65),(R Z4427 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R Z5276 u106 106),Z1191,Z1191⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5802,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7204,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z576 108),Z4618,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1373,Z5405,Z1373,Z1373⟩,⟨Z2413,Z6166,Z2413,Z2413⟩,⟨Z3506,(R Z7644 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4889,Z873,Z873⟩,⟨Z1604,Z5639,Z1604,Z1604⟩,⟨Z2761,(R Z6782 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R Z295 u102 102),Z4097,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1077,(R Z5020 u106 106),Z1077,Z1077⟩,⟨Z1818,(R Z5730 u102 102),Z1818,Z1818⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,Z4482,Z462,Z462⟩,⟨Z1222,Z5315,Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z7272,Z3341,Z3341⟩⟩,⟨⟨Z632,Z4722,Z632,Z632⟩,⟨Z1424,Z5450,Z1424,Z1424⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z4932,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1666 1),(R Z5663 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,(R Z6819 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z324 71),Z4239,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,Z5056,Z1118,Z1118⟩,⟨Z1879,(R Z5752 u102 102),Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z7046,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z497,(R Z4535 u102 102),Z497,Z497⟩,⟨(R u121 Z1270 121),(R Z5353 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2219 108),Z5872,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3413,(R (R Z7424 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z684,Z4778,Z684,Z684⟩,⟨Z1443,(R Z5469 u106 106),Z1443,Z1443⟩,⟨(R Z2612 u116 116),(R Z6494 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z4961,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1726,Z5694,Z1726,Z1726⟩,⟨Z2857,Z6884,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5247 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z5776 u106 106),Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R Z7128 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z540,(R Z4570 u106 106),Z540,Z540⟩,⟨Z1326,(R Z5373 u106 106),Z1326,Z1326⟩,⟨(R u46 Z2296 46),Z6046,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3446,(R Z7536 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4810,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5498,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2659,Z6715,Z2659,Z2659⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4860 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1584,(R Z5608 u106 106),Z1584,Z1584⟩,⟨Z2719,Z6752,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,(R Z5007 u102 102),Z1030,Z1030⟩,⟨Z1790,(R (R Z5715 u102 102) u106 106),Z1790,Z1790⟩,⟨(R u104 Z2907 104),Z6924,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4445,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,Z5288,Z1202,Z1202⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5810,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7217 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u108 Z587 108),Z4630,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨(R Z2423 u48 48),Z6182,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3522,(R (R Z7745 u28 28) u111 111),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z4893,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2769 u125 125),Z6793,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z303 7),Z4111,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1097 u30 30),Z5031,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u52 Z1834 52),(R Z5740 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2956 121),Z6975,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,Z4502,Z477,Z477⟩,⟨(R u84 Z1226 84),Z5319,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2143 46),Z5858,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3355,(R (R Z7297 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z644 93),Z4739,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1428 84),(R Z5455 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2550 121),Z6370,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z4940,Z910,Z910⟩,⟨(R u65 Z1692 65),(R Z5668 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2840,(R Z6839 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z328 71),(R Z4269 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,Z5199,Z1124,Z1124⟩,⟨Z1908,(R Z5757 u106 106),Z1908,Z1908⟩,⟨(R u57 Z3032 57),Z7061,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z514,(R Z4546 u102 102),Z514,Z514⟩,⟨(R u121 Z1277 121),Z5360,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z5970 u80 80),Z2230,Z2230⟩,⟨Z3424,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4788 u102 102),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u93 Z1481 93),Z5478,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u52 Z2619 52),(R Z6538 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4005 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z4979,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1741,Z5698,Z1741,Z1741⟩,⟨Z2862,Z6888,Z2862,Z2862⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4331 u106 106),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),Z5257,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5780 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3107 108),(R Z7136 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z545,(R Z4578 u106 106),Z545,Z545⟩,⟨Z1338,(R Z5378 u106 106),Z1338,Z1338⟩,⟨(R Z2321 u61 61),Z6070,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,(R Z7588 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),Z4835,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),Z5504,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2663 u116 116),Z6720,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4865 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1589,(R Z5613 u106 106),Z1589,Z1589⟩,⟨(R (R Z2743 u54 54) u61 61),Z6756,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4078 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5011 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1799,(R Z5720 u102 102),Z1799,Z1799⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6934 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z446,Z4465,Z446,Z446⟩,⟨(R u84 Z1209 84),Z5298,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2091 57),Z5826,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨Z1389,Z5416,Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z6230,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7769,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4901,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1643,(R Z5654 u102 102),Z1643,Z1643⟩,⟨(R u126 Z2803 126),Z6798,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4119,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5043,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1851 104),(R Z5744 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z487,(R (R Z4515 u102 102) u106 106),Z487,Z487⟩,⟨Z1235,Z5340,Z1235,Z1235⟩,⟨Z2200,Z5862,Z2200,Z2200⟩,⟨Z3373,(R Z7354 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z654,Z4745,Z654,Z654⟩,⟨Z1432,(R Z5460 u102 102),Z1432,Z1432⟩,⟨(R u52 Z2564 52),Z6418,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z4947,Z935,Z935⟩,⟨(R u65 Z1700 65),Z5674,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2848,(R Z6847 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4278,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R Z5212 u106 106),Z1128,Z1128⟩,⟨(R Z1919 u102 102),(R Z5762 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3046 121),(R Z7071 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z522,(R Z4553 u106 106),Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5364 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z5990 u28 28),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3430,(R Z7491 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4794,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5484,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2629,Z6570,Z2629,Z2629⟩,Z3649⟩⟩,⟨⟨⟨Z163,(R Z4010 u106 106),Z163,Z163⟩,⟨(R u84 Z1002 84),Z4985,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1761 u102 102),Z5702,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2866,Z6892,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),Z4346,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5263 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5784 u106 106),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3208 126),(R Z7189 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,(R Z4586 u106 106),Z551,Z551⟩,⟨Z1358,Z5384,Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),Z6114,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,(R (R Z7594 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z770,Z4846,Z770,Z770⟩,⟨Z1558,(R Z5587 u102 102),Z1558,Z1558⟩,⟨(R u52 Z2668 52),Z6732,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u48 48),(R Z4853 u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1571,Z5594,Z1571,Z1571⟩,⟨(R u52 Z2677 52),(R Z6738 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u84 Z186 84),Z4030,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1013 84),Z4999,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1770,Z5707,Z1770,Z1770⟩,⟨Z2874,Z6900,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),Z4362,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5273 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5790,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7201 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4601,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z5394,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6138,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3501,Z7622,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z4877,Z859,Z859⟩,⟨(R u93 Z1595 93),Z5626,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2755,(R Z6769 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z287,(R Z4084 u106 106),Z287,Z287⟩,⟨(R u93 Z1067 93),(R Z5017 u106 106),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1815,(R Z5727 u102 102),Z1815,Z1815⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,(R Z4475 u106 106),Z456,Z456⟩,⟨(R u84 Z1219 84),Z5310,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),Z5835,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,Z7258,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z628 93),Z4691,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1421,Z5446,Z1421,Z1421⟩,⟨(R u121 Z2535 121),(R Z6318 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z4927 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5660 u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2821 u102 102),(R Z6815 u111 111),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z320 71),Z4221,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5049,Z1114,Z1114⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5749 u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z3019 57),Z7042,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4529 u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1256 u29 29),Z5349,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2212 u44 44),Z5869,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R Z7416 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u46 Z670 46),Z4768,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1437 84),(R Z5465 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2608 u116 116),Z6462,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3935 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z4955 u102 102),Z943,Z943⟩,⟨Z1712,Z5684,Z1712,Z1712⟩,⟨Z2854,Z6863,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z339 7),Z4303,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5241,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R Z5767 u106 106),Z1931,Z1931⟩,⟨(R u121 Z3057 121),Z7084,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z531,(R Z4566 u106 106),Z531,Z531⟩,⟨Z1317,(R Z5370 u102 102),Z1317,Z1317⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6026,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3441,(R Z7523 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R Z4803 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5495,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2656,Z6650,Z2656,Z2656⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R Z4857 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1581 93),(R Z5600 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z6749 u80 80),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5003 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1787,(R (R Z5712 u102 102) u106 106),Z1787,Z1787⟩,⟨Z2878,Z6910,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4430 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,Z5277,Z1196,Z1196⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5804,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7206,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z581 108),Z4619,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨Z2415,Z6170,Z2415,Z2415⟩,⟨Z3517,(R Z7645 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,Z4890,Z881,Z881⟩,⟨Z1606,Z5640,Z1606,Z1606⟩,⟨Z2764,(R (R Z6783 u28 28) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u102 102),Z4099,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1079,Z5023,Z1079,Z1079⟩,⟨(R u52 Z1821 52),(R Z5731 u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2952 121),Z6964,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z467,Z4490,Z467,Z467⟩,⟨Z1223,(R Z5316 u102 102),Z1223,Z1223⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7275 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z635 93),Z4734,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1425 84),Z5451,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2544 121),Z6354,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z4933,Z907,Z907⟩,⟨(R u1 Z1672 1),(R Z5664 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,Z6822,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),Z4246,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,Z5196,Z1119,Z1119⟩,⟨Z1893,(R Z5753 u106 106),Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7052,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z499,(R Z4539 u102 102),Z499,Z499⟩,⟨(R u121 Z1271 121),Z5354,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),Z5954,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3415,(R (R Z7444 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z686,Z4781,Z686,Z686⟩,⟨(R u93 Z1475 93),(R Z5470 u106 106),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2613,Z6502,Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z4962,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1729,Z5695,Z1729,Z1729⟩,⟨Z2858,Z6885,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),(R Z4326 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5248 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z5777 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3069,(R Z7129 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z541,(R Z4571 u106 106),Z541,Z541⟩,⟨Z1328,(R Z5374 u106 106),Z1328,Z1328⟩,⟨(R u46 Z2297 46),Z6054,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3447,(R Z7549 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R Z4827 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),Z5500,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2660 u116 116),(R Z6716 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4862 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1585,(R Z5609 u106 106),Z1585,Z1585⟩,⟨Z2735,Z6753,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4063,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5008 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1791,(R (R Z5716 u102 102) u106 106),Z1791,Z1791⟩,⟨Z2908,Z6925,Z2908,Z2908⟩⟩,⟨⟨Z436,Z4448,Z436,Z436⟩,⟨(R Z1203 u20 20),Z5289,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z5815,Z2083,Z2083⟩,⟨Z3317,Z7220,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z588 108),Z4646,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1386,Z5411,Z1386,Z1386⟩,⟨(R Z2425 u48 48),(R Z6194 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3524,(R Z7747 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z4895,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5647,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2770 u125 125),Z6794,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5033,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1845 104),(R Z5741 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2957 121),(R Z6982 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z478,Z4506,Z478,Z478⟩,⟨(R u84 Z1227 84),Z5321,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2154 46),Z5859,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3357,(R Z7299 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z647,(R Z4740 u102 102),Z647,Z647⟩,⟨(R u84 Z1429 84),(R Z5456 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2551 121),Z6374,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z4941 u102 102),Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5669 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z6840 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R Z4271 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,Z5200,Z1125,Z1125⟩,⟨Z1909,(R Z5758 u106 106),Z1909,Z1909⟩,⟨(R u57 Z3033 57),(R Z7068 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z515,(R Z4547 u102 102),Z515,Z515⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5361,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨Z3425,(R (R Z7452 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4789 u106 106),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u52 Z2620 52),(R Z6542 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R Z4006 u102 102),Z141,Z141⟩,⟨(R u84 Z998 84),(R Z4980 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1754,Z5699,Z1754,Z1754⟩,⟨Z2863,Z6889,Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4334,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1161 71),(R (R Z5258 u102 102) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R Z5781 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7145,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z546,(R Z4579 u106 106),Z546,Z546⟩,⟨Z1339,(R Z5379 u106 106),Z1339,Z1339⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6074,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3469,(R Z7589 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4838 u102 102),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u126 Z1545 126),Z5506,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2664 u116 116),(R Z6721 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4866 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u93 Z1590 93),(R Z5614 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6757,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4079 u102 102),Z247,Z247⟩,⟨(R u93 Z1054 93),(R Z5012 u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1805,(R Z5722 u102 102),Z1805,Z1805⟩,⟨(R u57 Z2940 57),(R Z6935 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z450,(R Z4469 u102 102),Z450,Z450⟩,⟨Z1212,Z5301,Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z620 u29 29),Z4681,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R Z5432 u102 102),Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z6262,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7822,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨Z897,Z4903,Z897,Z897⟩,⟨(R Z1654 u128 128),(R Z5655 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2807 126),(R Z6803 u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4191,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5044,Z1105,Z1105⟩,⟨(R u108 Z1853 108),(R Z5745 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6995 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4516 u102 102) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1239 57),(R Z5341 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z5864,Z2202,Z2202⟩,⟨Z3375,(R Z7399 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z657,Z4746,Z657,Z657⟩,⟨Z1433,(R Z5461 u102 102),Z1433,Z1433⟩,⟨(R u52 Z2576 52),Z6422,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z4949,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),Z5677,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2850,Z6848,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),Z4282,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨(R Z1920 u102 102),(R Z5763 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z3047 121),(R (R Z7072 u28 28) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z523,(R Z4554 u106 106),Z523,Z523⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5365 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5998,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3433,Z7493,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),Z4796,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5485,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2632,Z6602,Z2632,Z2632⟩,Z3651⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4011 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4991 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1762 u106 106),Z5703,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2868,Z6893,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z396 1),Z4347,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R Z5266 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5785 u106 106),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7191 u80 80),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z557,(R Z4587 u106 106),Z557,Z557⟩,⟨(R Z1362 u28 28),Z5387,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6118,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z775,Z4848,Z775,Z775⟩,⟨Z1559,(R Z5588 u106 106),Z1559,Z1559⟩,⟨(R u52 Z2669 52),(R Z6733 u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z4854 u102 102),Z811,Z811⟩,⟨Z1572,Z5597,Z1572,Z1572⟩,⟨(R u52 Z2678 52),Z6740,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u84 Z187 84),Z4038,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5000,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1773,(R (R Z5708 u102 102) u106 106),Z1773,Z1773⟩,⟨Z2875,Z6903,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),Z4366,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5274 u106 106),Z1182,Z1182⟩,⟨(R u104 Z2062 104),Z5791,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7202,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z4602,Z574,Z574⟩,⟨Z1370,Z5396,Z1370,Z1370⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6142,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3503,(R Z7631 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z4878,Z864,Z864⟩,⟨Z1597,Z5627,Z1597,Z1597⟩,⟨Z2757,(R Z6779 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z290,Z4086,Z290,Z290⟩,⟨Z1072,(R Z5018 u106 106),Z1072,Z1072⟩,⟨Z1816,(R Z5728 u102 102),Z1816,Z1816⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6949 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,(R Z4476 u106 106),Z459,Z459⟩,⟨(R u84 Z1220 84),Z5311,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),Z5836,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z7265,Z3337,Z3337⟩⟩,⟨⟨Z629,Z4698,Z629,Z629⟩,⟨(R u84 Z1422 84),Z5448,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2538 121),(R Z6322 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z4929,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,(R Z5661 u102 102),Z1659,Z1659⟩,⟨Z2825,Z6817,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4230,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1115,Z5052,Z1115,Z1115⟩,⟨Z1871,(R Z5750 u102 102),Z1871,Z1871⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4530 u102 102),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5350,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),Z5870,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,(R (R Z7420 u80 80) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R Z673 u30 30),(R Z4773 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1438 84),(R Z5467 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2610 u116 116),Z6466,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R Z4956 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨Z2855,(R Z6866 u111 111),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z340 7),Z4306,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1933 46),(R Z5774 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3058 121),(R Z7097 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R Z4567 u106 106),Z535,Z535⟩,⟨Z1322,(R Z5371 u102 102),Z1322,Z1322⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6030,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3443,(R Z7524 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4807,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5496,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2657,Z6713,Z2657,Z2657⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4858 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1582 93),(R Z5602 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6750,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4058,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5004 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1788,(R (R Z5713 u102 102) u106 106),Z1788,Z1788⟩,⟨(R u52 Z2885 52),Z6919,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4431 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5286,Z1197,Z1197⟩,⟨(R u104 Z2075 104),Z5806,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7208,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z582 108),Z4625,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1377,Z5407,Z1377,Z1377⟩,⟨Z2418,(R Z6174 u80 80),Z2418,Z2418⟩,⟨Z3519,(R Z7734 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z4891,Z882,Z882⟩,⟨Z1614,Z5641,Z1614,Z1614⟩,⟨(R Z2766 u125 125),(R Z6785 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4107,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1082,Z5026,Z1082,Z1082⟩,⟨Z1822,(R Z5738 u102 102),Z1822,Z1822⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z469,Z4491,Z469,Z469⟩,⟨Z1224,(R Z5317 u106 106),Z1224,Z1224⟩,⟨(R Z2131 u106 106),Z5856,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3352,Z7277,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z637 93),Z4736,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1426,Z5453,Z1426,Z1426⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z4937,Z908,Z908⟩,⟨(R u1 Z1677 1),(R Z5666 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2836,Z6831,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),Z4251,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R Z5197 u102 102),Z1121,Z1121⟩,⟨Z1894,(R Z5755 u106 106),Z1894,Z1894⟩,⟨(R u57 Z3030 57),(R Z7058 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,(R Z4542 u102 102),Z503,Z503⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5357,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2224 108),Z5958,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3417,(R (R Z7445 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z695,Z4784,Z695,Z695⟩,⟨(R u93 Z1476 93),(R Z5471 u106 106),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u52 Z2614 52),Z6530,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z4963,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,Z5696,Z1735,Z1735⟩,⟨Z2859,(R Z6886 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4327 u102 102),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1148 7),Z5250,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z5778 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7130 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z543,(R Z4575 u106 106),Z543,Z543⟩,⟨Z1336,(R Z5376 u106 106),Z1336,Z1336⟩,⟨Z2306,Z6058,Z2306,Z2306⟩,⟨Z3449,(R Z7568 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z742 71),(R Z4828 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2661 u116 116),Z6717,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4863 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1586,(R Z5611 u106 106),Z1586,Z1586⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5009 u102 102),Z1046,Z1046⟩,⟨Z1794,(R Z5717 u102 102),Z1794,Z1794⟩,⟨(R u104 Z2914 104),Z6931,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z440,Z4457,Z440,Z440⟩,⟨(R Z1205 u20 20),Z5290,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z5823,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z592 108),Z4673,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1387,Z5412,Z1387,Z1387⟩,⟨Z2427,Z6202,Z2427,Z2427⟩,⟨Z3527,(R (R Z7751 u28 28) u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),Z4898,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1634,Z5650,Z1634,Z1634⟩,⟨(R Z2771 u125 125),Z6795,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5034,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),(R Z5742 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2961 121),(R Z6992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,Z4510,Z480,Z480⟩,⟨Z1228,Z5324,Z1228,Z1228⟩,⟨(R (R Z2160 u44 44) u58 58),Z5860,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3359,(R Z7300 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4741 u106 106),Z652,Z652⟩,⟨Z1430,(R Z5458 u102 102),Z1430,Z1430⟩,⟨Z2556,Z6398,Z2556,Z2556⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z4942 u106 106),Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5670 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2843,(R Z6841 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),(R Z4274 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,Z5206,Z1126,Z1126⟩,⟨Z1911,(R Z5759 u106 106),Z1911,Z1911⟩,⟨(R u57 Z3034 57),(R Z7069 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z518,(R Z4550 u102 102),Z518,Z518⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5362,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2241 u111 111),Z5978,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3427,(R Z7461 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4790,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u93 Z1485 93),Z5482,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u52 Z2623 52),(R Z6546 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3645⟩⟩,⟨⟨⟨Z159,(R Z4007 u102 102),Z159,Z159⟩,⟨(R u84 Z999 84),(R Z4981 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5700,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2864,Z6890,Z2864,Z2864⟩⟩,⟨⟨Z387,Z4338,Z387,Z387⟩,⟨(R u71 Z1163 71),(R Z5260 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z5782 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),(R Z7155 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z547,(R Z4582 u106 106),Z547,Z547⟩,⟨Z1340,(R Z5380 u106 106),Z1340,Z1340⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6102,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3470,(R Z7590 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z764,(R Z4839 u106 106),Z764,Z764⟩,⟨(R u126 Z1546 126),Z5507,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2665,Z6723,Z2665,Z2665⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4867 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u93 Z1591 93),(R Z5615 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2746,(R Z6761 u111 111),Z2746,Z2746⟩⟩,⟨⟨Z267,(R Z4080 u102 102),Z267,Z267⟩,⟨Z1056,(R Z5013 u106 106),Z1056,Z1056⟩,⟨Z1808,(R Z5723 u102 102),Z1808,Z1808⟩,⟨(R u57 Z2941 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,(R Z4470 u102 102),Z452,Z452⟩,⟨(R u84 Z1213 84),Z5305,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2097 57),Z5828,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z621,Z4682,Z621,Z621⟩,⟨Z1391,(R Z5433 u106 106),Z1391,Z1391⟩,⟨(R u57 Z2518 57),(R Z6294 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z7831 u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z4921,Z899,Z899⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5657 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2809 126),(R Z6808 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4195,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5046,Z1108,Z1108⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5746 u102 102),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7002,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4521 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u57 Z1244 57),(R Z5342 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2206,Z5866,Z2206,Z2206⟩,⟨Z3382,(R Z7400 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z663,Z4748,Z663,Z663⟩,⟨(R u84 Z1434 84),(R Z5462 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6446,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4950,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),Z5679,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2851,Z6849,Z2851,Z2851⟩⟩,⟨⟨Z334,Z4283,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1921 u102 102),(R Z5764 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z3048 121),(R Z7074 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z525,(R Z4555 u106 106),Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5367 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2277 108),Z6002,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3434,Z7494,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z713 7),Z4797,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5486,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2651,Z6606,Z2651,Z2651⟩,Z3661⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4014,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),(R Z4992 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5704,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2869,Z6894,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z398 1),Z4350,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5269 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R Z5786 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,(R (R Z7192 u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4590,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),Z5391,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6126,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3491,Z7598,Z3491,Z3491⟩⟩,⟨⟨Z779,(R (R Z4849 u102 102) u106 106),Z779,Z779⟩,⟨Z1560,Z5589,Z1560,Z1560⟩,⟨(R u52 Z2671 52),Z6734,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4855 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1574 u29 29),(R (R Z5598 u102 102) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u52 Z2680 52),Z6741,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z189,Z4042,Z189,Z189⟩,⟨(R (R u84 Z1019 84) u116 116),Z5001,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1779,(R (R Z5709 u102 102) u106 106),Z1779,Z1779⟩,⟨Z2876,Z6905,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),(R Z4426 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R Z5275 u106 106),Z1184,Z1184⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5793,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z3255,Z7203,Z3255,Z3255⟩⟩,⟨⟨Z575,Z4610,Z575,Z575⟩,⟨Z1372,Z5403,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6158 u111 111),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3505,(R Z7633 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4880,Z869,Z869⟩,⟨Z1598,Z5638,Z1598,Z1598⟩,⟨Z2758,(R Z6781 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z294,Z4091,Z294,Z294⟩,⟨Z1076,(R Z5019 u106 106),Z1076,Z1076⟩,⟨Z1817,(R Z5729 u102 102),Z1817,Z1817⟩,⟨(R u121 Z2949 121),Z6958,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z460,Z4478,Z460,Z460⟩,⟨(R u84 Z1221 84),Z5314,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2125 121),Z5853,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R Z7269 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z631 93),Z4702,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1423,Z5449,Z1423,Z1423⟩,⟨(R u121 Z2541 121),(R Z6346 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),Z4931,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1663 1),(R Z5662 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,Z6818,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,Z5054,Z1116,Z1116⟩,⟨Z1877,(R Z5751 u102 102),Z1877,Z1877⟩,⟨(R u57 Z3021 57),Z7045,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z496,(R Z4531 u102 102),Z496,Z496⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5352 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 Z2217 108),Z5871,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3390,(R Z7423 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z683,(R Z4774 u106 106),Z683,Z683⟩,⟨(R u84 Z1440 84),(R Z5468 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2611,Z6490,Z2611,Z2611⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z4960,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1724,Z5693,Z1724,Z1724⟩,⟨Z2856,Z6868,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z342 7),Z4308,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z1942 46),(R Z5775 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3059 121),Z7107,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,(R Z4568 u106 106),Z538,Z538⟩,⟨Z1325,(R Z5372 u102 102),Z1325,Z1325⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3445,Z7532,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4808,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5497,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2658,Z6714,Z2658,Z2658⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z4859 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1583 93),(R Z5606 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6751,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4059,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5006 u102 102),Z1023,Z1023⟩,⟨Z1789,(R (R Z5714 u102 102) u106 106),Z1789,Z1789⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6922 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4434,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,Z5287,Z1198,Z1198⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5808,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7212 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z586,Z4627,Z586,Z586⟩,⟨Z1379,Z5409,Z1379,Z1379⟩,⟨Z2420,Z6178,Z2420,Z2420⟩,⟨Z3521,(R Z7741 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,Z4892,Z884,Z884⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5642,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2767 u125 125),(R Z6786 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4110,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1088,Z5030,Z1088,Z1088⟩,⟨(R u52 Z1828 52),(R Z5739 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2955 121),Z6974,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,Z4494,Z472,Z472⟩,⟨(R u84 Z1225 84),Z5318,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2141 46),Z5857,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3353,(R Z7280 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z641 93),Z4738,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1427,(R (R Z5454 u102 102) u106 106),Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z6362 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4939,Z909,Z909⟩,⟨(R u65 Z1689 65),(R Z5667 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2839,Z6832,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z327 71),Z4266,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,(R Z5198 u106 106),Z1123,Z1123⟩,⟨Z1897,(R Z5756 u106 106),Z1897,Z1897⟩,⟨(R u57 Z3031 57),Z7060,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z512,(R Z4543 u102 102),Z512,Z512⟩,⟨(R u121 Z1276 121),Z5358,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2225 108),Z5962,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3422,(R (R Z7446 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4787,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u93 Z1479 93),(R Z5472 u106 106),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u52 Z2617 52),(R Z6534 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z4964,Z969,Z969⟩,⟨Z1736,Z5697,Z1736,Z1736⟩,⟨Z2860,Z6887,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z366 71),(R Z4330 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5252,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z5779 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7134 u28 28) u111 111),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z544,(R Z4577 u106 106),Z544,Z544⟩,⟨Z1337,(R Z5377 u106 106),Z1337,Z1337⟩,⟨Z2310,(R Z6062 u28 28),Z2310,Z2310⟩,⟨Z3454,(R Z7578 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),Z4832,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1542 126),Z5503,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2662 u116 116),Z6719,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4864 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1588,(R Z5612 u106 106),Z1588,Z1588⟩,⟨(R (R Z2741 u54 54) u61 61),Z6755,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4074,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5010 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1797,(R Z5719 u102 102),Z1797,Z1797⟩,⟨(R u104 Z2920 104),(R Z6932 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z443,Z4460,Z443,Z443⟩,⟨(R Z1207 u20 20),Z5291,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z5825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7228 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z593 u80 80),Z4674,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1388,Z5415,Z1388,Z1388⟩,⟨Z2507,Z6210,Z2507,Z2507⟩,⟨Z3528,(R Z7753 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4899,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,(R (R Z5653 u102 102) u106 106),Z1637,Z1637⟩,⟨(R u126 Z2800 126),(R Z6796 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4118,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5042,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5743 u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z2962 121),(R Z6993 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,(R (R Z4514 u102 102) u106 106),Z483,Z483⟩,⟨Z1232,Z5325,Z1232,Z1232⟩,⟨Z2189,Z5861,Z2189,Z2189⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z653,Z4742,Z653,Z653⟩,⟨(R u84 Z1431 84),(R Z5459 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨(R u65 Z1698 65),(R Z5671 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2847,(R (R Z6845 u28 28) u111 111),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,Z5207,Z1127,Z1127⟩,⟨Z1914,(R Z5760 u106 106),Z1914,Z1914⟩,⟨(R u121 Z3045 121),(R Z7070 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z519,(R Z4551 u102 102),Z519,Z519⟩,⟨Z1288,(R (R Z5363 u102 102) u106 106),Z1288,Z1288⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5982,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3428,(R (R Z7465 u80 80) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z705,Z4793,Z705,Z705⟩,⟨(R u93 Z1487 93),Z5483,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2626,(R Z6566 u28 28),Z2626,Z2626⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4009 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z4983,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5701,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2865,(R Z6891 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),Z4339,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5262 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5783 u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3206 126),(R Z7188 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z548,(R Z4583 u106 106),Z548,Z548⟩,⟨Z1341,(R Z5381 u106 106),Z1341,Z1341⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6110 u80 80),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3471,(R Z7591 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z769,Z4843,Z769,Z769⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨(R u52 Z2667 52),Z6724,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4870,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u93 Z1592 93),(R Z5616 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2748,Z6763,Z2748,Z2748⟩⟩,⟨⟨Z268,(R Z4082 u106 106),Z268,Z268⟩,⟨(R u93 Z1058 93),(R Z5015 u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1813,(R Z5724 u102 102),Z1813,Z1813⟩,⟨(R u57 Z2945 57),(R Z6938 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4471 u102 102),Z453,Z453⟩,⟨(R u84 Z1215 84),Z5307,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2099 57),Z5829,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R (R Z7254 u28 28) u111 111),Z3326,Z3326⟩⟩,⟨⟨(R Z625 u29 29),Z4683,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1392,(R Z5443 u102 102),Z1392,Z1392⟩,⟨(R u57 Z2521 57),(R Z6298 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z4925,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5658 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 Z2813 126),Z6810,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4211 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1109,Z5047,Z1109,Z1109⟩,⟨(R u104 Z1857 104),(R Z5747 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7009,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4522 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1245 57),Z5346,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z5867,Z2207,Z2207⟩,⟨Z3384,(R (R Z7408 u80 80) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z665 46),Z4749,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1435 84),(R Z5463 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2605,Z6450,Z2605,Z2605⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z4951,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),Z5681,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2852,Z6856,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z335 7),Z4289,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5221,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u102 102),(R Z5765 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z3055 121),(R Z7075 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z526,(R Z4559 u106 106),Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5368 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6006,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3437,(R Z7502 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),Z4798,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5487,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2652,(R Z6618 u111 111),Z2652,Z2652⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4025,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1008 84),Z4996,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5705,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2872,Z6895,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z402 1),Z4358,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R Z5271 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z5787 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z7194 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4598,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z5392,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3498,Z7612,Z3498,Z3498⟩⟩,⟨⟨(R Z780 u48 48),(R Z4850 u102 102),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1562,Z5590,Z1562,Z1562⟩,⟨(R u52 Z2672 52),Z6736,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32754 ok32754)
