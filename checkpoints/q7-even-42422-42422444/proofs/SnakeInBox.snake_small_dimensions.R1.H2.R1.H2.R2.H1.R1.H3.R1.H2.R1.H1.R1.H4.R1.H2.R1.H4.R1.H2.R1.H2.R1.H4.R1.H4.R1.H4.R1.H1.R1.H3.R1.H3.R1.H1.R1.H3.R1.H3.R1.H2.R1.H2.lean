import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 8191183112428646236180) (lf 90117)) (node (lf 53330676293661) (lf 8412724198492798189612) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 9150611991234194735176) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 137999715713060) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017453136398098442) (lf 3457387) (lf 8560145018799807512602) (lf 81000834017453136398098442)) (node (lf 3825524745) (lf 1053941277307781172) (lf 3825524745) (lf 3825524745)) (node (lf 129207314784459) (lf 9150593984532266614870) (lf 129207314784459) (lf 129207314784459)) (node (lf 199018786078794) (lf 1130534363923857512) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1220629) (lf 1026937272333533268) (lf 855775193363628070) (lf 1220629)) (node (lf 3557187619) (lf 9150639002936354357302) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 1103472077786349576) (lf 186922681647124) (lf 186922681647124)) (node (lf 9224480056518695862450) (lf 747672309632122888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 9150485866255372320796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639543) (lf 112158642372672) (lf 8120639543) (lf 8120639543)) (node (lf 15101305045) (lf 1130488178931875862) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8560009903114404757516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7231844335302459260950) (lf 1597575)) (node (lf 6644080675) (lf 8855256909476329340980) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289221) (lf 8265105227498765598796) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 137999849930790) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385041) (lf 3449251) (lf 7231952427191074488352) (lf 385041)) (node (lf 15772115117) (lf 837769594705231926) (lf 15772115117) (lf 15772115117)) (node (lf 121509793849485) (lf 8634112174264247173210) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324271) (lf 6051198663690790535176) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295408773) (lf 123154363039840) (lf 8781505959779352690736) (lf 14295408773)) (node (lf 11363446580124630417428) (lf 102263037624378) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134423) (lf 1103503963624030216) (lf 14430134423) (lf 14430134423)) (node (lf 16712130791) (lf 7231979435594699227144) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 8486484144393913319452) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1117010363385823296) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664121374) (lf 1103503964563554326) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 7010591487311040937996) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 7231952421693516349462) (lf 9463472261)) (node (lf 6778429477) (lf 8265042163909842763828) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821735768226848774) (lf 9150621000632472748108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 1130534360165761072) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473613) (lf 85770967187484) (lf 6789149506826970382372) (lf 3288473613)) (node (lf 11611185293) (lf 900819989488533558) (lf 11611185293) (lf 11611185293)) (node (lf 7449731143) (lf 8855491120846208843872) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 8412526031313100505116) (lf 909828284765225016) (lf 12282224791)) (node (lf 34638441930791) (lf 9150566947541339553850) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950549) (lf 1103473177566429196) (lf 16711950549) (lf 16711950549)) (node (lf 2056379) (lf 5903624713299868942348) (lf 2056379) (lf 2056379))) (node (node (lf 103914386137229) (lf 9150638988642703196188) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1080989262411497536) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 1130514567479771162) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 6051225691885624573972) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3277151) (lf 6125039693076896153626) (lf 1237127)) (node (lf 3691307043) (lf 9150566944242804670516) (lf 3691307043) (lf 3691307043)) (node (lf 128106595131529) (lf 1026937271729553492) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 134703328313412) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 1008908577555300363) (lf 909817289648947236) (lf 1543675923)) (node (lf 7583703087) (lf 8265123229802647207990) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 1080990362862747750) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 7010483398720960593928) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319061) (lf 9150422815860589019164) (lf 1044942872669372484) (lf 1319061)) (node (lf 100617327796375) (lf 963880277192015936) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 1130491477332590612) (lf 122610379350171) (lf 122610379350171)) (node (lf 991329) (lf 8559964867118130970636) (lf 991329) (lf 991329))) (node (node (lf 4228112407) (lf 837764097147093036) (lf 4228112407) (lf 4228112407)) (node (lf 4362592313) (lf 8855355999663247949896) (lf 4362592313) (lf 4362592313)) (node (lf 15772475619) (lf 1103492970118201376) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 6789140490831622602772) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3162431) (lf 8191237155624174780436) (lf 286731)) (node (lf 10625756967207516225552) (lf 1026915281496997932) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 9150620998433449492552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 1130525563267301412) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479126669) (lf 3244399) (lf 6125057710773940551712) (lf 112710479126669)) (node (lf 3288637449) (lf 837769590544482358) (lf 3288637449) (lf 3288637449)) (node (lf 1053955576194228418) (lf 1026938371241181270) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16040943819) (lf 6051162634893771505672) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046450943836164) (lf 1117009264881107028) (lf 909818389160575014) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 1116992771602710582) (lf 12550840499) (lf 12550840499)) (node (lf 14295916741) (lf 1103478674856214536) (lf 14295916741) (lf 14295916741)) (node (lf 2007221) (lf 6789194527430081380360) (lf 2007221) (lf 2007221))) (node (node (lf 102814874558611) (lf 8486421093999130017820) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 1026937269984591936) (lf 8120705081) (lf 8120705081)) (node (lf 14832803997) (lf 1130493676490096662) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 7010501415318493364236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950718084) (lf 3244363) (lf 6789140491931134230550) (lf 873787397950718084)) (node (lf 1351843) (lf 900818886352961588) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 8265123241897275113548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 1130525563401519142) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3187075) (lf 7231979448788838760480) (lf 647215)) (node (lf 15704998060) (lf 963870381587300406) (lf 15704998060) (lf 15704998060)) (node (lf 120960038027404) (lf 8855491117547673960538) (lf 120960038027404) (lf 120960038027404)) (node (lf 110620845065368920025317422) (lf 7010429355525432049672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 1117024658043895920) (lf 8781695110963702595632) (lf 117110136348821)) (node (lf 101716973740181) (lf 900822188511789114) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 1103512759717183496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 882780298453483528) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635340) (lf 8486511165991677591580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325107) (lf 1053962166686400576) (lf 12819325107) (lf 12819325107)) (node (lf 123710025195679) (lf 1130534358420930582) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 8560117989505461846028) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8781478923887937257494) (lf 10000375941)) (node (lf 125906229436579) (lf 8633995059783214399540) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 9150666036628746534988) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 134702523007032) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139273) (lf 1053928081825431563) (lf 6789194542823244169252) (lf 139273)) (node (lf 103915728511117) (lf 8486421108292781178934) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1080987064327864416) (lf 16040845519) (lf 16040845519)) (node (lf 925745) (lf 6051225685288554807304) (lf 925745) (lf 925745))) (node (node (lf 10805764245) (lf 6863008536317934354460) (lf 8560199078488010473528) (lf 10805764245)) (node (lf 93696104730989123407855654) (lf 8634112156672061128762) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040021) (lf 1130507969470382092) (lf 2040021) (lf 2040021)) (node (lf 2007229) (lf 6789068428839538032652) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939732) (lf 1116978477951549468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356211759) (lf 1080990361923141696) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101304993) (lf 1103472079396962336) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 7231817312605183361044) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 720660607472500762) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 8634085131775761973300) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 1053958869493825620) (lf 50032947060803) (lf 50032947060803)) (node (lf 132506789388489) (lf 138002265882694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812127763) (lf 123151745286151) (lf 8560289139485441769508) (lf 1812127763)) (node (lf 62126769446957) (lf 981884782781349942) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1117021358905032810) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8560009900915381501960) (lf 2007251) (lf 2007251))) (node (node (lf 12416458889) (lf 963856087936139292) (lf 1044957166320730182) (lf 12416458889)) (node (lf 135801968320663) (lf 1053952271081603136) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 1130494775867523092) (lf 122610245066907) (lf 122610245066907)) (node (lf 794689) (lf 6789095450437302304780) (lf 794689) (lf 794689))) (node (node (lf 10805829783) (lf 1008900880973955116) (lf 10805829783) (lf 10805829783)) (node (lf 35737953509409) (lf 9150539933640156676168) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772442787) (lf 1103509462792863776) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 8560027921910960783380) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 1071938082557181972) (lf 548899)) (node (lf 15100813471) (lf 9150666019036560490540) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 1053952272424058952) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 1103478676869480486) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 3482023) (lf 6789149504627947126816) (lf 112711552835717)) (node (lf 7046733833) (lf 7896044233139708969014) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 1053959969005453398) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 7231754255613330292744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408787) (lf 117656804900950) (lf 8560289140584953397286) (lf 14295408787)) (node (lf 12282388643) (lf 963872580610555962) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1103486371437723656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 8560081958509419560968) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 8486457122796149047324) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 1117009263874179136) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 1103483073842315286) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 6789149493632830849036) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 8560036930209727168534) (lf 2483101701)) (node (lf 12013854883) (lf 981883680853590068) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 981896877409255500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071984270166999206) (lf 1103483075587145776) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695889) (lf 100064618266635) (lf 8191237162221244547104) (lf 1695889)) (node (lf 26941055082509) (lf 1035927976698970166) (lf 26941055082509) (lf 26941055082509)) (node (lf 647243) (lf 1080983765792981082) (lf 647243) (lf 647243)) (node (lf 132507192090831) (lf 8191020976244990836744) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447049751) (lf 136348502573176) (lf 8191210153817619808312) (lf 47832447049751)) (node (lf 101716973625493) (lf 8855355991966666555450) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761493) (lf 1103464381473275916) (lf 1761493) (lf 1761493)) (node (lf 8121032761) (lf 8781532959386884407304) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521223397517) (lf 1008892086894460956) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 1026943867054456896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973774) (lf 1130493676758532122) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293463) (lf 8781532961585907662860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8560145016600784257046) (lf 13221666949)) (node (lf 125906229436549) (lf 9150539922645040398388) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 963886876946251860) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032805) (lf 1130525564609478712) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731940489) (lf 98960341893131) (lf 7231952429390097743908) (lf 9731940489)) (node (lf 4228259887) (lf 918834387998048310) (lf 4228259887) (lf 4228259887)) (node (lf 7584096333) (lf 1035953267077333092) (lf 7584096333) (lf 7584096333)) (node (lf 16175186096) (lf 7231817306008113594376) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805764233) (lf 8264961085922410414108) (lf 882809985267433534) (lf 10805764233)) (node (lf 105015777091751) (lf 8855491099955487916090) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040009) (lf 1130514566540247052) (lf 2040009) (lf 2040009)) (node (lf 8523735103) (lf 7453151215494289850380) (lf 8523735103) (lf 8523735103))) (node (node (lf 1302559) (lf 810742499382820908) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 1117021358502264896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1130500274231050272) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 6125039689778361270292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106507) (lf 3506533) (lf 747682205236772890) (lf 106507)) (node (lf 1035927981061849222) (lf 8486529193584326639668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 8486484176279750525014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461640) (lf 138004682096710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 136348502523968) (lf 8560081975002093977638) (lf 12013707411)) (node (lf 11879678096) (lf 9150593966940080570422) (lf 11879678096) (lf 11879678096)) (node (lf 14698602707) (lf 1103463281693196296) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 6789140484234552836104) (lf 2023635) (lf 2023635))) (node (node (lf 828750302433935496) (lf 1035913683047809052) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 954875276826345536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1103486372243030036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 1116987273641459756) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 9150566955237920948296) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1103473179177041956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 8560036929110215540756) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8191048005539336503318) (lf 1335429)) (node (lf 15100813457) (lf 8043600170231632674868) (lf 15100813457) (lf 15100813457)) (node (lf 112713432342661) (lf 8855392030659290234956) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 1130507971215212582) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891648401540) (lf 3506547) (lf 7010555469509138186272) (lf 918828891648401540)) (node (lf 7046897673) (lf 8486340043499488362550) (lf 7046897673) (lf 7046897673)) (node (lf 5167947789) (lf 8634085152666482901082) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574767) (lf 8559919828922833928200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312389) (lf 1035951068658057312) (lf 7453313364872084783152) (lf 10537312389)) (node (lf 1482805) (lf 1035930175722225722) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 134699301781512) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 7453313342881852227592) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983818403986) (lf 8265105201110486532124) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814629402) (lf 1026938369496236096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701855) (lf 134700241305622) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 7010555458514021908492) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 792716002487304214) (lf 4630618117)) (node (lf 1351717) (lf 1053941275965259828) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 8634103159368411021388) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 138000521019440) (lf 1908841) (lf 1908841))) (node (node (lf 113260302041222) (lf 123154362793995) (lf 1044923081460072480) (lf 113260302041222)) (node (lf 11879686309) (lf 100064014368822) (lf 11879686309) (lf 11879686309)) (node (lf 5302214727) (lf 8855464099248444571744) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796814) (lf 6051207670890045292552) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10256777044239291965446) (lf 8412490002516081475612) (lf 7453367412465659838520) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 954865384040333370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868617) (lf 1103469879031496716) (lf 16711868617) (lf 16711868617)) (node (lf 16712016057) (lf 1071931485487415304) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186389) (lf 8634112140179386712092) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 1117015860944044096) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926440472734) (lf 1130504671874973722) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244315) (lf 7231799298206673846292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3490139) (lf 8781532967083465801750) (lf 188423)) (node (lf 1026919682161262724) (lf 9150548929844295155764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028745) (lf 9150593983432754987092) (lf 7047028745) (lf 7047028745)) (node (lf 8121032777) (lf 1130514569895690302) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879456905) (lf 1026919677798285323) (lf 8781478931584518651940) (lf 11879456905)) (node (lf 7449600047) (lf 8265105215404137693238) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473472877428752) (lf 1117018060370149476) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 974899) (lf 6051252706886319079432) (lf 974899) (lf 974899))) (node (node (lf 1237129) (lf 9150404801462079504412) (lf 8560289153779092930622) (lf 1237129)) (node (lf 135802102669479) (lf 1080966173606936634) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275530) (lf 1130534357749841932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040497) (lf 6493929530858903093260) (lf 1040497) (lf 1040497))) (node (node (lf 6375612447) (lf 9150404810258172526636) (lf 6375612447) (lf 6375612447)) (node (lf 12819316894) (lf 136347898544192) (lf 12819316894) (lf 12819316894)) (node (lf 15504023779) (lf 1103489671583268896) (lf 15504023779) (lf 15504023779)) (node (lf 3408169) (lf 720657308937617428) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42334217805837) (lf 3457383) (lf 7231952423892539605018) (lf 42334217805837)) (node (lf 7046750245) (lf 8855473082258443518004) (lf 7046750245) (lf 7046750245)) (node (lf 120410416455883) (lf 8412724221582542372950) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 1103509466953613406) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 7453313359374526644262) (lf 14161207443)) (node (lf 16107577488) (lf 8634112154473037873206) (lf 16107577488) (lf 16107577488)) (node (lf 14698569875) (lf 1103466580228128776) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 85770363207708) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558581) (lf 1026932871938015296) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 1103503964429336596) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 6789122472035066576908) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1008916276150272072) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1103483074781839396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 8191147083631627206676) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 8560117993903508357140) (lf 155653)) (node (lf 10625612834976808796176) (lf 8855446056262632734764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 1026930674659786824) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 1103492970386636836) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017453136196747268) (lf 3506539) (lf 882790194058133530) (lf 81000834017453136196747268)) (node (lf 7046897703) (lf 9150666023434607001652) (lf 7046897703) (lf 7046897703)) (node (lf 120410416439491) (lf 1008923972731666518) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 5460866824533992112136) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801122323) (lf 1035944471588290644) (lf 8191210143922015158310) (lf 46732801122323)) (node (lf 3959873587) (lf 1053942376819408950) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1130493675550572552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 7453232278088559411208) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 900805695837372444) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 963886874261880896) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1103469879702585366) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8781370831999322030092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3457353) (lf 720658408449245206) (lf 1335443)) (node (lf 3422871587) (lf 9150404814656219037748) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 8855401037858544992332) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 1103492970520854566) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385035) (lf 3473785) (lf 828750297064472608) (lf 385035)) (node (lf 15772115107) (lf 900819985864589366) (lf 15772115107) (lf 15772115107)) (node (lf 121509793800333) (lf 8855473103149164445786) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 6124985639985762959368) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295670933) (lf 123153758814219) (lf 882802288686039088) (lf 14295670933)) (node (lf 1387137825643986964) (lf 7527172404258653405242) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 1130525561388253192) (lf 16577716439) (lf 16577716439)) (node (lf 16712130775) (lf 855758700689211400) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107379) (lf 117656200593472) (lf 12685107379) (lf 12685107379)) (node (lf 105785658228184424395685918) (lf 1130525562327777302) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 7231952416195958210572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 828744799506333718) (lf 10000343173)) (node (lf 55528894341157) (lf 8633977045384704884788) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1035940072937799756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161895) (lf 1103486374658949176) (lf 7584161895) (lf 7584161895))) (node (node (lf 139277) (lf 954848891969896476) (lf 747687702794911780) (lf 139277)) (node (lf 12684992653) (lf 7896125297933001785398) (lf 12684992653) (lf 12684992653)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (node (lf 7584211049) (lf 675614715594063880) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905047) (lf 8633886960198017777692) (lf 999900278654812216) (lf 14429905047)) (node (lf 34638441930775) (lf 981886981804605498) (lf 34638441930775) (lf 34638441930775)) (node (lf 1843413) (lf 1130494775330652172) (lf 1843413) (lf 1843413)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413))) (node (node (lf 121506572181645) (lf 1053928083168247836) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244535) (lf 1117018059967332416) (lf 35738356244535) (lf 35738356244535)) (node (lf 794657) (lf 1130525562596212762) (lf 794657) (lf 794657)) (node (lf 3490077) (lf 6125012668180596998164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3318163) (lf 6789122479731647971354) (lf 1368199)) (node (lf 3691372583) (lf 981883683269722164) (lf 3691372583) (lf 3691372583)) (node (lf 15638012041) (lf 9150621005030519259220) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404873) (lf 1103509465208782916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 1053944574500093963) (lf 999889283538534436) (lf 1812111379)) (node (lf 62126769446959) (lf 8486484158687564480566) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 1117019159881777254) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7231844327605877866504) (lf 2023669) (lf 2023669))) (node (node (lf 12416360585) (lf 837755301054070812) (lf 1071964470836248644) (lf 12416360585)) (node (lf 105015642742935) (lf 1008916274136809536) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 1103472078591655956) (lf 121510733439179) (lf 121510733439179)) (node (lf 991297) (lf 8781325796003048243212) (lf 991297) (lf 991297))) (node (node (lf 6375596055) (lf 900814488306450476) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 9150503904843137646664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 1130514567882424352) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 7010501419716539875348) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 8781532965983954173972) (lf 548875)) (node (lf 10625756967207516209168) (lf 9150620983040286703660) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681079912863791333380) (lf 1035937873914544200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867796758692) (lf 1103509463061299236) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112711552868493) (lf 3285391) (lf 6789140497428692369440) (lf 112711552868493)) (node (lf 7046832165) (lf 7379535399074901999670) (lf 7046832165) (lf 7046832165)) (node (lf 1053962173398221003) (lf 9150621006130030886998) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772442827) (lf 6124949611188743929864) (lf 15772442827) (lf 15772442827))) (node (node (lf 10182981059645083369476) (lf 1008923973335646294) (lf 999890383050162214) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 900822184887844922) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1130500272620437512) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7231916385199915925512) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 9150503880653881835548) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 1035944469373550656) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 1103473178237517846) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 7231862344203410636812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3260747) (lf 6789149499130388987926) (lf 1089541)) (node (lf 12013838499) (lf 918833285130879028) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 8634058123372137234508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 1103509463195516966) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 855771894828744736) (lf 81605370723245044590002182)) (node (lf 128655344107682) (lf 981884780365217846) (lf 128655344107682) (lf 128655344107682)) (node (lf 990904631520952460) (lf 9150639022727563657306) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110621361578709332567638062) (lf 7231790284410349322248) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136283269) (lf 1117024657037197323) (lf 7231979461982978293816) (lf 117110136283269)) (node (lf 99517816152213) (lf 8043699252721969889338) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255893) (lf 1130534357481406472) (lf 15101255893) (lf 15101255893)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 8634085118581622439964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 1080983764853276736) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162911) (lf 1103469879971020826) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 855760899712466956) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 7231979443291280621590) (lf 11074117765)) (node (lf 99517413499013) (lf 9150503893848021368884) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1080976069211586636) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 1103492971728814136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 1116978478555529244) (lf 792723699068698660) (lf 3288604689)) (node (lf 103915460010125) (lf 8633995060882726027318) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510207049) (lf 1117015861346893920) (lf 6510207049) (lf 6510207049)) (node (lf 132507192074417) (lf 6125012661583527231496) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659209) (lf 819740898383806492) (lf 8560289150480558047288) (lf 10134659209)) (node (lf 93696104703966975552176150) (lf 8855473085556978401338) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711950537) (lf 1103489670241091596) (lf 16711950537) (lf 16711950537)) (node (lf 1810621) (lf 7010429357724455305228) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615939724) (lf 810742495222071340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956087) (lf 1117019159478976576) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095008) (lf 1130493677161185312) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244321) (lf 693635711173345300) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9731907717) (lf 3391845) (lf 6789140494130157486106) (lf 9731907717)) (node (lf 100066766635142) (lf 8855446060660679245876) (lf 100066766635142) (lf 100066766635142)) (node (lf 58829040083011) (lf 1080980467258097748) (lf 58829040083011) (lf 58829040083011)) (node (lf 136904835899593) (lf 138003608223814) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570224147) (lf 123154362794048) (lf 6789194543922755797030) (lf 5570224147)) (node (lf 7583834161) (lf 8412724203990356328502) (lf 7583834161) (lf 7583834161)) (node (lf 14698586323) (lf 1117024657439916144) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 8781370829800298774536) (lf 2007219) (lf 2007219))) (node (node (lf 1319049) (lf 981870486714056732) (lf 1071978764487606342) (lf 1319049)) (node (lf 7010591510958326464662) (lf 1080973869248479296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7010456379322219577356) (lf 3162371) (lf 3162371))) (node (node (lf 12819112095) (lf 1026915279751872556) (lf 12819112095) (lf 12819112095)) (node (lf 4362543137) (lf 954873080621727816) (lf 4362543137) (lf 4362543137)) (node (lf 8634112179769926238370) (lf 1130531060557086752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326257) (lf 6789149498030877360148) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 5903651740395191353366) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1080958477025542188) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 9150666034429723279432) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1130500274633703462) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552966797) (lf 3359091) (lf 747685503771656224) (lf 112711552966797)) (node (lf 3825606665) (lf 8043618185729653817398) (lf 3825606665) (lf 3825606665)) (node (lf 5167996997) (lf 1080981566769725526) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574827) (lf 630578719320277000) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626131) (lf 1008926172358901850) (lf 7010591507102250238000) (lf 99516339626131)) (node (lf 12282388627) (lf 981886979388473402) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130507969201946632) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 7010591485112017682440) (lf 8121147447) (lf 8121147447))) (node (node (lf 837756402579759250) (lf 8855392004271011168284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136351858475188) (lf 116556688949312) (lf 136351858475188) (lf 136351858475188)) (node (lf 69825498701915) (lf 1130504671606538262) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 7010510422517748121612) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 6789194535126662774806) (lf 4630585349)) (node (lf 15235080355) (lf 1008905279020466228) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 8412724216084984234060) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108013067185963174) (lf 1130504673351368752) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1302663) (lf 9060220939) (lf 8560172043696106668064) (lf 1302663)) (node (lf 164929965760548) (lf 1053942375476887606) (lf 164929965760548) (lf 164929965760548)) (node (lf 647239) (lf 1117012562812010586) (lf 647239) (lf 647239)) (node (lf 132507192058063) (lf 8559955857719852957704) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256632915856606773254) (lf 136347898544139) (lf 8560145035292481929272) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 9150503897146556252218) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255881) (lf 1130485979237498892) (lf 15101255881) (lf 15101255881)) (node (lf 1693419988264484920) (lf 909801896486158344) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 103914654638235) (lf 8855464061865049227292) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107381) (lf 1035951066443415616) (lf 12685107381) (lf 12685107381)) (node (lf 8265145767599913156766) (lf 1130494776270176282) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326231) (lf 1044912086343794700) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 882787995034877974) (lf 13221798021)) (node (lf 810742502000967812) (lf 954862085505450036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047028805) (lf 9150566961834990714964) (lf 7047028805) (lf 7047028805)) (node (lf 7047258185) (lf 1103509464403476536) (lf 7047258185) (lf 7047258185))) (node (node (lf 10805715085) (lf 954862086109429812) (lf 828752496087728164) (lf 10805715085)) (node (lf 7449485359) (lf 8412670160794827784246) (lf 7449485359) (lf 7449485359)) (node (lf 7584096329) (lf 1053967665586847844) (lf 7584096329) (lf 7584096329)) (node (lf 16175136944) (lf 693629114103578632) (lf 16175136944) (lf 16175136944))) (node (node (lf 12416458903) (lf 8412535038512355262492) (lf 8560172060188781084734) (lf 12416458903)) (node (lf 105015777091735) (lf 9150639005135377612858) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867253227720) (lf 1103503963892465676) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523604031) (lf 8191020978444014092300) (lf 8523604031) (lf 8523604031))) (node (node (lf 2214846491) (lf 6863008545114027376684) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 128651317035072) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 1103483074513403936) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 6789122476433113088020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 221195) (lf 3539301) (lf 6789194537325686030362) (lf 221195)) (node (lf 3288653861) (lf 8855464075059188760628) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 8634058128869695373398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 1130525565817438282) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161191059) (lf 136347495432203) (lf 7010591501604692099110) (lf 14161191059)) (node (lf 16107577516) (lf 1008906380545622070) (lf 16107577516) (lf 16107577516)) (node (lf 14430134467) (lf 1130484879457419272) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 738665110377365512) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1053928081825726492) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 963882476215304256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1103489670777962516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 6051252709085342334988) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 94566456229932) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 981894678385999944) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 1130494776941264932) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 7010555462912068419604) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 6493974572352735019030) (lf 1597573)) (node (lf 1008894837821505680) (lf 8264961099116549947444) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377215173) (lf 9150539935839179931724) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 1103489671985922086) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828892453732493) (lf 3252619) (lf 7231916398394055458848) (lf 918828892453732493)) (node (lf 10920940896786848202788) (lf 8633913996089433210934) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1495237412451287052) (lf 9150593986731289870426) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 5534689829625983565832) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12147990677) (lf 1053965465221333003) (lf 8191183127821809025072) (lf 12147990677)) (node (lf 31339638464533) (lf 1053944574500143162) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 137997836664840) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798679) (lf 8191183105831576469512) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983952621714) (lf 8855401011470265925660) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 172627486793754) (lf 1035945568885194816) (lf 172627486793754) (lf 172627486793754)) (node (lf 69825364451415) (lf 137998776188950) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 7231916387398939181068) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 8560081966206000955414) (lf 2483200005)) (node (lf 6778298403) (lf 1080962874132135988) (lf 6778298403) (lf 6778298403)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1130514568956166192) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 9060728843) (lf 1071944679626948640) (lf 1187857)) (node (lf 12685025453) (lf 8265042165009354391606) (lf 12685025453) (lf 12685025453)) (node (lf 6375989323) (lf 1026943868799320160) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268750) (lf 6124994647185017716744) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 84023517546408279781031942) (lf 9150359765465805717532) (lf 8191237175415384080440) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 9150548933142830039098) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761481) (lf 1130491476795719692) (lf 1761481) (lf 1761481)) (node (lf 1121531563521933496) (lf 8560289124092278980616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230805) (lf 8855473069064303984668) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058205) (lf 123153758814272) (lf 12685058205) (lf 12685058205)) (node (lf 1004422578034032798) (lf 1130507970409906202) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277083) (lf 675621312663830548) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3162463) (lf 1044917583901933590) (lf 319495)) (node (lf 8412526040113556504708) (lf 963869284760207412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532526851584983048) (lf 1008922873220038740) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132506789404901) (lf 1130525565012131902) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 7231979450987862016036) (lf 11879587985)) (node (lf 1450033) (lf 8634040096878999814198) (lf 1450033) (lf 1450033)) (node (lf 12396716473472877395984) (lf 9150639029324633423974) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 811091) (lf 6125039683181291503624) (lf 811091) (lf 811091))) (node (node (lf 1515671) (lf 819740902544556060) (lf 8781650082664010203198) (lf 1515671)) (node (lf 135802102669463) (lf 1116994970625966138) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275482) (lf 1130485979774369812) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040481) (lf 7231799293808627335180) (lf 1040481) (lf 1040481))) (node (node (lf 2080595991) (lf 819749698637578284) (lf 2080595991) (lf 2080595991)) (node (lf 12819284126) (lf 7822338331533634011208) (lf 12819284126) (lf 12819284126)) (node (lf 15772459235) (lf 1130511269347491872) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 8560009907512451268628) (lf 3522857) (lf 3522857)))) (node (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 828746998529589274) (lf 80999653353768227677749252)) (node (lf 3825606695) (lf 9150620987438333214772) (lf 3825606695) (lf 3825606695)) (node (lf 129206509478091) (lf 8486511197877514797142) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 1130531064717836382) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 109960223506504) (lf 8191183122324250886182) (lf 12013756563)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 1130488177992351752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 6789149491433807593480) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 7822320292945868685340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825655861) (lf 1035940071326974016) (lf 3825655861) (lf 3825655861)) (node (lf 14832853205) (lf 1103509461987557396) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 7010483400919983849484) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 954857687458938924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 8486529204579442917448) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 1130507971080994852) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408183) (lf 8560081965106489327636) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 882786895523250196) (lf 548869)) (node (lf 10625756950164884652048) (lf 1008900882987483180) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 8634112164368642523208) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004484) (lf 1130514568150859812) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 112709673787525) (lf 3539307) (lf 8560172040397571784730) (lf 112709673787525)) (node (lf 7046750217) (lf 1080962875072053300) (lf 7046750217) (lf 7046750217)) (node (lf 129207314768067) (lf 8486529212276024311894) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 5682227753418909384712) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801187861) (lf 1053958870097805396) (lf 8560145025396877279270) (lf 46732801187861)) (node (lf 3691405347) (lf 9150666024534118629430) (lf 3691405347) (lf 3691405347)) (node (lf 1531270608053633044) (lf 1103473177297993736) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 7822338307344378200092) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524816023605) (lf 981901273039798336) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101304989) (lf 1130491477466808342) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 6125057699778824273932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3162443) (lf 8560009908611962896406) (lf 1597587)) (node (lf 6644097059) (lf 819754096684089396) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 9150548943038434689100) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 1130514568285077542) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385031) (lf 3506553) (lf 8191183119025716002848) (lf 385031)) (node (lf 12483657890) (lf 918834384642506806) (lf 12483657890) (lf 12483657890)) (node (lf 120960038027460) (lf 9150621008329054142554) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826438291503) (lf 6493920521460625080328) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 1117019160485757030) (lf 909823886718713904) (lf 99516339626117)) (node (lf 1387139475112755220) (lf 8855337977568157040698) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14967038103) (lf 1103509461182251016) (lf 14967038103) (lf 14967038103)) (node (lf 16712130743) (lf 8191210127429340741640) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 981870489130188828) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648923) (lf 1008926169741606976) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195735) (lf 1130531059885998102) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 828739301948194828) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 8191183113528157863958) (lf 11074084997)) (node (lf 99517413499043) (lf 9150485879449511854132) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 9150639015030982262860) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 1130507972423172152) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 8191102056431446442020) (lf 2214731785)) (node (lf 103915728511141) (lf 8043699250522946633782) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1053965466563592288) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 8559964864919107715080) (lf 7584210993) (lf 7584210993))) (node (node (lf 100615985488019) (lf 9150395794262824747036) (lf 1044936275599605816) (lf 100615985488019)) (node (lf 31339772698647) (lf 1008908579568877626) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711852233) (lf 1103483073171226636) (lf 16711852233) (lf 16711852233)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381))) (node (node (lf 6936696433977169445004) (lf 9150666010240467468316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244527) (lf 125352782102592) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321437) (lf 1130531060154433562) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 6789095454835348815892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3342687) (lf 7010483408616565243930) (lf 1122313)) (node (lf 6912663591) (lf 8412724202890844700724) (lf 6912663591) (lf 6912663591)) (node (lf 127556839309448) (lf 1035944470984310868) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835915977) (lf 1103512763743715396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422724115) (lf 109955995140107) (lf 1044925280483328036) (lf 3422724115)) (node (lf 4362477613) (lf 8634058111277509328950) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 720650711867850760) (lf 2056437) (lf 2056437))) (node (node (lf 1220745) (lf 900805692213428252) (lf 999910174259494982) (lf 1220745)) (node (lf 135802505322663) (lf 1026930672914726976) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 1130493676355878932) (lf 121510733373595) (lf 121510733373595)) (node (lf 925793) (lf 6051225687487578062860) (lf 925793) (lf 925793))) (node (node (lf 6375858207) (lf 954857684640202796) (lf 6375858207) (lf 6375858207)) (node (lf 4362592305) (lf 8265096218100487585864) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 1103503965234642976) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 738671707447132180) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 909808493555925012) (lf 286739)) (node (lf 10805829789) (lf 1035922480751755308) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342723) (lf 8855491107652069310536) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 1130531060825522212) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3309935) (lf 738678304516898848) (lf 95118293049477)) (node (lf 3825508361) (lf 7527109351664846848054) (lf 3825508361) (lf 3825508361)) (node (lf 1053962173263995074) (lf 1035945570495938646) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1126030764498763978) (lf 6493884492663606050824) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10537312403) (lf 1035945571099918422) (lf 1044926379994955814) (lf 10537312403)) (node (lf 12148170899) (lf 918836583665762362) (lf 12148170899) (lf 12148170899)) (node (lf 14832804037) (lf 1103483072902791176) (lf 14832804037) (lf 14832804037)) (node (lf 8523817079) (lf 792708305905909768) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073885339) (lf 918820094346887196) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 1053958868151468096) (lf 136901614297269) (lf 136901614297269)) (node (lf 8265136760400524181660) (lf 1130494776001740822) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195149) (lf 8560027917512914272268) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3342667) (lf 747680006213517334) (lf 872488965)) (node (lf 15235063971) (lf 954862082686713908) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 8855419052257054507084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365787996386) (lf 1130531060959739942) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1187975) (lf 3416479) (lf 8560145022098342395936) (lf 1187975)) (node (lf 15704998050) (lf 1008906378532094006) (lf 15704998050) (lf 15704998050)) (node (lf 120960037978252) (lf 1053962168028708954) (lf 120960037978252) (lf 120960037978252)) (node (lf 110621361578709332299202606) (lf 666607516339306504) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 131950456062064) (lf 855785088968278072) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 8486421110491804434490) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150857) (lf 1103463281961631756) (lf 14430150857) (lf 14430150857)) (node (lf 1117028512710705334) (lf 8191237149027105013768) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1279039888305586188) (lf 8855446047466539712540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325083) (lf 1117012562409111616) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099727) (lf 1130491477735243802) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 882782497476739084) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 855766397270605846) (lf 13221601413)) (node (lf 125906229502117) (lf 918833288486420532) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1117004866230616140) (lf 7047028807) (lf 7047028807)) (node (lf 7584161893) (lf 1130514569493037112) (lf 7584161893) (lf 7584161893))) (node (node (lf 270353) (lf 85770967695388) (lf 8560081973902582349860) (lf 270353)) (node (lf 846773498580074636) (lf 8855355989767643299894) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510190665) (lf 8855473108646722584676) (lf 6510190665) (lf 6510190665)) (node (lf 16175186152) (lf 6493947543058389352456) (lf 16175186152) (lf 16175186152))) (node (node (lf 12416376981) (lf 7527091322972686172188) (lf 8781650079365475319864) (lf 12416376981)) (node (lf 105015777091763) (lf 9150620990736868098106) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843401) (lf 134699570216972) (lf 1843401) (lf 1843401)) (node (lf 137455329837244) (lf 7231790286609372577804) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 8117414155484147122316) (lf 8264952087519248678956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34638576148527) (lf 126452293746752) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 1103473178908606496) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 8559982885914686996500) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13490069641) (lf 3424613) (lf 738675005982015514) (lf 13490069641)) (node (lf 126455045701766) (lf 9150593965840568942644) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 1117009264277127252) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803273) (lf 134705744511046) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 123151745286155) (lf 792724798580326438) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 8486511180285328752694) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916739) (lf 1103458883646619656) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 6125057697579801018376) (lf 2056439) (lf 2056439))) (node (node (lf 1515681) (lf 1008892084880932892) (lf 1515681) (lf 1515681)) (node (lf 9076653869361651925158) (lf 1117002666804314176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1130500273425743892) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 1035922479140831276) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 963880279876485192) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1103512761327796256) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7010510426915794632724) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 6789095455934860443670) (lf 1106053)) (node (lf 15100813469) (lf 1116987274044571692) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182403) (lf 1080973870188331080) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 1103483074916057126) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 774704907479523460) (lf 3391859) (lf 8560036935707285307424) (lf 774704907479523460)) (node (lf 7046897713) (lf 8264979114614571089974) (lf 7046897713) (lf 7046897713)) (node (lf 5167996941) (lf 1117010363788755030) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574823) (lf 7453115184498247565320) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670547) (lf 1026943869403299936) (lf 7231952435987167510576) (lf 117108525670547)) (node (lf 12550824099) (lf 1008908577555349562) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 1103489669972656136) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 7231952413996934955016) (lf 8523800679) (lf 8523800679))) (node (node (lf 981871590655615122) (lf 9150539909450900865052) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 981902372551442496) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1130507970141470742) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 7453232280287582666764) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 7010555464011580047382) (lf 1409392645)) (node (lf 1466531) (lf 1026919677798383668) (lf 1466531) (lf 1466531)) (node (lf 56630151028807) (lf 8486511192379956658252) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996326) (lf 1130507971886301232) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1695879) (lf 112159246352395) (lf 8781532972581023940640) (lf 1695879)) (node (lf 164929764360204) (lf 1080963973643763766) (lf 164929764360204) (lf 164929764360204)) (node (lf 778319) (lf 8486529217773582450784) (lf 778319) (lf 778319)) (node (lf 131407411994831) (lf 8781316786604770230280) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777031044682629126) (lf 6641602571436743295004) (lf 8781505964177399201848) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 918836587021303866) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 1103466580496564236) (lf 16711950551) (lf 16711950551)) (node (lf 16712130793) (lf 999873890375745544) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506840682651) (lf 9150611967044938924060) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685107373) (lf 1053965465221333056) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708973726) (lf 1130500273828397082) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162395) (lf 1071933684510670860) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3440987) (lf 7453367393773962166294) (lf 1105927)) (node (lf 1026919682631049378) (lf 8265105214304626065460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4899512329) (lf 981901275455766612) (lf 4899512329) (lf 4899512329)) (node (lf 8121098345) (lf 1130534360702631992) (lf 8121098345) (lf 8121098345))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 8191183121224739258404) (lf 11879456909)) (node (lf 4228243495) (lf 9150539923744552026166) (lf 4228243495) (lf 4228243495)) (node (lf 12396644405983100600336) (lf 9150666049822886068324) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 974947) (lf 7453178234893030866952) (lf 974947) (lf 974947))) (node (node (lf 1319063) (lf 8486322014807327686684) (lf 999903577189695550) (lf 1319063)) (node (lf 135802505339063) (lf 1053944575842664506) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1130525561656688652) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 8559955859918876213260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 819749694476828716) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192414) (lf 1117024657037197376) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913024035) (lf 1103486373048336416) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 7010483405318030360596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 614411) (lf 3359079) (lf 792718201510559770) (lf 614411)) (node (lf 3825524773) (lf 9150611980239078457396) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465800) (lf 1130531063375659082) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10403111059) (lf 9060728896) (lf 7231952430489609371686) (lf 10403111059)) (node (lf 131953275011216) (lf 8486529194683838267446) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 1103464381204840456) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 8191093033839028895752) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442067) (lf 1080949679992602652) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 981896874993221696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 134700107087892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 6125039685380314759180) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 9150485875051465343020) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8486511190180933402696) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 1103478676735262756) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506485) (lf 7231916391796985692180) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 6789122477532624715798) (lf 1204359)) (node (lf 1335331) (lf 8412535051706494795828) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 954875279644983372) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214755541699262988326) (lf 1130511269750145062) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828892453707908) (lf 3375481) (lf 792721500045443104) (lf 918828892453707908)) (node (lf 10920940896786848186376) (lf 8855274924974350483510) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 121509793849541) (lf 1008926171754922074) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833871) (lf 5682263782215928414216) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295474325) (lf 1080987064931844192) (lf 8560118009296671146032) (lf 14295474325)) (node (lf 1387139475112869924) (lf 1080966172667019322) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12618104422856248672278) (lf 1103492968507588616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798647) (lf 8560117987306438590472) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 172627285393434) (lf 1053959967663112256) (lf 172627285393434) (lf 172627285393434)) (node (lf 52232909938719) (lf 1103492969447112726) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260687) (lf 792710504929165324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 8781442895090918227990) (lf 4630683653)) (node (lf 3557138469) (lf 1116991671687970868) (lf 3557138469) (lf 3557138469)) (node (lf 98530627489893313900199942) (lf 1026932873683042380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1103503966308384816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 810733698323546123) (lf 8560199065293870940192) (lf 1140957193)) (node (lf 11879686285) (lf 8855337975369133785142) (lf 11879686285) (lf 11879686285)) (node (lf 7449731147) (lf 8855473106447699329120) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235982) (lf 6493929528659879837704) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10671546515) (lf 774704906270769180) (lf 8560172056890246201400) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 963872583295090746) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2040023) (lf 1103472078054785036) (lf 2040023) (lf 2040023)) (node (lf 2056427) (lf 5534689831825006821388) (lf 2056427) (lf 2056427))) (node (node (lf 103914386186381) (lf 9150620974244193681436) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 1035953265466703936) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 134700509741082) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 8559964871516177481748) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3211615) (lf 1071939182068809750) (lf 581639)) (node (lf 1026919682631049348) (lf 8412697181293080428596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638012101) (lf 8855464092651374805076) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 1130531062570352702) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 792721505079361672) (lf 1053941277911760948) (lf 882795691616272420) (lf 792721505079361672)) (node (lf 3288719405) (lf 9150548930943806783542) (lf 3288719405) (lf 3288719405)) (node (lf 12396716473472743178256) (lf 1053968765098475622) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 811059) (lf 6493974564656153624584) (lf 811059) (lf 811059))) (node (node (lf 10805747849) (lf 837755296893321244) (lf 909834881834991684) (lf 10805747849)) (node (lf 105015642841255) (lf 918844280247222336) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 1130488178797658132) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040449) (lf 675616914617319436) (lf 1040449) (lf 1040449))) (node (node (lf 4228112411) (lf 837764092986343468) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192414) (lf 8265060189303468556360) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789635) (lf 134700912394272) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 8781370836397368541204) (lf 3375405) (lf 3375405)))) (node (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 8191183115727181119514) (lf 81000833945388945089052676)) (node (lf 3288653833) (lf 1035926878798266420) (lf 3288653833) (lf 3288653833)) (node (lf 120410282221763) (lf 8634085150467459645526) (lf 120410282221763) (lf 120410282221763)) (node (lf 199018987479138) (lf 1130534363252768862) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 14161240211) (lf 1080976068271767563) (lf 8560118003799113007142) (lf 14161240211)) (node (lf 3691421747) (lf 9150620988537844842550) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1103469878763061256) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 8265042150715703230492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136309) (lf 1080976068271767616) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 1103512760522489876) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 7231844329804901122060) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 963864886713696300) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8634103157169387765832) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1103489671851704356) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 7231952420594004721684) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 7453367392674450538516) (lf 155659)) (node (lf 87046201075363972919820304) (lf 9150611975841031946284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 8855473093253559795784) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004452) (lf 1103503965503078436) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 95118293082253) (lf 3162479) (lf 1044919782925189146) (lf 95118293082253)) (node (lf 3825606693) (lf 1116991672091082804) (lf 3825606693) (lf 3825606693)) (node (lf 981897982156300482) (lf 9150611998930776129622) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040943843) (lf 5903588682303826657288) (lf 16040943843) (lf 16040943843))) (node (node (lf 10182836931262867980292) (lf 1053958868151468043) (lf 882796791127900198) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 1080963974583681078) (lf 12282405043) (lf 12282405043)) (node (lf 186922681532436) (lf 1130494775062216712) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007253) (lf 8560036922513145774088) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 8412634117704157593628) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 1008922871206674496) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 1103472078725873686) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 6789140486433576091660) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3195211) (lf 8781370837496880168982) (lf 1597603)) (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 963882478899740748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288167) (lf 1103503965637296166) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385055) (lf 3539321) (lf 8560118000500578123808) (lf 385055)) (node (lf 15704883362) (lf 954863182198341686) (lf 15704883362) (lf 15704883362)) (node (lf 112713499443340) (lf 1035947769519194202) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361578709332567834702) (lf 6789068426640514777096) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117108525670533) (lf 128651921178730) (lf 1044931877553094704) (lf 117108525670533)) (node (lf 101716973740197) (lf 9150485882748046737466) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1130531058946473992) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 8560145008904202862600) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635348) (lf 8412724189696705167388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107355) (lf 1026940568519524416) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195727) (lf 1103512760656707606) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 7453313345080875483148) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 8560117995003019984918) (lf 13221568645)) (node (lf 125905692565667) (lf 900818889976905780) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1053954471447314508) (lf 4899528773) (lf 4899528773)) (node (lf 7047274569) (lf 1103489673193881656) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288473609) (lf 1035913685262712860) (lf 8560036937906308562980) (lf 3288473609)) (node (lf 97318390243469) (lf 8265060179407863906358) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9150666047623862812768) (lf 16040714443) (lf 16040714443)) (node (lf 7584161841) (lf 5903651732698609958920) (lf 7584161841) (lf 7584161841))) (node (node (lf 7896026205551422750854) (lf 810733703289798684) (lf 1071957873766481976) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1026922978078392378) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745097) (lf 1103486371706159116) (lf 1745097) (lf 1745097)) (node (lf 2007261) (lf 6493920523659648335884) (lf 2007261) (lf 2007261))) (node (node (lf 8117288054694580748428) (lf 1080949680932519964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823350956091) (lf 1053968763756265536) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 1130534358689366042) (lf 15101321377) (lf 15101321377)) (node (lf 3178785) (lf 7010456383720266088468) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 7231844337501482516506) (lf 4899086345)) (node (lf 88859811120685952352403462) (lf 8486511179185817124916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1130534361507938372) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570207763) (lf 116557292929088) (lf 1071946878650204196) (lf 5570207763)) (node (lf 7583703085) (lf 9150566945342316298294) (lf 7583703085) (lf 7583703085)) (node (lf 5839151123) (lf 1080992561886003306) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 8191075019440519381000) (lf 2007267) (lf 2007267))) (node (node (lf 1515669) (lf 918820090991345692) (lf 1044946171204288582) (lf 1515669)) (node (lf 135802505322647) (lf 1035937872303685696) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 1103473178103300116) (lf 122610245066955) (lf 122610245066955)) (node (lf 925761) (lf 6125012663782550487052) (lf 925761) (lf 925761))) (node (node (lf 10805829787) (lf 981879282807078956) (lf 10805829787) (lf 10805829787)) (node (lf 4362592289) (lf 8855392028460266979400) (lf 4362592289) (lf 4362592289)) (node (lf 15772442819) (lf 1130525562998865952) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 8191093040436098662420) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 1044916484390305812) (lf 548883)) (node (lf 123705863954589) (lf 9150638997438796218412) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 9150639012831959007304) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1130534359360454692) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 3342703) (lf 8560027928508030550048) (lf 112710479093893)) (node (lf 7046897701) (lf 7822257256844736544822) (lf 7046897701) (lf 7046897701)) (node (lf 1053962173398212802) (lf 9150639020528540401750) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 1117010364392734806) (lf 1071947978161831974) (lf 12147925139)) (node (lf 12550856883) (lf 954865381221597242) (lf 12550856883) (lf 12550856883)) (node (lf 14295802005) (lf 1130504670667014152) (lf 14295802005) (lf 14295802005)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 7896161312436369653788) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 1080980466318344256) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130500273559961622) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8781388846397831544844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 8191102048734865047574) (lf 1409359877)) (node (lf 1368227) (lf 963869282075672628) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 1130534359494672422) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 3383707) (lf 882793492593016864) (lf 1302673)) (node (lf 1417261) (lf 1026920777310011446) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 7453151213295266594824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 131949851967499) (lf 7453340390867895566392) (lf 1237015)) (node (lf 103916265447573) (lf 8633995063081749282874) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 1130484879725854732) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 8560172030501967134728) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 9150593952646429409308) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550824091) (lf 119855223881792) (lf 12550824091) (lf 12550824091)) (node (lf 122610245099679) (lf 1103472078994309146) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277079) (lf 8560172032700990390284) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 8191210135125922136086) (lf 11074183301)) (node (lf 125905692565637) (lf 8265096207105371308084) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528713) (lf 9150548947436481200212) (lf 4899528713) (lf 4899528713)) (node (lf 66527500738633) (lf 1103503966845255736) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 401425) (lf 837768490630152203) (lf 7010591500505180471332) (lf 401425)) (node (lf 3288719399) (lf 9150503894947532996662) (lf 3288719399) (lf 3288719399)) (node (lf 7583932489) (lf 9150621013826612281444) (lf 7583932489) (lf 7583932489)) (node (lf 132507124957360) (lf 6789095448238279049224) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1237141) (lf 7896026204447548293148) (lf 8781695115361749106744) (lf 1237141)) (node (lf 101717107957927) (lf 1035930177333149754) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 137998105100300) (lf 2040033) (lf 2040033)) (node (lf 8523735135) (lf 666609715362562060) (lf 8523735135) (lf 8523735135))) (node (node (lf 8117414157133615890572) (lf 9150395803058917769260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216705591) (lf 1080992560946430016) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 1130494776672829472) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 6051252713483388846100) (lf 3326241) (lf 3326241)))) (node (node (node (lf 900799099506311300) (lf 3457381) (lf 6789149501329412243482) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 1008905281033994292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 8265123247394833252438) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 134706147213382) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403094675) (lf 131948912050187) (lf 7453277330577507614758) (lf 10403094675)) (node (lf 132503030833297) (lf 8855446061760190873654) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1130480481410842632) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 1515657) (lf 1026906483658850332) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651925142) (lf 109959619084352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1103483073708097556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 693631313126834188) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1080958476085624876) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8634058121173113978952) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264581) (lf 1130534359092019232) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391797) (lf 747678906701889556) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 7010456384819777716246) (lf 1204357)) (node (lf 123705863938193) (lf 819754092523339828) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 1117002667207360584) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 1130504672680280102) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918820095555379332) (lf 3424627) (lf 6789194540624220913696) (lf 918820095555379332)) (node (lf 7046832137) (lf 8412553067204515938358) (lf 7046832137) (lf 7046832137)) (node (lf 42336231399437) (lf 8486511200076538052698) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 8190984947447971807240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 1026943867054456843) (lf 828759093157494832) (lf 117110136283283)) (node (lf 12550824083) (lf 1026922976333267002) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1130511267736879112) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 828737102924939272) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952629915) (lf 954848891365916700) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 172627486793778) (lf 1008923970718318656) (lf 172627486793778) (lf 172627486793778)) (node (lf 53332690001951) (lf 1103489670912180246) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 8560036924712169029644) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 7231916392896497319958) (lf 2483134469)) (node (lf 1859747) (lf 1035926877187342388) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 1008918475173527628) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 134701986136112) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 117656804573195) (lf 999887084515278880) (lf 1695903)) (node (lf 1351106279510409228) (lf 1116992771199598646) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 909391) (lf 8634103170363527299168) (lf 909391) (lf 909391)) (node (lf 131957436268774) (lf 5903633718300100444168) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10256777044238822162438) (lf 774704902110019612) (lf 882806686732550200) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 9150539925943575281722) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843415) (lf 1130488178260787212) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 1044909887320539144) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 1026906485403975708) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1080987063388209216) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 1103483074110750746) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 6493929535256949604372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3473755) (lf 8560172038198548529174) (lf 73735)) (node (lf 1026915284114751620) (lf 8634040095779488186420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 8855446078252865290324) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 138001460543550) (lf 7584161865) (lf 7584161865))) (node (node (lf 10805715081) (lf 1026919680147488820) (lf 8560118002699601379364) (lf 10805715081)) (node (lf 7449468967) (lf 954863185017077814) (lf 7449468967) (lf 7449468967)) (node (lf 12396716463577138528272) (lf 1080989263351119972) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 974931) (lf 8559982879317617229832) (lf 974931) (lf 974931))) (node (node (lf 12416376969) (lf 8855256896282189807644) (lf 1044939574134489150) (lf 12416376969)) (node (lf 101717107859607) (lf 9150666026733141884986) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1103509461450686476) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040505) (lf 8781316788803793485836) (lf 1040505) (lf 1040505))) (node (node (lf 4228128799) (lf 8264961094718503436332) (lf 4228128799) (lf 4228128799)) (node (lf 12819316918) (lf 131949851967552) (lf 12819316918) (lf 12819316918)) (node (lf 7181459491) (lf 1130507970812559392) (lf 7181459491) (lf 7181459491)) (node (lf 3375401) (lf 7231844334202947633172) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1155085) (lf 3408231) (lf 7010591495007622332442) (lf 1155085)) (node (lf 2617548809) (lf 1026919679543509044) (lf 2617548809) (lf 2617548809)) (node (lf 113813212455107) (lf 981902374967394390) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621449416) (lf 1130534361910591562) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013723795) (lf 8456241163) (lf 828753595599355942) (lf 12013723795)) (node (lf 131953275011216) (lf 1026920779055136822) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569923) (lf 1130485978969063432) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 1116978477548437532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 1008918473160097856) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1103492969312894996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 6493974566855176880140) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 900814491930394668) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 9150593976835685220424) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 1130500274499485732) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522869) (lf 792714902975676436) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 7010483406417541988374) (lf 1335431)) (node (lf 2617548835) (lf 8486322028001467220020) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8043744298613848326220) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777123) (lf 134701315047462) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 3408249) (lf 7010591498306157215776) (lf 253969)) (node (lf 12550774947) (lf 9150422830154240180278) (lf 12550774947) (lf 12550774947)) (node (lf 112713566560397) (lf 1026940570264436826) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833839) (lf 5903624711100845686792) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147925125) (lf 1117015861950873696) (lf 7231979457584931782704) (lf 12147925125)) (node (lf 1387139475112869908) (lf 1116994970222854202) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967038163) (lf 1130514566271811592) (lf 14967038163) (lf 14967038163)) (node (lf 7986667575) (lf 8781478916191355863048) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 963856090620674076) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341499) (lf 1080981565829988416) (lf 12819341499) (lf 12819341499)) (node (lf 105784551419033653416149022) (lf 1130514567211335702) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 8560081960708442816524) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 7010591492808599076886) (lf 4630814725)) (node (lf 6778363941) (lf 98964502741044) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 8855473095452583051340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130525564072607792) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 819740903148535836) (lf 6494001601647080685604) (lf 2214731789)) (node (lf 12684992677) (lf 9150485880549023481910) (lf 12684992677) (lf 12684992677)) (node (lf 6375989319) (lf 1035951068054077536) (lf 6375989319) (lf 6375989319)) (node (lf 131407344877774) (lf 6789077433839769534472) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 810733699129049116) (lf 8781532985775163473976) (lf 12282159251)) (node (lf 1499191) (lf 8265123232001670463546) (lf 1499191) (lf 1499191)) (node (lf 15101239497) (lf 1130493675819008012) (lf 15101239497) (lf 15101239497)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411))) (node (node (lf 103914654638221) (lf 1035913684658733084) (lf 103914654638221) (lf 103914654638221)) (node (lf 851282596235411612) (lf 1053967664244621376) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 794719) (lf 137999044624410) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 8781325800401094754324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3244383) (lf 6051252716781923729434) (lf 1122439)) (node (lf 1368103) (lf 8634058110177997701172) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 9150611997831264501844) (lf 13490495625) (lf 13490495625)) (node (lf 128108608659657) (lf 1130534361105285182) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 1053941275965161483) (lf 8191237164420267802660) (lf 1204243)) (node (lf 4362477615) (lf 963870384271835190) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 6789122469836043321352) (lf 679987) (lf 679987))) (node (node (lf 12416458901) (lf 8633913981795782049820) (lf 999906875724578884) (lf 12416458901)) (node (lf 105015642841239) (lf 954873077803057216) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 1103469879568367636) (lf 122610379350219) (lf 122610379350219)) (node (lf 991345) (lf 7453160222693544607756) (lf 991345) (lf 991345))) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228129) (lf 8633995070778330677320) (lf 35738356228129) (lf 35738356228129)) (node (lf 15369789603) (lf 137999447277600) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 6125057704176870785044) (lf 3440941) (lf 3440941)))) (node (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 8191210137324945391642) (lf 81000834017446539126980612)) (node (lf 7046832167) (lf 9150639001836842729524) (lf 7046832167) (lf 7046832167)) (node (lf 129206375243971) (lf 8855446079352376918102) (lf 129206375243971) (lf 129206375243971)) (node (lf 199018987479114) (lf 1103512766159634536) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 7748434236364146507923) (lf 963886877550231636) (lf 8781478932684030279718) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1035927978309894198) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 1130491476527284232) (lf 186922681647172) (lf 186922681647172)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 8486403079600620503068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543159) (lf 1117004865827602496) (lf 4362543159) (lf 4362543159)) (node (lf 14832853149) (lf 1130534358286712852) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 720652910891106316) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 9150566939844758159404) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 8855464086054305038408) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 134701180829732) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 828743699994705940) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p39930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0457283d7147239146fd839304822efc30386670eb22f3a572c73d07020dec53f854f0eb629a2429c8ad10a52b6e3fe873d17a51ff637286f50e7a1d041eb8adb1c8a2b9418183990ffa22bc3f6876325b20e443ae8a81063a08e41208cd30c0e199c67352d98e7a4b5e3ae8ce8a5a31da46624ae58e7a4b4256dc74107ae1cfc39e838906fe2c045818ae50a7a153c56d85b10b36396a3cfc79f015520fe456883ea5a70bfc18f52cf8e7a1d0496992cf232d4b5639e874116364b4e39e92d307860f3c5e952d38e7a2c0c1e38ab2a5a31d745814ce78ece339a967c3cb15354b3617f831ca597396425e8e5ea59307c41ee52c783ce39f2962c75717a14b0e5e992c18ec633a212ec1ef04b94afe39f874101de06dc0cc52bd86060f3c1cc47a58f4a22ac3c152bb9b6609ec6dc45b58b6a33ea728ce5104f638a295cc4c90b6d4ade25f8e20a56b0a246f9527b81a249ea959c0ef244d4ac60b381c8a55f02bc9084d619ac24abc697819f1a6d4abe0d281a11ab935866b08dad034634ea956c741071e0f5a955c2ff252d4a369468d8103a63612954c13301d203846ae46a380b61e743e980ab0d46099a900d20114294a9e44d87d0a54b031c0608ceea54709cc13e8d02a5431f2c3c2c89b0f094a7e0ce8202a53b0164055925502754a6e0b48d06a533033c0555297863a477c1cc5295915e1ff2949c0b707b94a4606580c719fd4a3e5e8875717a54a360ea81db1b594a2e71286171cd14a26455878ca43f1b8490f8868a50f1a543488caca50b012c04a52838d26329a940c1d3034249fe055807d24fb1e5c454878aa4f7010404a4b498e821cf45a78693169149e625e84c11cd149de410877b81561dec3d052758f3602aa939c89b103549c602d805d1c4149be26285baa4db0fcc28b8442a4d7008c1565269843a0ab2933c741248149962608e38a47b48f490e526380b21dda930c5171b7d494606784b724a1493e92780aaa4a712dc929525f81d21dda3bac7750f5a04ca92ec0590265496e92a80aa8eef1ddc055525991361eb292bc73d17ae2f3c34d8bc8a4ab1eb444d879a8eef1ddc3ce525385a6033c928c0ab0d8a493e3cf87e985da1de63bc87e8a49b22a43d4524b819a37423b8c0590ee14926031835104d51eee44587baa48f1d0439e9242a48b1d0439e876d248708bc1564e8183e20f623b6d2431c1e1db491d8e2f04ee09e46958e8100be0104231806e8eef1ddc3d78132a4871db4160921ca4830cfc1eb521783b604ca73ec1b124611ede45587b68edb356490e923d245637bc05f921700e20abc3a0873f0e7a0ae41568e0f0046009c01b92271b8e068403d878b0eda1ed41ec80b703f207d42478e7d1b5239dc91fc0e90aae05f291ec745246f1d0439e9236a4771d049025237859a464611482ac9ccf124439f849f1ce2399c02e84b307de111c91b8e7d098a16dc2dd85bd0a26464291cc8a9102d48de259805d03be02ac3cb879b0eda1dd4418881b09aa164421e482b8f76222c41552358f8e0812919c2030156484e90987c6a4631d0439f8196a45f0f64916c0af05e148ae3a0922983d60f623b8c0e901561e5c3cc879b0eda1dc43ba87c70f6e1eb4102817d0b2204d2913c1f123f548963d7888b0fa547e61c591f8a4471f24910c8ab0f49487e4578892a43b1d0439e82a88fab1de43ea487d915a21f212ec7410e7e485212ac2550032097290dc74106a60f5a90cc74107b1485e0e887410e7e074c0ea8dc71b52485607a819aa42722a43cb521180920252907c4bf1ce1483605783dca417018c113826aa413018c113826ca40f163c2e55205815e0f62901c75724031d8c4f951ff803647f60138252a3f71d0439f819aa3f31d041eb51f78e821cf435f91f5816e0f628efd1df0ff947ce11882330e011df63be88a4a3e3050c1b851ef913e1fbe45687eea3d31c248f451ed8e3647ae21b851aa3d30c1c19b51e783f20f628f2c22d0051478e1db811b23c51fe645787f8a3c71c0c1848391066d478633686cca3bf22bc3f651dd8e0e0c240918336a3b7138c28048978afa1d32428c8970dc11f063e08841914221023bfc77f10a215628ecc85910ce20128ebc83d23ab22bc42851d381b60bc28e8c55b239f1b8442a88a1112d473628d91cb907a21264578848a3931d041d88315054d1fc645087f0a38f162c04482170395471611b82a6a38715f424084a4a3831c641e58348a37f138427f51bd802e009421451bb84520a9a8dcc229057e0a92404c8a9101146de40e91b591161eba8d9c3b306120cd28d8c0b5005108b6115822d0e0146be39e8d23235b131424751ab8d9a46a626480b8a34f03cc27d51a58b0612a28d1c1ed0b65468625884d8a33f00941fb83f9025a0cac380485b9152216a8cec5830959466e05680b3043546664f983b51641465e39e874116a9465602f80d900dd118602f846100dd464e06d82f8a32310f48c7c4d5231b205c8c5c8a9106146260878245005116d668f85571a4516c62da80b70b61461e12882490051461637b86e92307162c8c0c3bd0e9945fe2c5874ca2fb08bc152517b913e21ae456886aa2f31bdc37491778b061d328bac46d0ab913be07e819489db13b42778028a2e70c0c1e18396a2b7456c8aa8617220509c61178270a2e316448b7c4e50ab145b6132837f0535) (ReplayFast.packedGroup 6 0x1f4c235d2c7005a00c46a48dfb14be11aa963c25f1b7603a403980c5016e015c39f873d00d21e04454876b00260fb42478e5907e6395a958c44f1cad46463a2874303fa097c0e58741067e0f5c097827d25f246423d7c5130b7a16c2351c741078a0cfc1eb81fd04be1d143a18e1906860f0c1e58e172562097c6d9874112c6067c0b38d68878b031412f81d1015e015c1e2869d1b6601cc97187a90f5e22a4445878b0f3a4b1c05592ed1be600c41448e1305e24be415786a31a854bb612f8db300e6031405782df1c26297c1788d43055e4b3e01686a2a58f02dc37a86ed0e7a12dc95b8e2f1c521afc0fc8e1907c6384c97b86328d3b097c13e869d257f36d470ec2771c1b4ba46d8469d84fa483c02b81d125c61ebc445869c9bef183435f469d818a02bc02b8277050a0be43e9869d05ae0f2436592e91c191f4e39e874124d11a8e0d0807a8d3b1e7403981d101561f4c05b873f0e7a1d04133860d0d7e0f2434e86a3195a2d540bb89c287934ba470743c5878a1d143a181fd04be072c13b827d25f237da1e2c7450e8607f412f81cb033a031409781d1016e015c39f873d1b6601cc07492e30f521ebc3d688a91116226c3c0879d0f7205ec0be83c51c4a122c24f8e211c3a113c0198068878b01cc0e886f90dda155c71481f906ea386496783c508de02aa12fc1d1016e1cfc37c86ed0e7a1d0412e81f103e6079c12f930d0792491c1ba92c71c3238a46e7930f243a0ab41578023004e0664247819d1c4a01d495f83e3260a384c98192f91116350c3c8807aa57f4c3c9638203250a1f34976888b1ad21e4495f807b1a850f2612f81f30792491c71443c984be079c0f881d1016e015c39f873d0e82491c9638e191b9e4adc987921d055a0abc0118027045206642478df3033a389403a83c911561e3403d8d4325f20a2470943c98f321f2405583c904054c3e016802f1a864afc6b4530d84be09749238d8ca617170426d53098d820be2983d2e91b11097e12f930184fa483e13b8df695b7130c90742618d9618ca12fc1f104ee2b6c05782f903ce09dc142826104ba07c437c86ed04be0dd40f993009bd737ac3658deea60b1cfc3a08ae9078e2a4a981c7cd0f5e074402b873f0e8204cc09c80df0b2206640ce8204a603484c97487431c1238343658e0f0b961d542e08af2a4274ba46e5426183e209841a3827d04ee356e71a8adba5d237ea372c0ab24260822130c1f104ba0984235c27d2321098612e8adb1a6600b40f98da3260207c46ca82d503ce361406281d100ae4c0c055879911561dbc3cb88a90f1605cc37280af0e7e1d04130846b0332067403d82af05e111ae12e81e71b0a02dc39f873d004a037c077848f0026356c6cf846b034a01f256dc25d257e09dc6c48adb14bd4c0e03892f91a654c0625f8d9aa5ff12d405551919c6a0d1c6c74adb84ba2b6c6c44df78e7a1d048c88df6a5d308a497448139136204a97ec80b10414bee36582f8a5f31cf43a082bd05514bde39e84af096e38bc97ac6cb0d7549f693e80aaa5e7012c16092f18452094a977c7990155462e05584db23161e5a3d2c02f00ae03140cf80690f4a041a963c0c5017a373c9638d42a5db038c0708db304ba3632954c73f0e824aa409980df03314bae06a82f0a5d31cf43a082b9055549261139248a5cf089c1294d6d80ae02f49734d65805a00bc6b28d2f14be35b2973c07b00d24b963c2878ea5c703a409952e18e823a0296fd1fb01de073a961c6b30d994aae157921c8dcb1b9495592df25854aae3ab86e525564b7e0f391fb25bb008c96dc73d0e820ab296cca810eba28e2955d2c30ffa1b9403292ab071e1cf43ae8bd0a5871ff4372806525560e3c39e92c2a557097437c86ed02e24acc1b747ff915a1ffa942c057018a075410181331abb49643e546e58dca3574942816519f54a163728d5d250a36d414981671b714a163728d5d02ca33ec94292aaa5ab20ec962c80b0f294a1696280570ffa0cfc3a0922b1b5a0f6494280c503a207d40fc8d811b8601a43c088a90f52498409c52c5889e36fa955c6e51aba1ff437c86ed02ce053c1b75285805a00c469b8db11287035416382f08dcb1b940b689431b6a1d143a1810103921b943fe838f250a358406a82bd05e14a1639e895f92e61d8c4e049438e8a1d0c08081c91b5a1ff4372838b06ee1cf43a09285128625cc4af83e3255636ec13983511b654a160808d611b5a032c3fe86e507160cfc39e815b02de36049468cfb00b24aa4144827d0f5236c46d988a900960d4411387e51b76094c16883e3055e0bb452bc75917a51b9608087fd0e8a1d0c39e8db90dca0e0c1c38a5703922f444b98549020a2e3252fc0d5058e4a1252bc6f90dda0554915836e8dcb040437c87450dca0cdc39e8a5714fe1d5c5404a578e7e1cf452f8a810a7a153c52b85b10b36370a3bdc77b10754a5e1e392aaa32f005c02081cf03311ff63fe92cf25a91df63be884495cb09cc6fd4adb8e8a1d0c05781e725ba0bc23fec73d0e821ff48cb875d16351ff639e87fd15661ff439e874106062b6c96c823907ae2b941bb92c5252e28e2962cae50e7a0e449624ae59b761d14372873f0df21d047228ae525b60cda96ec2c7039d4b663a286e50df24b6419d873f0e820f5c6dd92db821e046c0cc52d995b61ff437286f50e7a)) (q (ReplayFast.packedGroup 6 0x1cc2348e130e7a1d041568229256911a602b80ab0f36226c40d931882eb01cc02b80ab0e7a1d0497492f905520ab4157821d02ea39a43cc88ab0ede1e5c454878b00e6015c7008d4f006211a20bac07300ae02ac3cc88ab0ede1e5c454878b1a7e00c413b8e251a860fcc0ba4d3f8f3222ac3b7879711521e2c03980571c0a34fc1f9802d02eb05d403d53198c2e4c3a97bc9b925ee491c7179319263f491c717827707914bde92392f6a62f20c426d52f7a48a4c4c97b9315896612c4734531385a20b5470952f7a48a0774039805701561e6c44d881b25ee4c1e710827d1c714bde39f825f099216ec28980570e7a4bb41f98df70885491626482609ccf03a41a3929c96a31cf43a086c50da22d6434d8b50937326e44564469a63601ec234817582ea004a5aac0b105f12b6e983848e9373491c97b8e671cbe4c4c12f8741019226e41ec8d8e93731cfc39e8741055a009c246849104520aa415786ed0dea18dc56d81df00e6015c055879711521e2c418931b262a127c97c809316aa164c26c873d0d261a545a481771371397e9228e5e96ab1d0c39e8741095a1b44049931702ee2d545a7869116b14c5e39e9316a63b38bc98cc27d1c81399e064924725ee0f046c786ed0e7a1cfc98986f50c6e2b6c0ef807300ae1d04055879711521e2c733875505520ab4157802704521234248931902ee2d545a7869116b21b4497c9315263700b403f531989220abc02b80ab0f2e22a43c586ed0dea18dc39e8081262a4be404986d1262f271c4e18691137d4c566a182771a7d399e039825f0e7e1cf43a082a9055a0abc0138229091a383c2488e67006201fc6ac53138aae4bb2987c4b100ae0fcc987531180ae4c3e227843ea5ef4bdc456c73d0e82491c15688ad1c514c3641884d6a5ef155c97b92eca60f008405c530584be4862981c74107b23962980ce6925ef1d0439e82ad004e1cfc263848ea5eb034c05c52ed8e7a1d0492382ad1c4a08a4967c2771c094ade00280688f431e8405552b19b46155c6cf52af91361dca12fd24704bd49e602b8134a4cf02dc057873f0e7a122c04b8d510aae3552930c3c30405484e2e0918a9c5b498472d81eb1bcd37163c28834962749e473884b91ced11ae72d81f71b290f163cb80aa84bf097c0e880b700ae1cf43a08b13078a07d40f4846b0d761b049098dc51b66373c70c8e29256e01cc0628e2d1c260f8c550caa1249d38b61e281e91b8a373c062825f1b6601cc90981d100ae2c4c71492b701561e5c4548831016e1cf423586bb0d821a7471685c108b2136a6e2cdc508d62c4c13e82851c7e1a7473d4deb897e36fa6e2c0b70e7a11ac35d868f078a07a413e82851bd6031425a825f08d6371403983c503d21a3c05b873d0d7637ac90981d100ae1dec9334dc59b6a1a746e24deb9bd63742933c0b70e7a11ac35d86c1258e38e42e0844f09b5484e23583c503ea484c16a82cf1c6a1a741428e5ca42711ac1e281f51c320b44709869d25d238b41488df288d70f140fa846b1b1f363c16b82d91c31363e71782d51cbd11ae39e874108d638bc156822904ee383a235cb1308d64abc71448ad845209dc704446b878a07a40fa873f115a363c95893011b9e38647128e130eaa0f8c2354d8f84be356e6d9827d1b6922b612f88ad1b66097c70e48ad878a07a44568dcf04ee484a456c4c30192074402b807301564ac43ce888b10c21e5c454878b078a07d439e87411ab61d54456855705524be415792cf1aa1356e039873d0e820aa497c82af259e3522456c1d10b8216821e2c3c511592c4e1e281f7115b363413e8277260e363a34ec0b70e7a4bd21e2c3c51626356c456812f0df21bb41e083750d392a8615782a88d3b097c13e82770d3a09dc13e9267068e07b49578aa10d462ae40bb85931296083c5564aa18e7e1d045508a92a58f02dc130c73d0d761afc37a86ed04c14afe97c8d48a4c307b40fc8dd69ab74984456cb13078a09f413b8d5b2456499a44ac8ad112a1b82958c0b70e7e4a1639e87412481498658983c5025e1be437683c106ea498494292af84fa09dc71f92e91c114a160f6827d04ee499e9098dd0a4c30d1c982812f0dda1d0437b858f24ce49841e3859b0a522a42930c25f24c2163c09786ed0dee14a456f5267878204bc12f858f03f64c1455083c702ee08344ad4aa18e822a842c9821115292c4e1e2812f04be02dc39f86f90dda1cf43a08db31b9e48ac0f683751c3238a45898b430aae3894920c48f2323009c1564b438e7e1d0498283c307962d0a589c3c51b9e07b4714812f2456386437c86ed06ea097c6d980b70e7e1cf43a082ad004e123c71285570d471cfc3a08aab175e0f3c589446b8aae2eba1e2c74108d649041e2846b0d4607e4714825f1b6603140e8805725c61ea445487c71c1b170410446a3a4ce097c13e9191257d1a767068db488d74874351846b04ee09f41e281fd04be1d143a191911b6a36c416381cb0d3946460749285033a1a72351c46b04be0f146d980e90d464a146a1819d033e35a48c892ae88d711ac9585191a5f20b048c852b18d46350c39e8741055a4be41149191a56a384a351c25f1b6601cc1e280c503a21cf43a081a104061f34445879105520abc016807a88d746441a387d3025e4ac423543c5825e1d041e2833f07ae1a8c1a391912562) (q (ReplayFast.packedGroup 6 0x36341a08d929b1305340668cfe9ab738941a08e4c9a7f491c70c477580ae1dd4055414da48e0532654c44f04bf1b1426b414d84be32a40a6477580ae1dd2651c3e3040530a696e819a8f5f12e43d7414d829a356a3bac26b0f360cfc3ba425f84be1cfc39e87411852328a654c7410e7a1cfc12f8c289947491c0a68db3029a3872650d2390f0130a6935819a968707840f28da304ba370a597d2e91c091ebe02b807524ee4c3a0a6c0c902991db63db88188d472d0c3514469a4ca39020a6c14d096e12cc25893011ce10536923814c887318640bac89510ed05360a69307029a05d439f86f50dda1cf423486d10872491c3b6863719462cbc70986172506328221cd247029a11a4368843902ea01cc02b86f50dda363c31b87af0156077472f8ca31c691ebe37686f50c6e1b4412f873f0f36226c40d87af0a2616ec6148d3f19471b145974c298dda1bd431b873f1c6a384c7208e3f115b1d5430b8ca688d310e4227814d02ea1cfc39e86bb0d7e1b4c331866117e61d5c5f84439a48e05340ba86f50dda10e4368863708d2077472f8b2f0d8a22b2597c73f0e7a32c4654869b194511a60a6843908d2363c597876c88d3053439e874108720ab4013807300ae02ac3cb88a9106222b461484691a7f09f47174c29889e1cfc39e848d0922135c362931c8873097c3a084c908720f6440b44398e82097c1ec8438915b483c7094439899222b4263814d0872386413e8e348873113c0a6807300ae1cf498980ab0f2e10e4454860d10621adc36085bf09b520866ae8208829b491c0a6481783ba077c72d44398f36226c40d8d3f2621053612f874107b230a421c8e19029a05d412f873f104216ec2db82610a2616f472f8e570e7e1bd4376873d089e1ebc30b8637102e329c65088a90d264c5a410c17500e613242628e571cbe396430b83f310424c3a6b4c819104f22ac4134439887230a625784b3096e09847384439829a10e41308d8f0e7e097c2dd851304c201cc0ee805701561e6c44d881b0f5e388473385251b351ebe02b844f185110e60ee814d00e6015c26484c51b1e02ac3cb879b1152226c418881b0872388471283f31ad21eba21cc4c9098a10e403981dd00ae02ac3cd889b10364c7c30b92e9261e4b3a6bfc73d0e820aa46a4c2ef017105360a68e21087309dc9748e00829b05d403980570e7e1bd4376873d0966113c0a682611b1e18dc21c8e5b1c32397c0ef86170156329c65087970f361a4c454889b1062206c26d8595185110e60a682611b1e113c259807304be015c39f873d03ba02ac3cd889b103630a46a480db15b61e6c44d881b0f3222ac41386ed0dea18dc259817500e610e4988931f2516185c2388d69892a359697c8d4288731cfc1f984391ce639dc3aa8ca69a9312cc22782610f36226c40d87991156209c3cb88a910621e040ba873f0e7a4c7c6a4848b091e12441f684d7250e4c426a4c44f096605d403992b726224a2c30b84751c52373c348930a985310f422083ed07e605e49458e76829b113c259817500e6015c39f86f50dda1cf40a68e5b1c32077c6148e5f1b1e18dc30b80ab194e32843cb879b0d2622a444d88311036136c2ca8440985312cc0ba80730e7a131c72c83f310424c3c30686130d6e1b2c72e4821903222ac4138471092a4afa0a6c44f09660b6c039805703ba20846c780ab0f2e1e6c454889b0f02206c61485131a9205340a48069000a00bc9888d7f0c2e35a20a6c0b502e6097c02b87450e861be437692dd028e0db40a68069039200c46b24d49915a4ba428b8d8904ee3632614c79b1136206c3cb88a90f02113c2598b4b80ae2d2a410c1dd096601cc02b8c291042352405582d51c52145c0aa8d8c9a93208461484c709661cf43cd889b103634fc988860d0d6e1b2c0aa8da49043131c0ee844f096601cc02b873d0e82352405582d525da0fcc97c82a9087a350c1578821092a4b1498d4d4980ae1e6c44d881b1a7e10f2614c4c703ba12cc0ba807300ae1d0c39f85cb1a9202ac16a92ed1c52373c97c85c10952350c24a8c289a93131c22784b304be015c39e879b1136206c69f843d2622144c30686b70d9635246d2cda50c2638a428b8d8c9b4b39ec28b8da49a9302d437c86ed25ba051c0ad836c9a7f0fcc9764175819205d25a8c0ab24aa04d25a5c069000a10f24dcc73d250905d639f89b904be05d42db8b498a6e16ea0bcc73f0e7a123a0bac1751a7e4c1472b4175a48e26e426481750da234fc72f84c5095e1bd4376863708d205e45a4861716a2384a5a4c74116922d2a234c469165f0b4c16b8e1282eb491c69f89b90992397c262825f0dea1bb431b932726062cb497c8d3f1a9205d491581d31a752cb63a18077092a12a439e8741165e2cd434d8b2ca64f26e4257807302f205dc994932725f205d669f89b90992397c26284af02ea350a994cd3f1372132472f84c5095e38940bac2d702e94c9e01683f3092a01f43c7878d113622ac40d88330f5d34fe0648d3ea64b018c05c4d59a5f23562991c45509a94c8636091a09ccf07740398e66a63302c417852b780ae4ada97bc5bd09b54a1635d86bf0c4a1b4a3d7c0570e7e113c21e87af09a934fe4dc92851a7d4ad61f18964a50b1cfc26292849a7f4bdc25b924725ee0b640ee8175260e0b640ee846988d2389413e8e3a88d3) (ReplayFast.packedGroup 6 0x55e06c82f882a703340618d3a82a305440a981571b6a053467d81692575055e0a98dc102a236ec9898db51b5a0f8c1f281571b8e205c6da41579b7636cc258807502ae032c0eb805b07c61cf43a08aa087cb05440a98dbb1b664c4c6da8dad0196370403a81d700b6370c6f580ab0f2e22a43e383e31b8636b40658e0c82a7054c0a88e351c321cf43a082ad04522b921f0c05f008a01ba0abc4c90e7a1b0435d415382ae054423486d10df21bb43e983e102a60db41f286c50e82206e58e8bd7079e2ad20a9c469029a4a6c03981dd02a2055c23486d10fa60f845498169029a1be437687410d8a054c1ba8cf7068e2a741e38b0687c31be43768e1310360db4719834107c222b21e4c3c9078e2b423e9ce411c5e1f4c13d8e54952705a40a6873d0e82341c02d9253055e0aac11492a2903705340b48d0a8fa705340b48d2a88d305440ab931303ba01cc2348e251c7639dc6f183e3103511a60a8815708d248f43e98dcf0e7a1d0415482c104e6372a456c75115711f4e98983e30fa638bc40bc6f50dda1b4431b88168fa70f8c0ee80730fa6206e02d873d0e820aa415792508fa71cf43a082a9058209cc7074469a6260774039814d1a16384c2348e41247a0104068805b029a342c02f8e390fa60fcc30b879b1136206c0378445087d205e362925684c31d6c4bc415782a21cf43a082ad0452055c40b8a9282af1d140a8873d0e820aa41568229059a055c069801f016e1afc35d826115362b2240bc74502a21cf43a082a9055a08a4166815701a6007c05c84c9115a2b140b488170aae3942562c7410e7a0ab41148ac882af1d0439e82ad045205440ab8a939c4a38ec1398e0482af054439e8741055a08a400f801902ae02bc05b86bf0d7609845498ac884c3007c00c814d1526342a0abc7450e7a1d0415482ad04520b3400f814d02ae132405c80d11592342a0abc7430e7e2b1456485cb02ae373c1308e2882af1be4376815706ea1a8c2ab8aca82af2b2c2ab8157102d2b2e1398e08959305349518d06958b1d0c39f87411ba238fc2ab85cb0b822e9459f83c719392a6e0208a938da62686331806e9313033c97f48ad829a342c4568e3e8f3b1e74055494d89624a62456c55702d2205e37c86ed06da1a8a3e9c4b10156033c925426187c6155c2e08ba482a3053439e874102a207441308dbb1b8233ec6d9807500b60b549638dc725d24be415484bd1b6234dc1578037092a380405f816b1b5911ae73a8279165d0f2639f873d0e822a6c549846d15190986039815103a202dc93882611626363c1e48e591c32397c72b87d307e6185c2358d9501d24afc9748dfb006e004c3b788ab0f322064055926d017e38b2235ce19016e098472f8e570c2e1bb437a86370e8a1d0c39f812f03d211ac6eb8557257e4be40d081cb13410f263768151016e098437a86370df21d041e48e251cee4a2c40b83751b3e0d1c54c8aff078e2ac240bc74303d207dc6f185cb1ce617043aa8cbe8793054405b82611b1e1bb437c881706ea22b40f692f90dda1bd431b8b1324e21d143a184a903960f244c48d431b9e125459681a1129a0f3c4c649898e8612a45718af9159122b637c86ed158a205e0a880b704c2363c589927100e61be437681e903ee22b4974815706da1a8c2ab8e091bce4be440b8d54879301cc6ac83c91bde205e24a80c3006e4a020a8c151102e371c6d98dc11b764be43a186f90dea1bb431b8dbf0c2e26241ba8d81068e12a456449898dda205c37a863702a2371c6d9814d19f637046dd92f90e861be40ab836d1b7212a41a08aca82a32cac95f92e91bf600dc70c805b102e4b2c72c80731b1e1d0439e82ad043a395c1f981511b2a03a40ed80130ede22ac3cc80c30155054670c88171cbe395c30b86ed0dea18dc0a68d13257e396497c87450e8612a40a58151092a07346b089889657077403988171b1e1be437a86ed0c6e307c1ba8b2b1c4a367c73b928b068e3692595c74325f212a4974873d0e820aa415782ad00e6077461886ed0dea18dc5899271043a2cac5658ae31b1a35946f98343092a030c01b8e17250205a46e74ae38e8612a41a38d331b3612545968617079e310a565d2f90e7a2b2457c8acb1ac92b2639f873d15922b8a57cc73d0c2e353c565c49515961a6c5684ac995f211b45644b2b80e636a46ac83c91ce203a45954c31962649c470e4c1f902e2c4c93887410e7a0aa415792f925d2056470e48ad8dda1bd431b814d0e7e341c6958d1b0b6a22b46914817a5f205343a186f90dda1bdc2548c310992205c6e18dbf1b76370467d8db31a6e056424a83751b0214a41a385171585205e61884c90e864be4254814d0e7e1bb437b88171a26396495f8e5b1cae056424a85571b2a14a428b8c1e98631d0439e82ad003e35fc35d481780e6205c39e874105520abc97c92e924e2491498a8e1d02b230c47128d9f1cd2354473982d5068e03a428b80c3253930c692286ed0df22b161ba927100e64be43a0873d055a087415482af25d22b140748c310aae1a8a618ce6b1c123554595c3f3006e1254061807f00264abc3c74ac58e8612a439f8741256234cc24a8b2b18620f3c5624e1d829a347c0a68d071a0633bc16a8037092a030c700d27d00fd205e40b8dbb248a2d0a40bd245102d25264a483cb12b936963a88afe9b47)))) (q (q (ReplayFast.packedGroup 6 0x2cfe42786e0965f03a40e9878f0f1649640a9925d02f60cfc1ca83d4965b0fe41fb87009657077c1e243738e7219d21b5c36b0de60dca3bac0630ee90ba606782e88ee3077c3b848af80e23802455c051233d22a60678ca89143047c8c4489b81924c8a44cc4b52615224e16a8e66912312ec93647a581c61e92447c0711ad904ce0ea8132911b075493c488b89664c42443c071263516d60a685b490db1cfc8d7406980ae01a20bdc07302f501fe038807e810701c4041417d80e605f20c0c073030110fe02e843e80f701c403d447380ea11ca21ec05d0879110e02e844288830174220417f80e605fa133c05b04cd04ee02c813a826b016409a413780b204da09cc059027111c603a847080fb01c403e408180e2020223ac07508e92146450885090cf228443640139136004a3d3c89b0f4d0f1645483c48ed722a43b548259152221a406c8a91049201e40688068fef20343fb47e3901a1f8a3edc80d0fb51f1640687c490b3219c42c484f90ce213a422c86710891f0e43387c2910322444404879912221e2417c891105d208e448882290df22444374773915e1dca43dc8af10f521d645788749017202c44748659016219241dc80b10752056405881490c7218c4464861911621823e6c88b0f991dbe455876e902322ac40846e191321b823b9c8930dc1004e3b980128edf1dbc009476b8ed6004a589c0e900b2485a3d6c1d30f592be61d991dc8c0f1c1430343398e120ce219dc709067509ae031826a84df018c137426d80c609b21d8c741076115c639f85708ae71cfc2b945758e7e15d22b7c73f0add051e03081468c0b1c14302460b8e0a182a304c7050c11144638385108d1b1cf4346406f80be01ba19bc709066d0cf6384833c866b1c2419a473b8e061cea2bbc73f0aed0546233815095cb07745a14ae38e1246ca565c045232909c60318270959305346954a9d829a347a54dc14d1a352a4e0a68d16934305346874989829a342a4b5c14d1a0d257e0a68d02929b053467b482d829a33ca3fec14d19dd1f860a68cfa8fa3053468947b5829a349a3d6c07301c6067c0bd47a98bce00a23cdc7f3038f22443f041c5838e1d2c0e247999aba080a3cbc1dd00b60d1c97142e9931212d42e0879711521f1c418820905d213623c6c5b70b7213c42ba415181564b84055874102a20f5a351c80b105905463a080ab0dda1be40a88371079307d41ec4151867e02ac91580750e8a1d0c39e874124360f6494681f902a21a8c97492f9243a072c15783c9255a058c6b0895e8d470544055874107b207e4915921b251a2a4c03a83c10e8a1d0c97492f9243a4b6c0e582af00320f243c68163255235843d487ad1152226c3c587b90d4636b491f8e2c8d470abc03a87991a6e1254351479980ea03a40be926708da1a8e05f80808793053467d8cff0b6a340c67780e9006e068405f807b02fa06be3c5815391521ed20a8c0ab24361d041ec81f91b024ac49158d850e8a1d0c39f92f9039634cc0d0896b0eba2692055d2470156054c0a88e3b1c9a09ec7124151a48e054470c80ab02a239140a9827b1c6905460a8825d015606bc0f386f90dda0dbc1e4873f0e82066c237c01d0d450f260a881730df21bb412e80ab06de1ff40d781e71cfa1d0c4d084a9153906be0a980ab035e391471a827b1a7d06be0a88153015606bc23781730df21bb412e836f0ffa491c1e446a3804609aa237c1511536017c3a186a3015e11ba3c6c74309511a8e0a88a9b00be1d143a1873f0e8248c40cd80ef039e0344237c06f08be12920d7c14d1a16343c923827b1a0d02ae0a98151029a02ac0b48d1f1a2601d40f39231035e067473e825d029a342c67b92a519de33cc168805903c200d4955807b0f1a22ac3cc894c8157491c0a687d1029a02ac0b78d1e8157054412e86f90dda0dd40a9816f0d4605cc3fe846f00ea4c4c12e8a93029a1cfc3a08d071a164a4467b8cff068e07841f180ab0f2e1e6c454889b0f8e1eb40998cf301de4a7c0cc413381c204ca0a9d24702a52b162f88c7895430094217415382a21cfc3a0815303ce30a254ecaa10d45268654e8da282a705440a9814d1a261d143a1873f0e7a1d0497c82ad004606640b281ce8fa305bc689446b8ece08221e4c3c90d45054e0a8825d0df21bb41ba87d1153611ac6c780d900be05cc3fe87450e861cfc39e874100de111497c82ad004606640e7816305f21b0406c805f0e861b3425489a102a62b1254dc04315352b166f18e771c9a356c94583df15612a6e3a287430e7e1d048cb469d8cd21b32235c15104ba1be437683750fa205cc3fe87450e861cfc39e874125f20ab4254802323f6066434e81cf02c61a8c23583c988da2a6c54e83c888d711ac712415380ea054a550c46d07912a761a183471c2d0f261e48aa482a7054c3518a9308de11b454d81e111592a6e6c68d851b260f7c1a08aa49527016402d8d8c915b02ac3cb88a926191f460b987fd04ba053439f873d0e82341c68f8cff19ee016c16a807503ae0d1c3e88d2b097a487497492f9055a0abc6818cef004602fc01b8e0123f611b40f98ae90eaa348a3e8c07500b61cf43a08d89096202ac3cd889b0fa222b49348266915b053439e860d0d6e1b2c69386131a3505469238150902f07a405c47d3993a1d745d24469827e03fa1f2c22704ad) (q (ReplayFast.packedGroup 6 0x4e4e2ec8632a723017c78b827721a54e3e38d8b3f23d94e3600c826a96971e1c40e844f16954e2e15682a727130c3c9bfc3b5076106be06181df0346155c68981af26fd20a64098828a70f02c435f5385893e4e0e1fa8486a703036c2e3821aa467075c1ef9232a6ff038c0d1817ca6fb47cc135537b812a02649bcc3b722fd4dde2ab81808277076c074813aa6eb07840708dbaa6e70ff43805371815a0fd40288028a6df06dc8cf4dc78afa11e46e3536d81a201ba9b5c425009e18229b4c1b9233d1a16263868507fa12229b3c20f26b1215e4408856a6cb21ec3f6536388ce19ea2f7c7ed0fee1dcc45385ef0e654746181817723a11f0603c87c0a6c313a49afc72b0e014d7620285071086211c43787f70bf21b74190535b880a4c562e885f28daf1b5c36c9314a6b316142e55245871649129abc4030c9e17ca9aac4051ced4d4e24084aaa67f176499f507f8c0e1814029907ea6a31a4c8cbc5d1232e19ea9a7c30d022e0cea9a6c40f083a00a23e0c1ad0f821412550c01715414d2e11f82e5056d4d26026809ca68f17442fa8f999f3221ca9a2c02d115d4d0e39086650e754d0641e88490a394cfe32f8604a67b08fc2fd533b84ca05d299cc49509263d6a881c7210e75413e898904f068a440a99bc407266b1b84999c84509fd4cc642286e0a65f162c25446cf8d5e1b3a7e2cfd31f8a06847a4530ba6161fd2996c5f5265721bc3f9532985fa0c7a993cfcf03423d0a991c23f263f17442fa531d8dfa0cea98dc5d10cf9472e8e58500a62f11b434053158a020c7c989c7f7108d187e30f8700a6232204401530790de17ca982c23f24493f5698290769ed73dac7bdd3071faa068c7bd530d8ffe1fea7b5cf6b20c94c2e4228500a5cb13c42ba4fc7805a01a497288869ed73f1c0d28f6aa60f067c0d08f4aa60b3e840d0909ea60708bc1365301809a026297fc6d50db6146a97cc235046e1c02976c5c70b714ba60de82c301394b8e0748b50a5c301d425d83c4a5bb0a5c95590fca5b7047c19e52cf81aa0af404c52cb83e20eb40c952c981b64b1e0f580b8a58b036c95fc1ed01714aee15c92b184520a92957d0a3225a07ac1ee52aba5563c4414090f0a55b3ea401a9002a5570a5413d82931e0d4aa63278649180d4a663af9298a54b1d7c3ab8c14a5474a6c95187590eba2f52951cceb0ece2f6294fcc6d0eba2e4294dc75f0eae4a663b18bd6a52313c4722528d8ba217e2945c0531a4d4a1e24a84931e994a16420887e9943328421e5283805a125403e5281889e110293ec55708e149e63dd879100f949de0ed80e902f549b607080e91e7d49a607d819a96a301645a8526780a600a2932c5e324b71ca4380525781621aea92ac4c10c1e10fa929c0b104da0064037525183de03d40a3524b83aa496c09c5245860e0eec19b523f875a0a9291ac0d5013148c62c58093039d29ce53986550c9a29d2539ca830ca229ca912c5cf0be9486e2708500a42f21ac2fa520f82360cda8eec5810e9946ce39286670e7546be2788570a33f03bc0c951978be610c6433887e884f109c00d8430a313013424f907f87ea10a280cc6671c713e663fb831c9cfb1bf43044e7b8cce181273bc83f10d617cc36d84fe9ceb13ac2884e73849a0cea738c6690c0939ae0a1872b0a5139a642084fe9ccf1bec303860500a60fdc2144e5f860e0ce272ec87b0fb9396e20f86089cb31a4c33f4e579082200272ac5db0d1939462be84810add39362bf8e45831a15c2720c5df005138fe2ef85dd0051085e1da874c841f085c10780b89c771f0c0d5c10503551efe94a87be9c73176c3034e3585fe0e72719c0751c5938be10081a89c5b17443404e2989c61572712c3ad2591388603a84bd0789387600b82529c331d2c2524e138afa15d20bac1750c35383e1018d3300f5383602680969c13122c24783f523390cc6198804f04b1381670481db1c093826704901703c641fa704c1e103ba079480c4e0583be07748274e01a51220626fdc2d305b23e626f9c0590a2e22448db813a9bdf00d402c80bf1bce04cc6f5d24d0f15379e0d2807a9bc71c2438282589baf17843464dd18b0a073a6e7c033089610fc650cca100d1372e02080969b8f16b4278856e9b8707bc07a81928ad315a42774dc18bc21aea6dfc6c30c1e1aa26ddc34324b936d603d8d33040936ce07d8309032536c606c8461808e11826d6c1e1068e49726d4c60308ba10aa6d2c4f10af216942b74da3818600e424c807e9b3f064c0cb80fd0add1ea6022846300dd17a62f487a89b3712d425991649b2b16243a64d9385921d326c6c5830949361659684289b03214442a85589aff138c2ac4d6d8632041a6b2c30706691e6e3cd82b29a57038c6954d61896a0f126aec02d08aa12640348d5ba5ca01f26acc7891076136a6aac49909ad35462ed8604902f018440b4d4f83f246a26a1c3ef087934fe35880b89a77014c2144d37840a01f4699d2890f9134ae01d831b020d349e596842c9a47132435e4d1f86ce0d7c3804d1b8f4e1e3a68bc2ff072d344e24c807c9a1f009c12c4d0b826a48941334d07815e0f6a681c33f072533fe116825699f71c0c3a64cf7a49a1e8a679c517027533be1e292349953124426b4c4390c61aaa618c39502f530a62c3874c983f0fbc21f41bf837e02525a1c6030859) (ReplayFast.packedGroup 6 0x3a9602f8ea39dc6111c7724ea180be3a8479484531e6d3a862268e9f888e3cba6c9c4471d210ba62238f0a83730ba40dc805f1b263c5c74dc4471e29364e0dc816727712496030805f088e3b02174c45505d10f76158807e85d3113c0dc913702ce4012112c5d90c0906e62228021002a0894214850f05d206e41ee806100be150c298816d089e3a6c9fb8e9e844b06e40b38224922b018c02f80cd1db524460568d9305e124360b681ce844b0f7417484bf0372017c227844d1d662454488805f1d46180c750822500c23a6c0f1849100aa24943bd80cd12191dee3bd84d89d4701c403a8e83093e3aba492c6c100be018c751827327223a9248ac2e9089e06e4226805f1d661ce41ee80611d36145c24884bf088a249448a805f1d6608940308e9b03c602d402a816d1d3e033426c883110b64b841e2859f1d5e01c42aa93851d0524960dc82e900be113c1ee89118b822432174c1b907ba3f9417485c102da3f62174c05f1d5a116480793d90e7201847dd81e3096a03240318fef088a0154010801505d240343d0883b122210ac24884d9122b1b0433b42e980be3ab422c900f00c63fbc2228021002a05b47ec891500be3ab40318fef0b1e12442be82e91e9e127c2b784eb12490ba60308fbb00be3ab49ec81e3096a032402a8071005a1e84457883b05d213647fb86c127214f660318fef059e0b5c7fb90110d964e42806c0b500e201d47a7938520193f960b381b8923f02cc00e819b076e0652489c8470fee0c920dcc05f0372143c485cea7089e3ffa0dcc3dd1fca1114489805f0b1e113c75381611dbe17042e5805f1342018475f851703c612fc490890b0e9a06e429e8ecf123e03a409a87570b471ecc43285a29fcb017c7f28f169227017c4d0844512420f7401080150a1a10a42c1857d093a4f649fd844f1ffe450483d855702c2244c2e090a2a7f7017c4d08021002a143421489210afa4f6424e85831d4e3c64767855702c2244c2e08ede8efb1df427f53f988aa39829fbc5c10a2e242a9fac32527e74cac2fd53f185b609f487653ef8b0610a29f1ced3279b0ed40c952e383aa0822490c021002a1c1c382842c87bb4b8c1ee805f1242059c78d5391815a0be2490c3dd27564b8c490844d26d202b4031805f0b8e17140b3854313423bec6868edf0e9a4e441678f09277f0aec1785391888e017c78a8445004200542148491116a018c77d8f1d16863bc406680611d7e075425980ad00aa0f1441884d90d8209cc17c8f08953b02d4031805f004205e40a8c15115392486971892107b94bfe97f8618a5c74eac1ee81670a864ef47f2c44500c6113c22c914521ee2d0c9c84eb5889e428a758c44f215d248602f81671e2d243e48f875712410f76222806300be008400a83dd1fde3ab49dc8459201e243c48ac42b1223180c488490fa6d20f7402f8ead08b2403c7ff87391d62247c22a93b900c63fbc75a8531083e242c48789149d6b017c7568459201e4ee40318fef088a2492758c3dd00be3ab422c900f2772018c7f784450a8624965a1891184ee3f92487c7110e66227c44e886b10924bfc13b85f687bb113c1ee45038a8610a21eed3cd26d2017c75885030a6e22e428980631d46018474d8cf11d4e20b422280b300aa008400a8225277212cc298816d085a147c2918e9f0bfa1c040ea80cd27c6492c9718ea9067e3a741d583dc844b017c0318ea3015a0b5c1678eb525f63a92111c22504461dca486c16d1d3d140e9df805f00c24ee42a18445279a2d0c7508021002a10b4223844d0a9e3a6c486843727de140a486c90f0eae2442281c9251206243428a85190a061df439953ef80be018c75180ad0cb60be41398ea4a77f017c9df8eb0a7db207493991b524ea001c09a53698b7a4eaa8bfc5d90c0d18d6384917e8c6318d437786309687008400a8b42837302cc00e801503724da41d9812ca7d7180c1638256a7d301c4016807d0f1e1e2c92c83c504c6497268dc1a51a353dbe7b7906903463dfa7b7c1a5033e3dba9f3c4a31b254f96240868ca7c70d1c16a924aa7c3024c25653df876e0f629eec3f308e14f6e0ed92e2a7b302cc00e819526f2066a9ebc24125994f567428e9f1d06068474e4e859d0a3a1c0d18ec69d0b06940cf8e849a3701f468d8108916b017c0388075116a3a3c24f8f18916f2d4429888b6923b0b5c1678f1f0d963c2248cc4450e72017c01080150a9214f4485891d0cc2199c48c491d91d602b402f891d05f20bac784844f222d246648c842d086e4f4e9de8f16a1bb10dc86e53d18b9e4e3a9e7c05f1e2e113478e53cd80be3acc2268eaca797018402f8ec5089a3b0a9e4c05f1dd2113477253c78ba64e3a9d3c3b7274d4f160198069081620443c153c38b9e17ca9e0c4e123d94efe05a80b30b714ef62278455226d4ee69dc93bb889e115480253b980be3aae75684471d554ede41d93b589aa1d9426b53b3889e113479d53b1908a46fa6e7c3ef1b9d43b6031805f1e02430e861828921d948967cc9224a75f0bf412085cf244a1c7490f53ad902210229d5d3ab12421da447a53ab8eb61d7447553a98e4a1cea918c3bd24614e9e2bf818d03914e962c4858b08514e8e1d9874ca2ff0eec8bf53a185720bc29cfc57f0e994e7698992d2a73709f413b90c8a733093473e8334a72f10dc886539580c6))) (q (ReplayFast.packedGroup 6 0x11349b48e991172150c5a182731d1110ce174849f093a1244458884f02da06bc0dc81010166017c00e8d931dba3a1c25993c9019e10cc0f181db1dce3b1c2b5891f039e0652219c03500be018c76d82cf01c2111402a8433115e4884158908d1db1364e174849f092222c4427816d037203840d780b300c6017c02a801d03aa364c7458e8d096603349b482cf118e236c28b82051d2e06747428e0f8ad606526c9c1d5037200d405f93691dc5340e03086e90e0e1b8c54ec5290aa524763a480ad002a0ed49bd48c783aa032c5a848c584a61822459c0b3243202aa219c7ab08664bba174c1af1162231c02f88c505d20b3c427816d1d4a032c0ea81b901c2015448e9369041222cc46d491d80be22c446281af05d2213c0b68ea507c6231c16780cb03aa06e400e844726d23c8448e8205033a067c9658ed0923b0754070805f00aa1f2c46d925900e604cc768833f1c49236e3e587c724b20f14219c43302692316458884f02da06bc0dc8ea51d421ce446288db2721240e0d288ff817e383a462c05f27b23f944628d9291b706bc02f88b10372213c75086cb11b61304463816d1d4a075454e80e1002a23fc68a80cd26d21d34481807111723a442c192ce92070b5c059805f00aa1ddc19f834707b63c8247fc447035d236e2238f30918f018c02f84471dfd231615783b91a0522de05693910e9a196c17883bd077222dc46d8105118a10dc46348db91fe10dc48148b791aa10dc46d48b589f61c02427c1af03721114030805f002a007c4588ebf01c2111c25993cf1e2a40b40f18517116e3c24427803500763a3c9f58ef0909f22d4248884f00be22c422281b900c23afc07081af0966111c78a902d03c6145c45b8f0920e21eac910928927c64f3c0318efb015a015483a8b431de2087c3b783f31e32127c74780c300fe2d44157891d05ed41d602f80611d7e038405980ad09fa04240ce8543043522d602f88b1088a06e40308ebf01c206bc2238f1520e21eac91093e3279e008400a8429085613f43018ef1007604240ce85432335213e83887ab244222c402f81af088e3c540dc80611d7e03842228071000222d47478491109d22de02f80611d7e018c77d8021002a0b3c0678b51116e22d42488428a05b4f8c458805f205941c69f188b100be06bc0dc80611d7e03840d9902d9e36171c9d548b1889e06ba3bec021002a128c83841b383c6145c09a41af835e40b49de81af205a06cc22c9144836706e4030902d208603840d7806321ee00bc2228015003e06cc3d1827720ea434a0d9d02d035e06e4030904301c21df406493ab0b8e450c0f184b511620f042e48e4903fa017c54d80ad002a49340a9925d067e4abc1ca874d03660edc1da907b012a49dc0d18fa491630184821806321ee01541b5912d05aa0d1c4588776909f02b40108015012e10a40ce884ea11b005400f90759686180c12c84fd0632042a816c16d0ef9232e158807a914b115422c91608efb06bc3be88a51196427248cc4fd0851232e0319093015a09dc9d0908c914b06bc3be806304fa424a3bec1af00c60184452877d11960754816827d2071232e0d781b9018a00bc222806300c2115422c9369040a1f2c3d390ed123209f481691071196443248cc0612246449c81c88cb96860384427c4fd02111df69f19369035e116422a877d114a213c0dc80c5005e040422280ad00aa008400a88cb01c2075410287cb05e21e9c92c92310212041c09984fd06320cfc214839322c2153c48c48cb80be2a6c0308021002a366482993a50e991df645281af08aa11649d585430a6e153c46188c511961384388877d0e6536f641f84fe914b06e4059819d003a06bc22a88a5032a0694427805f153611146de8fad1a9a1d3401080150afa41c628684289fdf15f42544dbd909e06bc6de80ad002a025c059801d032a15f402f8a9b093e4fe43a64dbd815a005404b80b3003a06542be805f1536111425289210e9922960cf819d00be2a6c0568063002a36f47b790712106025c251891104fa41d2427c1af0372111405680150e964eac2e588a5109e067422a93e91ede0b0c04a484f835e06e49d5874b0b96163c427810100c2017c0b883bd015a3fba9f4c021002a247c9e6856b1f5a469428148a58e964eac2e5858f035e06e408084450166008400e801500ee069442783b7038a066c2b591a508aa140c0d280c500c6018402a910720a6457407081d5092a12c49f4484f835e150c29b854f1186231446584e10e22146c425884f107e22943998457237d0e8605983a107a94f8e0dc810100c2017c0b84fef85e23fbc87653cd816602b400e8015037a4f3404a4d039a0637ba9c7c4e1271d4f66056900ca1db4fc487693b984ee432a806c2c905e13fbe00a801f065a094a7f2c0ad05e13cbe0d280bf00f906ce059801d03660e840c94dad804200542c093ee835f017c9d58f170372111405a80b3015a008400e80150a8605b46d685c50af2160c2c28f35032a10a424380971da63ca47998e93007a06ba6d6c1b900be4eac2de8ee5019a36b468c8a9b0e9936b602f80611d86075407080631e0202cc02a8f2f040a1f2c3e492590f6e04cc6d6833f1e460f541ca83a10f5a3b4a797c05f034a3a4c05980ad00be007400a819d033e4f8c04a4ee3834a34da68dc035017e346a757c6fb0a21) (q (ReplayFast.packedGroup 6 0x15b636981038da2198c35f408391ce370c157874d0e064e4404182ad003e008c11780b9025a07440f388bf118600d42b681a5132e1d5c4ca4083885a11146e182af055a007c01180b9025a079c45f88c3006a0414081888f01061e3c92c845f1a3234840d98cf48adb37946ea8d831b9a030c25a805905aa22ba00ac0910ada15f423c847d0e7e0abc1da8191075e0eb414f874d002a240401487050e0612b40288053008e106416680db05de1aec33b805514e622fc46188d311ae265432a899291af069467e82911b91234e38187050cee015437386e3020a234c316863a91a71c143818649136518ee954863b1389230e6bc85c11abd22fe6a985c11a7101566f485c11cf100563718467002a0184031812d06ea14a4031806100be01543818491095a0ffc49084451186234c46a88bf020a1d8448448bf80c6018402f888f117e3444682834719e923566bc8d711ace33c425a80c303ca0b549a248d39a8e33b46968d4d1aa634c46a081e5019212fc070851705aa2d42461c70511a6235c46e88d50ba21a042708e6910fd02462be847908fa0b0415e82c30122022c461873f0e9a1c0c4878901153a26bc62ccc590eae316a4d7c703135e0ab4011822f025a359c6b182731ad526be08289af1a071d5c4d84a9d94da1d5c5374901831e02e2461c2c3057a01dc2b6873f1a06230c6e1874d1202241635d8d7c92031b8c38186d10da61afc3318a9c91cf4b2c0f8801d0171230e0b9873f08ce064414f8029120a230c47393a51201239e2e88681110a1f1471788e6a74b1c143a6539b8a020ddc36f831e9a070b0c15e939b1a06008c0c882ac9afb1d6c3b287690da22f5a681c12d0ada1cfc3a687031a061aec9d287690ec21c0c4bb8bd517b204143498d7ca74b1da49474d038dc61c0c36986d10d7e198c6818dc31539340e381829f1a0600a29cdc73f05864e469c8874ca733079c10d53918e061da49bdca3d26ef1d5c51f52dd80ca4b726d4c0531b5136d605f8db48373032c0dc4433817e10ca5a5c0c9169537ce0f18df29b7f13046df48a9896e22a23d7c0c90f5d41d637e907487bb00dc1ee536d85024e6a9b0c1df26ed4d4e2be9352a5db1c1c9b052a98c7a4aa2689c0c31a2548660f692ec9bcf00d46f34d5d8186357244cc0cd1131224602e8890911f00b444750718afe4862118c23120e13a860298ea09b7712c46dd493583e624d29b4c1f31c1d483e1dd920e9e5f00d479753118b164f82948c1f907b5221e2bf929082670164099486d817a221a0a6c14d10d94c1639f87410332009439e8197016e123c0f880aaa48b1d0400f873d0559236e31088da9237046c922491780824db22b4c1f30ad1238648b88e1123647149888e32a5cf466c95780989c8b122c244802707f6391415552af80320a9a90cc18d0ae547160398e34a33702c48c5c2a7004e1222497c92f0eba23ba8c0c7590ece23da876c2430569430e3209304a11b008c00b8258a0eb0ec41da91c4a01b035480641bf81a606fa838c34f04dd40b6113826e9e631bf43194f0f8dfe0dc2781c04525cd3b9e18483b307611ae626386890d713b8e26481f90b6d3b56027812c9da3101c9464ecb8e361c4438b8ce29d7f113c4524ebb980a302c3488c10980b1a543498c049d731ca42ec862c8c970ae48dd46498cae1954600463b8c76192c3248c089d4b017c06891a88f3303a40d080bf0f31372e0688dca9d430ae43018e978452095a743c4eb0ae13a1606184b7115d36f62f280289b770fc424984709b5b08bc1534b4381fa15b40cd4941a18609f49dc4939807e114c2f8840a8f3307541ef87991b7524d6262856b0b6d24961dc9398923f0e4439d45e78bce11fc346491d923a24d41208938923b08f411f8940922b16148c0491183ea0f6a46dc6ef0dce1bd437d88cba3e609b245bc2d1019e1b1c8c548b1809a0252174c58b039d06be0d793aa8373069446541af85d222c40d788db03724f2c2228dad1242018402f894d004200542a18537085a2d0c75c8911116e3af2488c05f00c2018c1398eba91b7113c49248b38b0e1442427c6e90dc614a23bec1b1012d1dde27184fe8d93138c6de4433806a3b8a1d0c7390ced0ba622282e9074236b49d543a188660ba41d08077088a247c0108015095210a21d0c1af0372213c45882e9086612cc4598445124205b4031805f0d9224547818e8b26d201d43be83a112223be21d0c4450efa017c031816d1db6248405983a105a23bf43a6891d07b10e860ea844512420384031805f00aa236c3bb8209040a0cfc1f1819f1dfa3b2c1d0874c8d93213c45882e9086622cc222892102da017c01080152756150c6d6842909521b249e48b4312223b641398edc8d9311141748021002a4eac2a18429092206bc45884331b5a12a42de88b31242017c7428e870d9201d40398ed5279a1d32364c0cd03aa12cc02a86c90ef53a1e0dc81af11620ba421980cd03aa12cc45984451242038402a8e8700ea236c235877a9d0f017c4888f0e9d0b06e417493ab0a9e111401080150a8610a402a8e850f66098c0994e85835e033424885bd096620ec26c8d938ebe1d6449844338866005422282e9004210a448fc543275510ce22282e9004202d40bc8921093a10cc05693bf0e9910ce174849f088a22c40d7806300be10cc0388e8b1d1a) (ReplayFast.packedGroup 6 0x1d6c5dc474f876a1d042338cfb093a14f43a7875d0ed232744d884e3020a140442188811c5a1a046b885cd1cf51d3e60284e123ae2eec4b68ba50e9e041428051d78eb625e45d7810523ad4f3627185010e9f210c41e888123aa19fc3a7855899872f443b48cc2a7971d04539858319f64f269e493778ec64dda9e4ca870eba28f2920c0b724814f1e4408e2ca7234d143369390a773006c12c5391855a0064013842d262102d620b93108043008405a537189e600a2106c20d01714d46263848f07ea4c4205ac0b5091d30362e98715181938d60bb8e2923b238d29a2cd8f0d994b462829271908a21c26c7c4c724812b9696886690e0a490c24882af055a00640118027046e08a4096848f0c1202c405b84c7093a127c03786d105761d341ec882d159249c46c787d10ffa2b9401a8e84a6770ff41fa8604a663199c968c2ad046e08a43034fdf89c6174c38a868310fe220c428885905f63f7c71452a983de03d40ca5285913e1fbc41f831f0dbe14028ebd17123ae486a8b5d2850a013f7e0b9937e9227244c28042258cba089266ec7391dbd334e2cd916a9607270c6348cdd19a62c0c08282651fbd492e390862ca3bf1c0c3a0870126fe1c941ed516b886e45aa8c2c7f10649425e84b85c12235301e349869b180d39e638187410e4218dc380830f04d5334e1208cd29cb300a418b8e5789ea1c02635c5d118d64d6a717c4e31c52475c27f4a5d94ba364e2e88c6b0be531ee2cd8c7a94e31d5c4bc4a5d94ba29dc5388a1d09c6174c38a869b267535f606788ac9af3188c35f4c5b898e1b4200ac73f0afa0054494c3bd12521d3454ec703254524a654e857d12512a7623c8a9d01260ef40c38c5b055935c66b8875d0ed232ea6b8cbc519cf1d6c5d84ce18eba1d8c5ad4cd7a6f624243ae8a6e999338d48ef92cc98d710c43404c5b803e08a46a482cc953b15f40c68929a30a15c200ac57d002a15c4374890512522a745c7cc5b17261d645c74c5b8eba1d9c6354c0d91ae1a0a5e7cb9f0eba1da462d4b9f970e1d6c5c94b8d97061d746284a5798d21d745c64a5394a61d745164619886e1862494c015120a490c2be85710df61bc437484df235e11e439f846712522f3c54e86bb181a0ab4114860907fe105c31b82af0e9a33243ae875916d62c745cf8a5717920bfc3a993c6999333246708767179a335c8cc4ce196b2338466bc2ff237e174c38d933099932e8c3b38c928d07174c34d8682981b0abc3a68c0d0ece1d745ac8c9319ae0bfc31b85d119c21a0438d88d6981b30343ac8b1d173e2f0417f87170ba2315e428887f0d0130365e291991746174417f86810c6e21fc5e6871b10a1243e60687670ed2243a606cc0d0eb61d645db4c0d97ae1d945dd456d85760b0c2b64c0597461d6c5cb4bcf91862a762be847908fa1cfc46ec74d05760b0c46e4a73921229bc3ae8a3294af2c7468b8e57237d289e20291be92530054482857d0ae215f423c847d0e7e1ba43a682c305762374494875d19cd24b66028c0c9253295c5e748c19182249e3ae92d0918323045da48dd917e15b6256856d11ba10b2482c57d120315c4374873f042d239e1bc9328919b014c25648c18eb62f4a402c24f0c11005600a80918afa20142be847908fa1cfc1da874d0e062304473829f03220ed42be809091831cfc2be83b50e9a1c0c14f819102e611e423e84670b9607f420c89010a9a24842568077057a1b4434789050cfe22143e281a911821d744664905a51e1d744934419815a022c20c802891cf364c49687571251235e428887e9187230c3ac8767147d230e542875d147520162e581e71185200e0f380b88c7724143ac875f150d024648080290116172c25680db0121106617784ad0123014c1664015802a02440b9857d08f21cfc233841911ae237447388d30c761c143a682bb144e22fc54e8cc11c6a200440188050fe222043e18c571cb229ca62bc2ff135a315c6648bb7020a0f1c18f81a707d23fca660cb450eba2c5254eccc50eba2ed2513ca27146629a42338a6f078e0e6c40188811cb222fc535463b88f2235c473857d08fa1cfc2338a9d02e6370c921863b11ba12b41ff842d198235c46bc8cbb0eb232e26bcc5d10d0221fc4338241251935c666287571985330625688dd11a6490c46b8dc30ada4e6415d82ad0e9a08d437183750726351a62cc76317692a7646e873f0afa1c0c3a682bb0afa11e423e84ad085a15b4487875914e71d9c5dd490f99921d745db463b944e299453485d10d022214403839d05f60c0c50d83750e4a2a7220cc0150afa1cfc1da874d0e06316438286e70dc61c0c14f83ad03220ed400a80910afa11e423e846709220abc25683ff121e2404014937100a6011c20c82cd05de1aec33b8a73198218ec316930291ab0164925463b8e0a1b9c37187030c5e235408289a7136226b431d935091ab34b46b3805b11a93306661875f198129ce5328a6914de29ac5399350921f1c0c4874d4788be05c2041c9130a0d005600a88d711ba020a6a0cb93135f1d5c5c849978eae2f12484c7690eb628fa482ca850eae2a0a46ec0190559235e05788c3855a008c0c940838afa11e439f80830e0a1d3415d88c291a703bc09648c3920a22fe36886d30cb61afa041c479012215f4256801508fa1cfc2488083057611e423e842d120a))))) (q (q (q (ReplayFast.packedGroup 6 0x21a443d867b0d1e1b344bb89790cc21a0c4b84d938ba218e433085f5135221a443d86828fe31d041db818d1b251f0e2e8928d0bea0ffc31c84ad0d9a1b4c03b868f05b619ec72e82b68e63022410981ca8907120c8cd873117a2153c4604731924e153c9474483834e24a49e581050afa119c39887f109061f0c9f7824326ba172c0fe93e90a0e14041ff84df0dbe12b42b8832300ee38ea9aec10508ce4d749fd832305fa2ae43ad8aaca6bb04142be93f68f871d743b4935d04864ffc2e581fd0f860de42a78b08a7ff1da43ae85d1020a4f3c46f87f310de2204946867b080a1a3c8f08bf8a6bb04144ed8a15140a239c2a587f513ee2114202850689071744082846726ba4fbc12193f70e4a4ff43f9886f1102120c2fa53fb8ba21fcc440867b0d1e21bc946840527f61d6c3418bb327362d8a9fec32506460ddc36f873b0c72140493885f4a7f71fcc3fa886f108a4a3490d8405180a14e45b753f7a79e172c0fe93e90a0e140420284e116da14cc5d053e99086211c43787c527d24a323e1c105064a020c3fa83ff0f8612b403b81aca7df1d041ca89f119f646643ad854f13d14d76233875d0ed24fbc121935d0a9e4fc612185d107060c943f9886f11024a34861867b080a32fc347939b17f14d763ae93cf07064d742a68c16a7df2854502854b13ee0e0c120935c8fe31fc45e2875b1786153c5d847f18eba35c42a78cd88e6304143b18757178a17443ab876313e6090c9f787f110ce0c9439885f4a7df119c43f8e2ca7d7198439d53e9835a0ffc03b84aca7c719849f0c38f0e754f36327935aa7974f242a78a72a737198c366539185fa0de418e537385fa0de4121831ca6a31fc447349058ba221bc4408904a6631a3c36852e780960272957c72f135d263606c82f092cf270c3ae8972927b26343ae8966926f24f43ae89369f330df47cc8ed0a497462c94751c587f64dca8cdc72f251d462e33386cc8bd7196c45c86311d72482a18fc31f0bd61fd271dc1731c761fd28c0c8c522f3241c24448c5804e006c46249078162241a526ca4d0eba28aa719ca350eba29da661c079093524162f98483900e19ea0afc905255e4b9c6d68e45076e06340e580b7090646c42b881cd239208d4378814902be330a6c9c5711a071ba43a64cc386e20f6a634c75718d126ae3ad89aa98b326dc3ad89a694e31fdc191492f898e02e2494c1a72336462c483c2f118b5241601182a6918b0ff41fa88c49203182430386690851238e3b08d0291c3221446cc76314e122ee43888730fee211419186df0a09201e34786390d9917ae422850683571c445d141a7834e26bc3818807179d069e00a81ab076a1d040d3870319f6201c2b18565117623042338a731ae238b443f884111b217ac4d8875d12d917ae2338d711c5a21fc42087f1020a17ac330872127361cea2f5c10508ce35c4716887f0fe20a7c2f588dd11be2ab41bd932891bf1d744738af291bb0a7c187938b07a6477a2f5c3fd0bd523663b4875b12f22e0408284070a0d069e0d38705100e4f3a468ccc3117b1d8462c41a7a51e00540d58467279e15e440386e90ae205cc9e488c9119e069c442c9c907d71d744bb41a7820a069c5e18e2d080e22f20d3c1050eba3364716840710fe22143f888410f8a14140d386df07d60c7a467cb7f0eba3132464c7570ec64f245c08979178a101c0828e2d117b21fc42085069177199c36982b90c0e1a1436648b98bb2196c30348078af2085a3dfc4f9032215c23a7c661249515b620391be8833101c6c943e78e820c3c93241ab8afe063448041a9975e45c45d1409182da0dc200ac74f0e7e15f449480150122460449740918e9e15f423c847d0e7e1064048870511b9024600a841903561d3c0d4839b012223821cdc7690eb623da0d4c07300e222f446c88cf1c6622143e2880703520e6c1f388d088331d3c2be847908fa00541da829f120a4cc40c8818f083202e445d875b117106ae039807111be232448388e303561efc8e240918afa11e423e80910ae215b48bc53318122241210bc741042d4906390863691af1c7c46b4cd38d36334a8ecc59b0ab138d6433928c975702dc1ed4b8f90fe219c98a4015802a1d3e3a7858b077a024c5c7924124d6066c0e58215121e4f3c9989390971f0ef42c587410e9a1c0c95189af15cb162c1de87410e9a1c14381809308ce4d449e78e0926221b3423b83ff08ba10b402881cd02e638bc4e3c8c30eba1d5c5d648c3975e1d8c659474f95ca2e3c572874f08ce230c4e387670eb22ebc4bc8e351641271e4e3875d163a2eac71a8974938f271c6588e3516b145ae8ec839c95cb1d3c572916b268b2f3c2a789aea2d7119c9a2916b27914d169a2863908ce153c960cd7114e623042e88e2d10fe219c12085f48e9f1d3c1da8741179e160c67d89af94de1d744d74a6f97261d8c636474f876a1d043a792a30e061d342c1890e94d72a14535875914dd2a163ad87651509331e96087670ec61da466352c1a5821d843af8bb6a5832f543b28bb88e9f0ed43a0846727961d3c2c18cfb0e9a1c148b5d28f25821d743b18cb319b245ac4e452c1a5821d5c4bb8bad020a4f32960c979175e2f148b5c10509c645ac716528fa51e1d74960474f91821d3c9e7d3cf27b31d843b1875717754f3e73d875d23af1da46654e7b97b2) (ReplayFast.packedGroup 6 0x14c0278510802b008452b8015125200840d3874111ba2f3a00ac0151252069c24584c72316069c2458929091a0fec1fe84c70e9e0fd400d8025004e008446b825b0a7a294c5f589670eba318460e89fb18ca3144201824321b9259e5c28b931716334c5c148d7927a131c3a780b70e06119c10b8bcf0b0a14d40ca91df171a0bec46b875d170a2e2c2728c0c91af31546308ad709ca174446b8e2c927b1c0c3a0830f0e4a1c02494c021135d24761208df89083210498a487f89c210149ad8841a66621c23e2c407125110662708c7487d7101c71741ad84d618da010c1a707d610643a088dd07d610643818021035a085c2c2896687d710640d388410f8a00541f5848a9083069c01084190e0606b443f884113560c8c46448418e06270c191848b098e1b34336884090ff069c0108419002a122c24684c7004e006c1fa86cd04b219b4420887f123a24f44b789830b36164c29e8c7c9307090486f496f880e10145ef493d996e30e42668bfc923b29a452484cd148521fe64c8c2b099a2fba420ccc5188e13346084419a51e00860d3874100421c0c42084190b06085c46e4419834e21040108703035a1d04233848b098e462c46e86cd0c72085c2c2893d083225ba420c0210e0606b40d3846714ba0c8c00a8e3b0f8a31642e8891d0d1e19ec43f8883108221644c1875b12d926961bd831c930726c44d2898322e214e44cf491d98b2174436691e10c7224742fa8871108a260c3ad8d92930726944c18ae589c6101427f4a5d8042069c233848b098e462c366863925811f16462848f07d7131c8c543238e824de2010c1a700420c8c0d38a5d279d00860d681a70f8a4f3c1f585830b96241c01043eba79e1234013801b07ea096c9e48b9d174e1d743a083eb13e2233c5728bc2974f1d046268cd9142a2b944e44b9d8ec61d5c3a088e113e62e045e28ae5876e161420382431bfa1d32540cc170eb62fda3e2c1ad034e119c4e384e311c22b9454088cf0f8a2c0e66c875d17852a063ab8763178a1f145c04a5d8e0a085c2c1848b091a316c1fe83f5149b0ae430440218042123c704801b01a64d9c04a4a0580a610b2482c4071ced1f162038905108613fa0d6c7c5035a069c3a0928f118223764838a5d09151f160d681a7002a122c263924b034e067400a848d004a122c05b84c7003604b40ca83fd07f606b43a0928f18b61b3438191df0a7a23743a7866d05720bec379937d0f8a1d745d48bbf16d22e745e384e30b364f423e2cb03150106b63e281a7035a0c8e4628907091d06b65d387c5035a293408281a70e82119c502875d0eb60c8c2c18c6b020a2f0c4f8824327ed0c8e6b893cf13d2174412193fb06464ff417e8725155928165d387c5035a29340d38741033a119c61e8907091e009c012801b04b604b452e8a0498d738cc2e54a05820a35c450282431fce16fc9f88bba940b27cc3b48a04987b04144e393cf19b2285427185830486172c0fe93e90a012e9e3e281a71193241c24547c5835a29340ce81a708ce0054245848d016e131c62d8027004a006c1fd83fd07ea1b340ca812d0c720ae430488c90eba1f148ef853d1cf219b417d83a9174e31ac5b08b6709c230325d3cba71fbe2ef23e2c8cf0f8a2f0a464c19d0916123401280b70c7206541fa83fd07f6009c263810508ce232429e88dd1cf219b461e8e2d18d621fc560935116dd30f661e8c8919a2300c21b8401200923264678cd90f8b101c1208928835b29340d3872f1192461408289c7279e138c2c185cb03fa140442387c5035a01dc4838e08a30b1d8c3ab8105033a122c24680b1004e009400d88c50136096c0969203170201e411e8f4291931cbc0ce81a708ce0054245848d18b60ff41fa82b90c122322719c583120e33ec24791851c1129360d38741149a00549e48a7314bb241c9854a4d833a069c233848b091a02dc2638027004a0fec1fe89070d9a18e40ca93c9149a39e48ef866711ba0bec719840714b94fbe37186e70c594d7626386cca617123c70485830b9633ec8c2c01b037d2fae5e789af0a962fac3ae8b5e9c8323644e4496f936e1d744b7493f89c21dca494c10511764a32475c7631701237e270930a917f0bf438e87728f7f21e4370c5d30d361862241c60b0c0e108c72041a7834e4d121d2c2fd0639069e494857d08f2069c24183a5117e236413085cb0dc21efc44248bf876e15f423c818d0ae21bec37f91bb0762182424f82a703961cc400f92c6874b24a42be848308f2069c1d285cb0dc21efc10888bf11be1d5c47880b891bf23d405c48bf8ec61d7449880b88f7f199c17886d28dc3036c45f46838e520dc21d2c741125215f43df84830e0a11f42338a73279e23043a681050cce237c370875b11d624fc2788723235e1cec1d283770e02177c2ec80291766108c341860b10fe08e48c2493f8eb64f3c3338c050f86138438b8aad0a020bf441e88470ee61fdc49f46e191be4f3c53981050a7a4f3c3338c050f86138490d8ab9108e211417e871f0fee1b8449fc3230b9a08e430348dfa79e29cc29e875d0ed2041464187c309c24c2c46f4937a6164ca23e1c38f2365120e494857d034e120c3f8935d12de236449b87c3127d4d76494857d09061fc413087630eba153c4e442619c7609844b64e3b8eba1da44d847c3848625cc23385d10f86)) (q (ReplayFast.packedGroup 6 0x5056875936d1e112a9e58783cf154d29461c18a50a8270f2c1e38a9ea8232b5c59c91731725503e0fb836aa80f30542668c4aa5574aac14c829505063be29ffc0f101e61c029f9c73d0e991c663868718841b084c10653e99f3243ac1428f0897df2fbc54353e18b1612aa9b9c72527c14d5e33393cea66f0e0c1c38bb894db29b41c48a32a66710dc8a1529f89f215c2937c38317a947263878c8c9f3309fc14b8efa944730f45114bbf877a1cf47604a23977e288c1bf8a3c9d8316143a64d938e5e331a61ec387187911de8d28e0908ee46b25cad3f306392dd6760844f20a529762e89356942f06342ba49e78e2a322a47ccab7110f1d7458447f19de2430413e90c88bdf11b4612415f82be150c0a441af835e23e22d6c89f0e65057e2d6872f251e057c18783090dd60bec2d685d10fe21d8c1918d93110e279c27185ef13aa2a9412193e893cf279c5558b7504863e62443ca31142e28ac2718713266d057e2d6872f251e16b43b185ad02be1d5c4f9415f972a16b43f8888702be052439785850eae271c9e491c9048614e41ff8405094a2dbc4b7933314ba49ba443c7630e120c8c44391c98e5e1d5c4e391c91701221e0a488870eae2e8c5c084e10ca221023f8d2af0b59057e1db818d0fe2057a2f7c5d10bdd2e5694d85ac93df1d8c3af89ee941f138c2708b948b5b16b4a038a0ea0e3101c9ff4a0f8dd60c8c18783091b264a7c9e48a0f138e502c1218539188b101c4674a0f941e31146558b0117a2101c8384d93861e1bfc0a483b7031a39342d48d92a6271d744fb5071a6e63916989877698fb30543ae8b6a8b5b31f4838928f18fa16b4838940f0292221c72289c723921d745bf540f98fa41c44d748878b4a221aa06d2d509b116b663e9071251e16b4a05c9f10eba28522d6c5ad135e1d0431a89c72792090c9998539080a4fc660b93c78eba2db229cc5390eed4cce2998148a38f116468050718a6a052263ed1c7280e31f2722ccb32392313263ec9af18fa271c94791c9119d31f61db818d02bf391464c83b7029216140c682a7003231f46d6802702be169c244814f02ce15d437883709c8b05242c280b70b52391483851c7a80e471a52ec3b7030a29728e3d28f076e05242c28741238e4a8c19186350fe2502c03b8089138e4fec9e4875d11e227c45d082430b364ccc0b981850362156c2e588552356219c9f85333848646ec1d88e0703f246ac31c93328fe305243f8801f054d1c6638b871915b9471e3a08a15192a31b42708635150e090c8e38c17080a4f1aa05d1a512de131470451c78a9a05223f8c585076e06343f891c70b4e16a405c5409816216eaa03c149076e16143a08cfaa80b1d9c6585403876e05240c682a7238e007c05c84790b4e41c2a00c21526b14ffe2028be2a7fb1014329933ca7634ec43fa53fb89c61394627485790ae45d20d4c1a9063936f639387010e63178c6de45ef8e2617ba2f2c5e5005116be01382568b5b0edc0c684f1110e15fc15385750b5e16b400f802709121cc405c53f787062eb249fc93f10d105260a493cea7e318e498f53eba5aa13529f4c4071da249c43bb4c6198c221a25c7cb8f263517be17e837d0ee64cd42f7889d063a17c439953e3909222729e8c72127d54e46989850494d3090c4e848c1a4e23b420a4ca691ae21c0c1db87411b2a05220d4d32b251905269c881a9029223045e7917b23921f4a5eec407080a2f729e3c4ff0a7349c494641a98e060edc3a08d950ed21d6c9c88bcf278e478c5d78b81147e23044f984cd080e11b42e8824316de17e429c81a910d11dfe3bf8868a78f05249c8c3b70e824e420a4c53d0291290e2368a4295c32b841e58c9c85d3023c17449d1848227429c8c58b19f54de639093e2a6a31c941c693eaa667090c15a92c1263d05262bf818d076e4ccc37886ff054e00646d68c7d02be29742dc8c9901620e3c04c83710292072a0afc57f031a057c2b953338afe06341db8e4d0aea2974606530b856a4b063f18872a4bf4e44995931ea4b7099430d524b898a16ca911c4c7238a123a8f0c8570cf5477e01384faa3b3090c1d251c988da101c3bb9185a78e210a61cd2710bf52106203884094d34f3c8f1890f0cce30e4534517b96ee1d7461b517189c24cd286fc11b0675437605885b89fcf13cc8c34fdf899216ca73cc4c5091539de279870098c3475463049a585fa08f44d24be789a213345f34e3ba69a1812719c6f30e7532661ed83b094d329a464c86069c5f0b9c17589e89b270f6c8e44cd3898a122265bc401237d326602992f0905f20bc4214c7d83920734069809898d711b47174c6189c645d262cc019004e10a2623c7050bb2496a61ec3810712285a61cc5df054d30ae1c38bbf86f62efa60ec84923d9303626285b897fb1c34389870f15fd2fbe1c48a3e97d70c541d84bdf816216ca18ac315062e00a25dfc383156d2ea63b38aac821304249118204974f1c143a083150bbe1c025cec05924bd2e3632e9102971708f418e4a69a376182a52ec1f92391295e3828322949305cc2ae4a4389ca47624e1c3f5091926ae1c18bd092df00542a4896e8bcb1ca42f287009307166c2c98c80835347540d4496f834e00524b3d17b0e6524a62ec865b0c0923761c481ae91af2e0403c89f284b71c9c38041a78a864f3a010c57b09d6) (q (ReplayFast.packedGroup 6 0x3b0200fc1a7003e4f3c382873d1d820eec1db825d0a5646748d283ff09021d4c6368a15150e2d6c659823d1fcd1d4e3b18b93181639145d7452b803e4f3c382873d1d820eec1db9421289e14aca0e876325e514ae2ed88a723fa181431c852b17b2285460b8ce305ca1d4c89148a78c0e18e42958bd9142a305c6718a8705ca08f486587538a6e1d4621b8c948a571d8c0d7cbcd18161c3c3fb88a70e65007ea10825d28c6007c010c41f0959007ea31825d28424f3c00f87050e7a3b041dd83b70eae06bc01092f0835f06bc2ed873d0e0a18243038415084a18e44fd93c90eba2db45e58b1f28d21c5496687f30fda21e4424852b0ea21d4c1e78ab725d24d7c5d0843725fd14ae96687ed252a345a00fc7050e7a3b041db85db25621824a2d9245054a007c10785cb0a56143c2dd81f30389518e2ed94630c124f3c382873d1d820edc95854758eae1d74a39cb9116da10045bf5463a79e1c1439e8ec107760edc12e83ff28c64694240875728e34f243ae89f117222c7ca348fe71759518e9e787050e7a3b041db9462a8df48bc055874ca8db1d548674e578e4e395a486d3e3121951ae32d86af22fa18c2a34c23d14795146304805128a124361dd811b121a483a109c3bb0236084c0e754678b6e24d4a32c1f907615146a28890093a70f2c1e389d2a53f0eec382874d0e7e05e424584130959302e51f89f3047a302a0c5c18b253d4d7e278935ea5bf1d3496f81caa89f1cf4382874d076e4aeca275463a562513aa30c5db0c0e4bb4a2fc0530c091b3e32d86cea3fb014c8fe8428a8bb4e1c178545b8bb6182430386cb1caa0fd4a2cd319090d344e01c8d12a8af08a415552b386120cda922c6b118b6395270ec1f1033531d60118e1c8bdf31d42f78c8e9b1349140e581cf1b1203bc9598051015651561fa8028a8a712342ee945187ea1822a27c5db054a511600c80271201507e0708134a5e7507c62652278976366a8f5c0d513f93f9e72292cc9b13009c011873f0336489c05b894d82f202aa416c3fb090d16ae38294450e0a50947f3425da3d616ac48b86c10e0a4f3c979831907763b0408d8a93042a20b401e85850b7a06746c481c904ba2a6c4a684b3088e038426d8107244220caa04c0af28114e3e5f7875714a226ac3ae8b6d147a2c7c9c78bcaa81f0e0c53d52f3a81e16ac97986090bbe176c15549e79d96279aa26c36d02b60dd29c7cba105fe174c9c7544b84da47c20c1c183039207a407f54498a2e4f6aa23cb5b07862c22a22c30726bd510e23e84a49d6b3ad476f540f8b5624a438283bd0126510c9e785851d821cf437a873f0c121234163940e88334fec20c8c52a88716ac2ee82c10c11510630b8dcea87f316c24554238d5e39522d5c5ab23d71c143a083b7284516ae2d588b90cb647ac16386d2a87b1bcc183942da6fa18caa09c729266f4ba438049f7a82650b22d5c9f7055e16ac8f5d2eb0da52a2e1e38a8a983b00bc0344c0b947e4b3459048dd8c8a302a2d5c9f7055e4bac30189f7055e1c142d583bb11ba46249e78585281d2376026841f266e02b498045aba79e16ac2a191888b5727dc15793cf0da216140268705141a06fc46e87570b0a27dc15785cb0992163c02683ff054a007c01385430852022405c85ab0b52271c4d7875d09c61ddc5d08b6d1796307441e48dda79e1b445f788dd0b0a27dc157804d0e0a28340df85cb0992163c8fb8639054a008c01385430852022405c85ab0b5213ec97c870b287a212c44f873318da325460b8ce309c247aaa1ec8dd009a10a404480b90b520ffc41f89c728771ddc4d7543994b229fe1c18ba0935726ac53f543787120e1c5175435870e0e245165433847a4b328c8c37101f21c024fbd19125d627da8b4d3b322d150c622684591e2d50be28f8523045950963958e5693ef27dc36954158c0e1bf419a4113822600a2976c5db25e2181a4fbd191009a1c142fe860313ee46241fa849f260202b405780b1266e05e49c2941525da288aa0ad415072609c448b87f0a82b4c0405780b1015a0134976d2e925da150c27585890b7215c40de874ca81f283436853e386160c3401453378776105499b52e9862250ba506d1f70e9927de4fb86d093fb4e1c36849f7a32227dc0268705270e02642c593cf23ee1d340df85cb11f7132435f47f191f61fc24fbc6030bfa18e48c8804d0e0a1cf472a86b126060a9400f823525d2162c72d80890c6a1d3405c81bf13ee0ddc51194250e56154c2e58d4f281d27de0138023282a154c2e5858f0b5213ec97c870b13ee1d5c4fdc75d13e127de50a89fb13ee27f4506873309c24f8c8f65415a79e16ac2e552e9854a009c0269301085202bc06985890e9a4ba42c48531279e172c2dd85090ae923ee47d9414a85f0c4c01451f7a3ee02aa99bc129266d50b658f83cf156d50961b883c987920db29a7c59518e946460d39190a66f4d3c19d830b00514646a12804d012646442144a6da66e29b2637c4ff0eee13846375425877a1c14a1248fb851209cc77d48dd926223ec46e88f497df2fbc1c3838317b150ae78e911d04fa43f2a14c4e50b3647b2a13cbcd0c8e2dbaa12c73d28471d34a10c585279d29465288b90a83f305c2008c6ca83b2dbc5c08401172547c639591f0a837024c997541982360cf2a0bce6b0aa52a461e383cb1521) (ReplayFast.packedGroup 6 0x81a198c227066153264df875b1351042607081d50211531e3e58204a98b15e42c2819490530fc42398829081502660208098a98725341fa80aa8eff138c2e884070be611b43bf51cda37e13848e6544f879e0c0c1cb506389921aea66ad44f19aa068c83154c18d961ae2a5fc5890a2152f63578dd6a9771d243a381c8a89f069466a50f1834a067c7b34ab1979a2c641e78ab0a19b075c06687a0a0cf1c74132944e9fa3419c8668fd1223a09cc87e50cda19a0a2c13c90eaa19b432413f90c0a0cf419c14a828f050642fa833cfd104ea0a1c8784fd1a19a431c13d90d69a6b3f446d581a51a693f460d1819f1a713db67b681a3033e3df27b6cf6d034a419a7e1cfc31e9d3da67b48f449f933f240d08fd69f873f640d08fca9ed33f0c0d08fd099ab3de40cf8f68999b333466a54b9847a08fc53a4ccd8c8a194432a8ccc99ab52e466a8643199d52e6320864d19bd34ce3298cd4841734cc10554b7806201a2a5ac27104da0d648f951ef898a15ac9c14b8b8e2219641c3873323de2e2aa59c4c5270552c611794af8c4a09b2a56c3f9085552ae97c82a4a9530b4437243a18c060e8280bc1d7202d1f8698287e0a94f0fcc25c843ea94b00b4034439986060e62410c1d510424972a51c1a1006e01f2a50d4a121ee0d1c89654a1868a0d0c8804815902a1e52a4fc0450c0a0962519c37f06f628caa4ec95104ca26a2a4dc5d90cba181aa4cc22f04d5525e5aa86bca92b236c904860886e711741b9549387ea334aa48c4811c25523e0829328a91b12c426b548b84d2094aa44d3e30052043c19b548787660ceaa25c38d27511d4e1c583070ea6512aa42c6fb0ae215d41fe8cd2a9070d241a581e1026952062628486841f1c24107462f8bc218baa3fcc5b0d621a32a3ec881263551ee0299454a8970e2ca25547980c22fac07a8028a8ef185c3089144a8eb3b947568e931bd63b0a12fc0cf04bd51ce8f9826ea443094c95982a49273124c49c410ba6ea03843d59221021551c625c83f3087951be07181d302f951ae15482a5046e1a32679c1e319e537ae7978deb02653a1e34486ba91bf15ec743451d91be4ca2273c0e109ce1472280c689091103ae07580e10a014a860628203254201a2817c343068240baa34d0f70a2e43eaa31cefb0c2e3c5aa2dc5171941513e18183c3069137063908dc10c65511e7578608a87b1e140345433a5f24e2aa13c25904ae508e1dc830707160cda0dcc03503712d2e2598b4aa44f163c91353e181264f82a0cc3bb2831285e2bf8a169b1f1a246c74ea583f23a921eec0c107b9379e05f8de6825315e4094418b8afe062a959c3b325654e060f593808ee301cc3b853ed80b24fb2a0ec1d5283d4e5622a803300d132865a5844f236a2234007800319414e3e03993daa6cb14ac0a4534f908621bc99e533790d617ea97fc3b90e994bce0288428a53f1afc3665245a2fa18da8fed2e92849472637886f301fd02660688098a303177420a8604a2e305ac0e750cb8c16181c2ee842896d32d9c34d8b689b4b1bf4377836e945718ac380425da45205c2010c7290c65007e12e8a2b003e16240104a4b8e5213b499b401f949628ac2c4801f077a09743828da5279d3f9e2ef82470c0d3f9635782ac9cef0ef42c593a49937079c0cd498393064d3c64d4e45a88e2f626c4c1eb0389302e87982771e2528ae605858b04ba12b400f825d181628ac530858b077a1c142a982151b123b02515c58b1455302e00f83bd04ba1c14a108a4b1816369610a8ec11ba2072c96f873d0e7e043470e80b7091602aa605c55314c314dc9e74a4ba84228ae00f8705042d28362ef944493f700a40c48bea921b1cac73b4469821a11a2364cecb2391007e0d3825d003e0ddc3648a0d284227ec49484131172014c32d920f0de64e5448649fb803e0ddc3648a0d13f6176432d87051cce41fca11891b02920ddc1eb80ab287a483a506c8b91252014c2ec865b1446094c39482690c651b2600f83770d924f3c4fdc3bb0e0a3b0437c920e91930e241c38a288d93007c5f7942104ba1c149e7852b119246748d283ff0eae08542e585370b1e1d745288b6d17962e849c784e1090247b43cd86c9109523269e7801f17de508446449e78eae2fba464c75714a2085429b875d1191241e1c18a4a91932db45e59473174213848df883d1092481c8f648a7870e28aa3cdd3f714c11d4e11391f08c6b0e1c518420f860e4992094c5a5235d007ea10825d0e0a4f3c295801f28d624a445c865b07fe08e4094841f234a1b4c4838fe5041e382494f85cb0ad6071408093c9010626ba094c01f0cb61c149e7852b28d604a41dd8ec10e7e232405581afa45e1b4a094c01f117224a49e7854323f9007e38293cf0a56097400f8129233a4694209890702f218d44f381ae8253007c38293cf284204a41dd8ec10e7e23243a941298e0a4f3c2958129035f06bc5ec8a15150e2d6c172823d0f3650ca0d7c763284e06ba094d3cf04ba229c4fd83bb025208546e849fba79e007c382852b13cf1d5c4fd928f27921d745e58b1f0ba61a6ca1993650cf9229ea3a88a7279e007c382873f1d820eec8c08da50a561d5c4f3928f279226bc3ae8bcb163e2e842e982ff22e1229ea3a93cf003e2324382852b28421d5ca3883bb0ea71c142958a0d28de1b42295c741076e)))) (q (q (ReplayFast.packedGroup 6 0xabc6bd80690f061e24944883b20a637946f38d53012e12442e184dca0a712d401280170e0a1c1c44c84d70922025c2178d39093237626bdcd7b0522358a817c01d0dd61ba48d581f703e603fa10dc6eb0dd2086c0f481e701fd403e6ba8d2d1ac635dc25980370186125403f8fafa5aa135a6f0c495034a378210dc54d04353c1e0178d629de305641b84edb8e061c241c98a231ca524864908453088e39b2490c4451242245ca85844d08b23462490c6cd088a1d1c38286eb0e921c1c38482ef1db6109c254868912420fd426380b9085a0064156946512dd3b6e73184591a2a53fc0b78dfd051e391a76cc7470e0a1c1c213805309520fd4216462f8e421abc3174ed796a24fb4762c00f08793a7e74f90d721fa09dc78e4e9f9d3e0a1413c8ef09d3f43041488efa97f32fe486382991dd92fe6146828f1e0d2cf61bb902f209d2a5625a945a95174aac9f4942a948f1f5c452d089050a3b623ebc29104f23b6a3ccc3c707962a523c6c0fb032516de1e58a8a89972b5c59c83c317250a7659e8adf07862e8a111ca470eba28a201fc54f007e042e0858b6f0ed22fe2085c75d0eb62d8a01fc6d30216549401f829d089a088a14ec03f089a0a7401f844f1d890a76366810b0d6213a439e81f70a4a1e3405c422389d21b3435886d3007e042c962844f1dd21c0c1118f271a9e07e417780d51a0e403c74c833f0e4a1cec2db805300a238e47598427092237aa111c6cd0d5e00fc227810b04460d1c1a18f0709963c72111c4e90d9a1ac436986af007e4b142278ee903aa033425982230e761c94391829d03e63b5c03980e924c60b541388f06853b153c2dc42238da61b34357803f0e6e0ddc27486b102164b142278ee903aa0334259805d05b61c0c2658f0705aa088c76b81f3201e02e46a480d51d3216dc038805124ea3acc92c813284470b5402e8073112649d421b85150a324a9c133821f04461f5c14e417b81d21e3c3c5879124b2054c3e68b1324c205ea3c6d4090b721714a938cfa821700fc0858231889a113c74f410b8da61b3401f86b109d203640b7806f0da603643668041258a46ac6a781f703e611342239057227a454c7d790b30f32421201fc6cd0d5e1ac436984e90f1a00fc79b88a5258a153c2a4853d046216e488681f703f207cc82d810b210d403e2a0852f0b7116de39e85b71c72176ca30832d29ce1d342e292b88b6f109c21683f5234a3fbc2db44cb8e7a1c0c11885092969042e06481d122ae42e4074807305aa0d1c085879724c63ecc92c84cb0342531a085c2bd245900fe3c686cd0d621b4c5658e3901b200fc8419160807f439401f81590a9e14f40b7816520b616e439d9145201e07e437987250636455c19c810b0686101450e478d8d9a1ac436984e9258a1e3406c80b91a9e07dc0f99525122e414aa92c0d92107011c0375053a10605bc229913722a23eb48298799215d420e22990829057153c29e85b08f1b13a436686b10da64b1435784591dca114c794878d0a9e03342d8852f04623c04a9284b10d123cca3c6c73d0da61b3435886af09d24b14772882b19f61e34a93c6cd0d621b4c27485410b5235248d580d52a4e120434293beaa4f46942138e3923720ecca30478d8e7a1b4c36686b10d5e13a49628ee5105633ec381878d0ad607cc6a491ab0b720354391852f09521cec21385db29ce51823c6c6890f194efe83f84268f1b1cf43c680af277d20ae06686790a1a17142af82311e663c0425895250aaa15fc2be8561084e3b4c71c81d300a6297c95d84291d260e541f681a108ea20ac0bf55258b6e16c477181f703e6144c7918ec311263b4a2afc49d0abe52ca118c73d241238e4118826f27570064013842c84631c0c392873b04da08c400c8d2689d3153c9d5425b89d2096a8f0c38b1cbd146e2ca851a8ab311b48f08558aa471bcc37e862ca64f18e422888a49f834c9c7e04fcf9ee6417c0d18fce9f87068c7ba4f6f9ede3f0aa90c5d90e4218cc905917e9e631bcc798551f8b7254762bc8574aa37068410255198a1e10b2448d273087d1db6448876d26c1545e3a584170cd212b43058a5f0da53abe2c3841f1d5e396aa8ac3b5053e2fae014819117d520162128804aa27035404b54e995c64acc02794e8aa231d5c644550f880e4c52a85d50b1a494b063658676856f0adc96085f8aa1b113c6ff550b889e39b2a84c379157d541e3ab8ba2aa0b1c0ca81950514ff0e1c53f55058e061c2452c8389145d540e3818a60a34736646cb80c91b9d29962b591a2939b299411f89cc9a1f014c687842c9403090411e8a00aa031b7418e54ff8e121c1402294fd8452096290fc5cf243e17caa7dc1d9086553e691c880ea9ef03249ca49b58e0a1c0c38389c1136a268c4ca877f131553d638187070e122fa45228105130153ce05b91aaa9e3132431654bb841a02e40f994baa9df1c0c9e754ed8eba3252a75d4d30d9953a615082a304ad496e38e925aa9cf1814303832700a609243808b2d09f200a2a72c38d2365538e87e9047068e44caa70c707077a3652a6fc24106f60bf49a354dd8c6e4df41ae8700a9b70fec2b3848ea9b34ffc01454d780920272a6ac30b066947f68fe8028a9a7132496254d1899213146eb546583e65192a67c42f0a7e10aaa66c05700b2017476154cb896612dc87342078b82) (q (ReplayFast.packedGroup 6 0xabc69c8d5319ea33b46f7816719e1354e15e816f1a73005437186eb0e061c24157837114463c1c6a28d911bde05946b74ca99a9e381a490c0e124c5005615e801481db113c6cc4015802a032449080ed006201a43c0924d0e061c246548393067e059c696816d1a7204cc0ad8d3099530054076828d1a893216981814f06e10056064892101da00c40348783251202441578fc7111e368c2488495002a0a34642401592420abc44780c901da00c403487832512368c7e3878100ae0244654816712420abc447819d01923f1c24a849101da00c403487832512368c04887470e0a1c1c38486e91ae635dc21383f5002a1a243668663260609dc6b34ca9833a124403887470e0e1c2437481a502da378469a8dd926d24b2c1fa8de51baa005425a81e50d120f1416c8dec990b06743a387050e0e1c243748e471c96109c1fa80150d1211743664921888a03b41578455089e3534382870704ee0a3449094991cc2392419f842706ae059c0b684911b3235d46f58ddc92431c0c3848e150726059c0ad816d067e359c6c58def1b9903b615c80ec911b4adc44541b1817a3f1a00ac48919a6123405b8015032615c2076c2bd1a7a00b4a8680bd00d21e2441d82af111e06747e3849101da1c1438382ef0d82125424c8e031bfa0fd42178dff00a212cc6b184db034616f49cc8dae835b012409640ed81da031405e8dc9128634e2076c0ed035a06c4163950c836354342228ed9190906b60768091055e0af415c87070e1237246fe8d3d111e06740d28d630307014409640ed857a03b415c8d3c827b124ca4640ed855e11540198da3287a1e3a048c13d02ce06b401186e30dd604f407687090e06060c511837104da183419f80ef01221c1484686c1051a06c226ec54d279d06c638287071b0e36bc6ff8b130966113c6e787b31bfa20ec6548aa0835b032404841838122032409e80ed1b2202443848705211a37e40c1801d1a9205846e984af01be009400b87030e0e1b040d8842d1c8e4e5422a87810f12493441d888d09b6144c2de8552830702dc09e80ed1b221c24382908d1bf2024400e8023030607e49648e4f035a374a10dc33f04d506b60628a951c91060e37186eb06de09ac10d413d835a1bac374813d01fe1c24381809100ca079c0b8839303e61d1c38385cb282e008c0d686eb0dd204f407f81f10dc61c24381809100ca079c0b8839306ea09b40f987490e8e060c17786c1088a198c26e41ad81221c24382908d00461c0c0d6813f02b6288c1358df9043709dc70a41ad81be1c24382908d012200746a480c9095e009400b87070d8206b46b18d87005e086c22280691bfe1e043c4924d107606cc26b8e07092213142178e03092637f210dc4af0e0a1b8c38187070dd210b46fe8455272a1e2441d84d709b6124c2de8e030aa6131429441ad8dd2037c3828091003a352406484af004a005c01186e30e061c1c17786c1006206c421681ad124240bc03487890a5220ec97b8552835b12bc38287030d9619cc10d81ad0f0252dc9ca8c85889e39820d6c7030e0a19cc257924d104a321430686e70dc61b040d6833f24ba029c35687571aa6113c9fc4d538e0a1c0c3848c0104822912642c60d1cca373c737421b8c1a468a0d8c091006212bc03280df004a005c01187050e0e1b0422280690f021e24926883b09ae124421784650d96198c13681b11b4e36646c58617234506c613b8e1f1c3606cc2498e27098a388a048c01705de0244037846305de024400e86e70dc61b340d886b3017218cc011826b027a1b8c37586e902de05941b781f101fd06c604880230dc61bac13681b1190a3b6a0d8c1b1004609b404886e30dd6086c642c13f02de0dc210dc7030e120e4c5118e490c2638520d8c02304da02443848705211a1b8c3758703036205bc0ac8df906e2288a0d8c02304da0bbc048801700de1c1437186eb0e061c2422f816f02b214ec0b28371205e288c7238e4f1b2239242f885171909024600b80250e0a1c1c048842d08ba1c1c38280911542124400b8025085a36dc6a982ef1e0e04fc67a833f01be007436086cd29a6348425a81e324ba1ecc41d84d7018633b40498161043502466db8d5305de3c1c09f8cf5067e037c00e82af1a2a024436694d31a42078c92e87ab2512368c6bd40919a2a3c1c09f80230dc61bac3658d29096e06c4331826d012106c6783813f19ea0cfc06f87050e0619cc3068d1907de10fc40c881d251246d46d18b13036633b467c8d210362171c9cc4db7802e009438287071b6d354e00b8705004a1c1c6a98db7888a10b468a84471a31354e67e80cd1e0e0cfc17780df0d82354c07680ef021a33d467c81db24ba1ecc41d90531b6e3482783c7030e120e4c7834db7821a36dc07680cd003a1b8c37587030e12135c25780b903f2059c1b78f07944634326dbc025002e1c143838491085e025c68a849919d9354e67e80cd0e0a0bbc00b8025003a1c1c3608d53205e1b2c69484b71b6e20cc26b8491085e345424984991a3a33b426294bb012d36de67882af2512379c6bdc2bd19d9354e6788cfd019a1d1c2e58d211132170441a883724b21f34381870914da076406f8205033e354c6db80f51b2206cc7244d538e121c0c1c9833f027e04cc0b78cf489bb1c24382908d09ba00c478344dd81921c24382908d002e) (ReplayFast.packedGroup 6 0x111c02e84b100ea20d493a813d19f21b1c7aa47e580ba12c403a80cd19fa111c7a680471b623d1c67c8d29078a1f1c3f28ced02de134c7a483e905da09ec14382af1e8a3d0c30183e499fb033402e84b100ea34747a38cf919fa34a493a4d2b876e3742694c1d519a934766d88f4d01b203341f984b11a3a10fc9398835261204f268ec0d90c1a118c0b787a900de3d247a1801904ea09b47a24cfd89620fcc939843f0c1a33f4688cf4302de3d24904827b1e8933f60b782871e9133de05886bc926b01d42268f55088e3d346d88f4719f224d47a080cd096601740ec83c519ed33e616782d31e8a52c47ab4cf7926a3d042e081d9088e3d342268f551b623d1c06687c719db05bc7a483e9041133560ac8f3c995310fc3098f54969f18349814137867e04da5a3c227284d2d0e06786c709b524d6227882582d63a0a2b2c565042d16fe5588f45019e2094418888924e6130422784db0b7e183490445bf889e1304445930f088216fc7a88597126a3d4a58bd38d00dd158e17c82f10dfe0ae415d833b162a158c7a18f4504ee09d454c8e82962b0a844b7880b898a536a2b1c2f9260608bc7f28f57096e490c33c860d05e20aec36083fb1a5e34b47a7874d0ac6202c05b8487092212747a683ef088e10fc40f927310c620d435480a109ad202e17c930324863d3c02e822f1fca1bec3a78f57096e19e430680630dfe0bc415c82bb06761b0405c83d9168653447a58f3f1ea60b6403981dd0eaa1aa45f7880b1e921e8486680c91e8205a47414ac5867e389479f4ab184fa3a0c557c27b153305bc7a44a978d121afa49ac4b3126a22244129273106210fc12f83ed07de124454c8f4c926b0b4c36280cf09661aa433c8aaf087e49cc41a84db0b7a24d479f81dd03b63d2c54b8f3c955f07441f691ad0ad63cfc0ee81db1e963cf41b183da95331f9c7aa94b30ad63cfc6d481dd03b63d0c7a58f3d152e09cc7a24a9786c652622dfc00b05a61b1406784b300ba1e84456883b1016136c2df86a913c3183445bc6170fd74c0c7a245bf89220fcc7a883ed0cf2334c2df8f528fcf0b4c36280cf096601742268297052a09fc1458e831e923d147a1816924923d047a581d70fce49541f6800b07e61e8445b88ad1ea2202c2e084911b7e3d4c33c8cd28fcf1f9c3f5827f1e8a1b1406782d305da0abc40f88631b7e19e46d647eb852e0a5413f828b1d063d247a28f4302d249247a083e31e951f9e307844d05a61b1406784b30fce1f943f59273104a20ec92a84411b7e1ab412f84db07da0fcc2ca867909223d446698f5293bb113c4eac1591d05187e311861e810f0ef404381ce93a733547e249b795622d3c1e18afe936b2bdc5e283c3168d251e4a38aaf079e2c5a4a3c3cb078e2a5a48ecab107960f1c54c47a38f4627544ee83cf13e51e8e4e989db0786278218dc9f71c8908ce55683cf162902465c88977020a28f2030c4e50ab1015624c84931ea100ee0138233288a10ba00ac01500aa018467e816d00c20054686805519fa3c1c37186eb05de05840aa837106de33d403181eb1a92541468c85170076348468084c90122482201dcd0d19e20c6c01d851319ea038402c80630e061c1c28b8d210b8e4e0426294f30aa6067468e8663020e01d41f9826d0f4608743b540918e061c1ca8286cd0a26346433185170aa6171c690406180aa1c0c38480610726288c048406182de0154030809182d6374a030c33f02ca015404886e30dd605ac0ac8d8306e20dbc6948dc900c2245c231828f1bd101866e48d5f0e8e1d240e792cb1b5634d45898cf71a55015600a8055067e3c1c0b287090e06015419f8a23072635bc15782bd1a8a005478386c100c205646c840619bce1e5441d878f24b2069401a80bf0e121c0c51183930e0e0754a0e8db50a2616f42a9845f088a392472384b31aa9015600a82af1a22015467a806119e237bc6bd40618dc61bac688801500aa3c1c0b3836f00c20af49818269123a013c6f1491d80c2005402a8f07260609a467680cd1a2233d403181fd055e340401b8ac50d9a198c65481f91a921314a688d1d248612541d6807f19f20684597405582ca0184a4c80611a5205bc688806303fa02443a387050dc61bac3a487030e121ba417782af0d820dbc02a80190082011c1368d53039e12b49658ac50d9a18e42318ca90b1e07e46a484c529a215d469c8d35136a1d5c5f78947123a26da69ccd73088e403a654c7470e061c1c37485cb282d2b163598fe507a6352202ac16f03fa01bc2a6845f08c614ec3668ca91a9e0154562828f0b82393a562c7050e061c245368d911c92391c72785171589015638187091ca601545364ca98e061c246fc8a6d0b8232a2694c04506d934460308015055e0564783815b029e0d8c6868cf11a220f7c0eb8d291a02250c1b68ced0056240a694c7030e120c6c4f38a3c86db1c14384822704b1018600a80611a0a1b8c37587030e1205bc70a8ef1144501860fe80150e8e1c1437386e30dd61c0c1778d3900c235dc7838141028635240ad8d0d06da34a42a685cb29e6353c31b86729a5312bc02d87470e061c1c38486c10aa629b42228d19019a170469094f3098a353c331845d094a34746948d1500ea124c16b8617115a07fc5bd4d7782b234e26bac75b17dd354e6a68d991bde35d269cc2bd002a))) (q (ReplayFast.packedGroup 6 0xb547a580a5075a3cfc1ca80a901be155c9b087bd0d46087e23a83f31e9d02967a280b305aa0f647a540a39e8a0b547a580b307b20b5c7ab84c71ea23d3c1f984c91ea60b3c7a382d51e9602a405280a301be0e541d68f3f0aae4d843dc87bd24e61a8c23a8dbb0cf23d343258f43043e004c0188e831b6224d46544d7383b235ca694c1e11a5236fc3c09239249a49740078f4f169e222a6dfc1391b5701a42278f4e9a5307840028003006249747a187b324124bf43068d0b91163d3a66ac4b705b249d254cc28d1e8527867a78a990c1e278254ccf4f07de12cc222843f24e620d444c86c313c3118c7aa4893816613146a988931eae3d3c7a68e8313c212cc45bc1391b9d224e2628f4f1e9a02cc6a984650d9602cc2628d531d0612cc09c8d230c1a373a412c3e329511af6306816b1e821f947a8805f0d7a209445b8f56904b1a249c346bd898a02cc05c43a1a7da10f2059c0b31e9d07a63b38898828b20ec26a4139819203340a240b382723d1402d81d1016e12cc0598f3d03ea07bc0fb81e91e963cfc7a98f4105aa01cc066927524e62094741844f1ae61b041d088931eae1af421f828507de3d5422e8f4c91272094741844f02723d1402d80b31e7a07a47a080cd096607bc79f807303a207d47a582d524ea1e149398617111b01a4002843e874304e47a280b31e7a07d47a582d503a207bc79f807303d23d0406681f71ea6016c4128e83089e35cc36084b324ea49cc1d08617111a3d5a1d0c43f04ee0a0414283ef1e863d247aa83a11e9922360598f3d03d23d0406681ef1e7e01cc0e881391e8a016c0fa8f4b05aa07dc7a988251d06113c6b986c1016e1af630686bc904b02cc66a41eb888e350a059c4b302723d140e881eb1e82033405985171ea607e40f98f4b1e7e49b416a83471c0502ce0f58f41019a12cc4128f4b03e23cfc9c780b303d63d044128f4b03f23d4c2e084b3019a328474181391e8a02dc16b82cf1eae3d1c446844508be11047a69273106a135426d80550d823a1a446c1eb1e8212cc0668ca11d0604e47a28acb02de3d0c13a8f48816720947a581eb1e8212cc0668ca11d0604e47a280af0166183430986171eaa3d5c3f28dbf1ea120960f58f41096603346508e8302723d1405782d51a16184c7aa87a91e8636ac54c41eb896604e47a2816b03ce07b40f58e831e7e3d4c7a580c90a2e224a147d2f9055905164128f408273051479e8159027105160a2828f027105161358019015e04e40378227028a3d0a147c28f0c1a22343128f571e9e02bc2308f4d067e05ac7a084c107de03342238ded087e3d2c40e81f103f246d49368cf31ea52236134812f1eaa351c7a3829515310a3e057920904da3d0c00c806f028b118c7aa828f153104e6981888d1eaa3a0c30686250c4e3d5c7a784c102723cf40f48f41018a373c7a69499016634bc69682691a520d840a28d1d1e8504e6741949902723d4c0fc81ed1bc63d0209ccf4f0a2e074419f8139236a2d2a446ce8305220a6414b8f431e923d1c90583571e7a22347a082b923a5388e8db81389c37145c2204de589823d3a6f1cde31bc9381e22794b69bcb22347aa8e83018a3d2c6f28f4305123d1c7038f571bda3d3a703c0af25f537b60e882d9098237b428b8f5303e63cfc9368e0380e6498a6f6d3ed11aa37a60058b4f088537964468f551d060314113920b24123d3c30686251eae13046e78f4d00a6180ca13488d9d0603141488f432416482419f860d1e9e114454a8f5303e63cfc58987b3236a4bf43c3888c9bc70cfca4c4a95818a2a526f0cf3d0a2e3d4c13492909bbb07d40a34dd986a20a647a44dd5a4ba07540b68f409a8f3cf40b58f411b0e036419f806304da18343948dd500de11140b78d471e9a3d3c1f784b3087e20748da8b130272497479f851701be3d4c01481f30bc653c46a94dd59eaa05bc0228da69b9b0ee48f44dc980c60d843808b2d01f213b427d43f189620fc42394dbf898e353c05c8f5303e2145c79f807327b60b3ca608f469b6f0a3c13a82871eaa3d147a3846301b22c5c037801904da36be30681579b623d341f7833f096603640b58f4103aa017c3f284471ea210fc40e91b50272497428b926d02ae0bc47a981f3098a35226d5c16b1e82075402e8343096609d47a2828f050e3d547a384631b6203640378f4d00320fbc223826d0c1a189421f8f57103a4bf416c91b5219a001c92e4da79e860a3c7a44d918d8e04f249cc3f11271362e06b84609a17078402c8347001249d494e92a7001a099a004c0070012342a6bec6c51af9361e0ea81d71e7a0d8c7a54d7b867e341a6bbcd2f1a5a008c07d8d770e025094393826e9aef008c314826c9ae712d49094d6f83f21a24a8f85ba9abf19e41564d558c1a184c35e86cb1ea9354e02f80d901710f4603980a300023cfc1e892a1072a06740c94d45817602b4a5b806905023d0c0158f45044e51525a3c06501b60ddc0b88d39028602ec6a28f4f261e113c14c92fd1eaa1e24a5b806905023d0c0158f450c062d1a6a2c0db1e8202ec05880af1e9a4a1c9ca84550f021e24406883b1b7613542aa85bd0b8216cc7a9456583ae0b441e2422f86c60d841b48d2f1a5a08bc344922327160a9c2b282ac9a7312cc7a74d35a6d23cfa694c28d04ee3d241ab8f449a3b2cb49334cfd819e) (q (ReplayFast.packedGroup 6 0x4b82004cf4f096600247a9813901fe3d3c0088f3d0142037c05981371e8e00747a081d519423a0c6a984c51ea201d45a8401d80123d4c00e81371e8e028c7a2816b258a3a0c98c813b84ee0ae47a14137814604c65588f4481ff04e47a780111e7a144c0518f4500123d4c07f8f3f01be04dc0ea81311e8205ac2e385271d0612747ab8f510c2e0fcc445881d236a0a046ea8f48826f04dc19f813b07823d2a09bc513026d04ee0088f3d0a26028c7a28347026f004479e80a101be498c0048f5301fe3cfc00e80b300ea3d44262856b281202e2051c0091ea603fc79f80fd01f6004479e80a101be007401180b31a5e34b409c80a3026e3d5c5158369099209bc05c833f253a07847a58d770d0e502209bc0a31e9e004479e80df00461ad4741844f02ae1834220881d236a04dc13540a3827203fc79f80fd01f6004479e80a101be008c6978d2d01463a0c0b58f4103aa1ad47ab8a2b06d204ec13746b581fe3cfc07e8f4f0022009400b801d004634bc696826b04da504c3108f551a8e1f9c7a340a380223cf428980091ea604e407f8f3f0142037c01180b301461dd40ea81e11e823d2c2e385b10d0f06441ec45278992486224ec4c514c9028e7a7844f00123d4c07f8f3f004a02cc03a80011ea201a4262856b090e1e242d98491107616f426a40099e9e037c0088f3d014633cc3d992fd00123d140f18517014204e46f4929c814700240518f448013004479e8009068e149c7a540099e9e12747ab861700223cf40f185170142037c09c80092539149e07f8ac4893b004479e81e31e9e145c05080df02722d441b4c0ff1e7e0094011836888df1a24156436980ea3d442638689055a064424740ff81fe3d140088f3d03b601cc7a780a101be04e4259944924c63d4c19f836881ff008c07f826c82770cfc93140ff827203fc7aa862501463d3c7ab84c100223cf403981db01be028493140ff9e9e12cc00881730c7203fc09c86291e7a076c0398f4f00b2028406f8025002e007401180b31a5e34b43ce91b5014633cc09d8f530a2613242dd84f9282609aa07fd1c92a4618b437d80fe878302cc1ed4369868e4a447a5421b8b7a16e2051c0230435004600e80b3014602e40088f4b06d23d145588f471aa63a0c1408f4906a6341a051c1390145087e3ac85a081470da47a280f51e7e028c0e98f4102d60606741828102b63d22051c4af016200447a583691e8a016c07a8f3f00e602846978d2d0f3a1e7c93a87a10f76218c93986a301463d5c10f8f4f0c2e0f041f78f4d15623d1c0c0867926121aa20c0c0df004a008c1568395073e06042aa848d093a1d321e0c88b13a9087e07a8f3f00e6028425783691e8a016c3ce87bb0f421a8c0518f5724ea49cc7a88f4f0c2e0fcc4ee843e814712bc06f80230992131c7a78f531ea2155c9b083f3014500461b48f4500b603d479f807301ee028401183c103ba004409c821f095e132426387a11e9e3d4c7a886a30aae0fcc35a8474843f00441b48f4501f203dc6978d2d043e187c7aa827f816609fc1428f471aa63a0a10fc01101ea0f0407b8023043e3d44344846e843f004410f8f4f027203d479f8073014207741b48f4500b603dc07c8d390f421a8c1f986bf016634bc696867908ea155429386870e01149e29385ba843f004409c80f51e7e01cc05081dd06d23d1402d802501ee03e469c87a10d460f040118f530faa3d442ab846f0cf2087a3eac6890d77123c244857d0ae1004609c80108d6b19e4237401180223d5a27ac6171e9d00461b48f4500b603d479f8073014207746f2927524e61e7c3ea8f4f0c2e056c7a4834104ce09d4558828100223d0c7a38e83087e1114565446f855a4dfc1534369827e11ba051c475072a357a050c023014609ac0508f571e9e0da405180a901be02cc6978d2d067e0c4c27a860d0c4a18a435a8a2b1eaa509407c84f91e7a16ec7a98cf30f664bf42268e1a89eb028c0abc02304d902861b480a300461a3c0508dd704d90286051802304d60da434582d31e8e0b647a5868f1e9e028c05480a70142037c011833f06c60d9479e826d0c1a18b427a81571d0513d66e7925d1e9a46d475087871c0e3d0a1b4c0a3004609ac7a78025003a005c05183691eae490c18a82d91e960eb41b180ff09f20e7c1698f471b5a0ae419d84f51ea2123c58a8b5489eb009400e801701460da47ab9243062a0b647a583ad06c603fc27a84f91e7a0cfc79f839f01be34bc69686bb1ea616c4639c5c50e991aee2ab85171be61a7c63943698146037c01186bb0992131c7a78f531ea232a4137833f1b7e0da479e851719e646dca3843698046028c654826f1a5e34b407a80f906d20d8ca194dbf889e24d47414ca98d763d3c2638f5107e613247a980a30152037c0128017003a34bc696860d0c4a3d54226843f10321edc9358395062a4d8451580fd1e7d1aee01182ad003a028c0128017004634bc69683150d7609b4515c62914551aee012839501be02cc07c84f901fa13d479e848f1e7e3d4435f860d1e9e1db42dd8f52814b4dfc6d640a3803a008c0598f4505ae0b3c7ab8f47014602941538d490d7502967a282d51e9602941d68025003a005c18a80a305ae3d5c01180b31a5e34b43438ca91ea636fc27a8e590a4e03fa6dfcd6f09f216ea654cf4505ae3d5c3448f510cf2) (ReplayFast.packedGroup 6 0x4f3a09dc1f90b7104e61518028826f470c1534131876e1d043838d94816712d40f283c4815b032c2934005896a030c24a855702fa1ef43dd86a30f2211c4002807c815307c46c440a3819a3582043c04d28a90076062945a80130eb4965923f033615fc0434003800604c405881571d0600247a282cf05ae09fc13b8f471eae3d547a186cb05720bca004c00302ae3a0c0048f4b05b23d5ca4c80a3026e3d22004c0030152055c74180b306a2002454c8f48800734e400140098262089c1368729015a055c74180091a5e34b41ae801c800704c405681571d0600246978d2d0272000c7a280b306a20d741b28f49051a3d0c113801d845e00747a640b381663cf409880bb02ae3a0c135827124163d0c1448f4701b63d047a78de11941001e1849486800704e40598f3d026202ec05881571d06015c13e827f04ee3d1c7aa8f4301b63d040ea8007078a49d43c0927302760014001926304ca342a003c0b31e7a04c406d8f4103aa01cc5628006827704c405d81571b563a0a09cc0b31e7a04c405d81571d06015c7a581e102763d1c0c08f45068e0a1413b8f5502723d0a09dc13b02ae3a0c144827d06a63d0c1138f4486a7055c741827d04d63d120c0d49902773d2c09d81811e890be62e3849c845f089c68e418182ae3a0c0598f3d067e34a209dc33f01663cf47a581e1026202ec0ab8e8300ae09dc142827d1e863d547a38139800e0f149318781000636aa003c13101663cf405d81571d06001c92e8ea1236a3d343c39394816704ec7a28139247202cc28981571d064c0c3068f4f1a724a0209cc0b31a5e34b409d8f4526061c9c29091f304d604c409c80db1e8202cc2928f530b8204ec7a287c701760d8c1ab8d871e963d241ef82088277055c0c0413982ae04c40aa80dc8167055c74180090166051c09c8f4702763d141ab82931e9104ee09c8ab11e8d04e600480b3028e055c74181391e960d8c1a98f4505023d2209cc1311e9e34e405881391e8a04ec30b8d551ead04ee09880bb02ae3a0c13b8f431b9e0a147a68ea11ea904e609880db1e82075c7a781571d06113c00480b3028e34e419f80bb00ae0d5c9818f490c1a0f7c6e78b471e9a3d446a2822f0f021e147ab880907a23352098c139027604c2101c561032904ee09c81571d0604ec14b8f54827704e40ab8e83016634bc6968f4f09664c0c30686250c4e18847ab82d30d8a0a241498f431e9216fc924920b06ae1ab43548f4b069e3cf433c87550e0207847a987af1ea213142b38ada82733d1c09c80b3264a3d140ab8e8304ee4e847a141399e9e0d641018f551a5e34b4257844326324bec17c8f570d8204ec7a288db2606526431386630cb61d3c09c8f51098a3d4c2b194dd0e023d2c1a783070eaa2fbc7a4413982ae3a0c2278139261e49cc41a813d09ae3d34248850d084d04ee0ab813b1d05110e98c8d2f1a5a0aec3a6435984063d5497d8f57169e13d47a24203840618343f582030c263d3a101c1571d06080c03182851e89080e0ab8e83001202cc6978d2d050a0a4414c8f451e863d24992920b044e0d64257834f027234747a68dcf1e9d055e059805f08863d5c343862b02ae3d1c17c86b30171055e31586870c1a3d3c2218f5704063d5402f80b30966113405c84c702ae3d4441a83f3112118ae343860d1e9e110c7ab82031eaa05ac7a0805f001234bc69680d91e8e12cc22686b51e8a18ac14582951e863d24022920b044e0d3c6c38029145634741f683fb1e9a10fc7a8927319f91ad610186b51ea91a1e1018f5526063d1434386b5816209fa343cf4f04063d549818f450c26110c7ab816b1e82017c05986870d6a3d1c1b480b91ea212cc22684c907e63d4c21f918d11311ad65578f448d0f080c7aa86c105f21b1c7a3444384063d54221860f1e9d149e169927488873d3c1018f550fce3d1c221816f1596369a221cf4f04063d543f38f47089a1b0c09c816b1e82117c7a683c113c249cc7a98835112604f47a842039e9e080c7ab816b1e821f947a884c702b23cf400480b30886144c28b8f530a4e01cc79f93690ad616cc695819a8a4f149c7a38cf902b23cf402c816b1e82075409c84b3078a1f1c22185171ea6144c1018f570fca3d4426380b3043633b2221c16b1e82056479e81390a4e3d1c67c84b303aa4fb434388c711aa003c19f84430c1a05bc1388f49068a3d12343c5271e8e33e40ac8f3d096605ac7a081d502724fb4003800b026a110c92c87cb0d7a3d4c2e08cec8407149c7a38f4f040604c2293c6871eae149c0b78acb1e923d0c7a781591b6e3cf2343c16b1e8202cc1b48f4f0fca3d42293cdb11e9a05ac7a08f4f13c21f947a988931ea10da62638d52840705ac7a087e51ea205640b78f3d1e92080c93983691e8e149c7a683c10c1a0a1c688452780be00240239455044e0a1c7a143c18966111c60f436988c62b2c6db8f428407056479e846302d63d043f28f510166080c7a38d5301b22c5c6d7925284071f2c0b58f4102b23cf40ea816f1e9212cc02e813900120b4c1f48ced24ea080c2e08073033a34d47a9415782d63d0425984c709923d447a987e5126a17045a18f54826f0a641468f551e8603fe312920881470cfc1ab83511e7a34a47a540a18bb6182200ec26b1e9e09b4306801d1eae12dc45b401d8c4a37647aa401183b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f247fc7a9055e029c79d891702b205940b790271ec63efc8248035034a0fa447f43a183c6145c7118e1a80173b5c00583a09ee301c403a8f70973b01cc5ce43fb8e020fec7a945678ace13144165089a2c612647da50878d1a490a80cc3e920312f5e4e489a30b362672509ca1305ca2f5a356c4b705a61b14356508597422f642cd8bac94230b941758a109ce71c4473950738962125426a9053a5aa01fa486c90d23f92aa6554837f07022e82554cadd07122aa23d4d209044e117c3d48f5f008a05940b79053060e09aa833c72920c91ea603687a8a0cb0c1c1c5836e970b13945c2505b8e7e1c0427bc4f909ee00a27afc04504b21764a4f420f87f6083a558d339156212647af5053a67e414a82bcdef1fed41561f1924ea06725141c189768edb40cc88b907322321db488d4a83a4de2a0a483c90716fd178e39482271d7218b41f282590bc60ee46945053844e0f9412c905187720cda817cbd50eb22f62814c4c90b75407e25b86c509b540660748820a02f0fa44105013834a48ca17bc0db05ed403e28591a69f8f3b540c186089f8b21bc41188790bee116c13b861c9f33086406e4f579eae076c0ea81e120c93d5e7ab81d303ba407a7abd0172025140626385009b23033c2298d909eab07ac595ce011b45258e0398b2a875707c41d5878c92972aec576843715b125264a4894b12c53d162e782411e8930a63838c28868b0d148284f5380be010ca6c49d1847e27427a8d14f28ee43f26bec4b71af93d3e2068de29a570c1c8f487010a16349a349c6931a5535a67128d6928e13d362c186d3095203544584f078cd23c1c7f3934c9e9707cc26291fb004a05e2458c4a91162129242bc4e502ee215a7a4c8b90cb60b143694f47877a22127a2c6410bed3d0e1c193d6873305dc1cc4f4187323cfe9868e449e7b14dc9ec4b298b6e2ca279dc0d707c1197e32f917e92631d743b189309e570e2417589c49e0f3c1c3024f0f804a006c0964f079c7e093c30546558caa25d276ccab90eae2ada4a4c94912973b644a5897893ef1d5c4fb494b879e252a77bc5371deb14f49e7439d8ffe0e72778c9f719d53b6e82390290be241021ccc3c307313b661e383c312b53a863ad8b809d3f1bf46764e87a2261b1489a456385fe158a4dac40106ad251e4a389b4851f1bcc375828e9d0703dc6ee428f8df21bfc1474e7d95b615d2739c7130e1a2b7a732c5430a924f3a726c7190e3e2c22725d2d717a104864c18cb28223044409080289b7f074c6df461b8e2a186a70dc4bf1c35096e383825a9c8b0dfc8334e3b817e528a12fc4b704bd379613e8de49c4b12e49ee43f189260fc20f5c4b303d5381e02283e48c5f19843174e03817a52926f9c19f28dd1b2639786c883df07bc90a4ded898a519a4fdc3b713f537a6189919094d30c645344de585b64b726f1c57d2885378639f935e8d931c343644dd9852a3e626ebc0d31c191df6069877c87bf15ac1ef4dd5809e47926dfc0bf2a3536de2989188840701341fa849f085506ee0f980ef0376080a6d7c56b235936ae34491ba9b4f1bc47874d2f8b9e18f46974d958ca61c7c21b85cf04ca18726c4c26d2412361e2ef86069a5f34bc8df4d77a5fa0f026b0c4372399357e6978a269aab173c92d4d47880e34bc2b64d458e0e477269cc6690da534d62c185ca9a5f4c1c4214d2d8e2e4732672c64704ca443251cc64312fd26ae4d58387071228e2349c69319be1a6c67246938d261a5466d4d2b99c633ac3488ce8895715f423e8413095534a61c59489023e47a230dc5d30d36186a688cb93020a25e2685c4171ce133f6a7586d299f30144a8c4cf38cce181a676c8cb06e1278e98989e299530e346b2485788da215c33d4ca182ee0e622d5c3070b55325e181889498e347a46b2811f07c92fe625984d68fcb090c43587ef2a0217d23ecc7e50fb12e5622f8426831b2e540fc8bf907b2063426485bb0a6e3b8a60fc4b3194130360ea820497f34f7c0e54b958afe16147714b518dfa0c4c1888e3a969f0bfc5ca413781424d4c11482c1026d2d1e3128270962f105c3054b158c7a489227ac4c509e92b6e0c9819903e615ba562c4951e552ac699c9054955f008c0138c59090610b254cc0511a4d2996069809a9457041404149e1809a349a4eec6690c0d275606c93a0926b0f0c1e78b6e925f12ec93e48db8c72181c66640f381e64dc22f2c307041e1792463c0ef032922de0248096914b0e348f448939cfa0cea448c70927c62534380480995222aa23f5c4c727091f9e4c18cca8fcb3a7c1418bf88fb33a7c5fc828104ea3bda3ebc02705491f56120862706491ef601c80bf034249e40be47af8046005c12b43fd87fa12323d0c251000d1d3e333901900a6354235ec6bd0e9e22942e08775a18a0a1477a474f8fae0a4413c85c11e091af635e908f0b8243a235ec6bd04ee42542e091108d7b3ba42e08f3a8d6b485c3ec45f3880e17ca351c6af27351a1e183838b023e0ce2315c3bd0391189e99585f68b7f0c1c1c591f08ac709049a345618e5e271a293cae3240914861dc8e7289eb0fd4247406380c624ba24ec4c5257d110e6388595192d0f7e0f9924a87a31bc437f836e86b33954a56868c845f018c1174357820a4e7428343538e7e15f413fc70925fd06061db8e4d142e519460641578e42) (ReplayFast.packedGroup 6 0x48240f08629159602c44dc82590c4a3d7c10587290286086c6c2830f1fca0a5614a8b6b0ebe2db214ac7630ece304a10dc05f008a089c1b687a904d601bc90481e10c522b2c05889b904b218947af820b0e523cec20992e920b62434a048d350aa5050e0b7805f008a089c1b687a904d601bc90481e10c522b2c05889b904b218947af820b0e52094c48b8143061e0a8482d890d1b0a488c8d28552841710545254143844e1ea4565804500de48240f086251ebe3f9402f836d04d61ca431480b11372050c10d804504a60abc19f806f017602bc5658f3b122e082c198844d057e0a548514331a04a429c7c08035066201fc3c7925926ea0f648564331892212549df90bc85db414c26c420b808a094c157833f122e082c176844d208e37bc7d442eda08637bc7d2420b808a094c1578259067e01bc05d8acb1e76245c02f820b089a0a5415fc68d2071082e19f820b0b7a134c2668553121a4ba42098b7d0ec63122105c20b01c237bc80b8f9e841740ec7b083e9034a082c6f3421b844e1ea448b8acb008a01bc90481e10c4a3d7c7f2805f06da09ac3948629016226e40a1833f01763cec10d81731dee05942a982bf0b7a3f6c8018fbd20323fea15fc1c5089a3dbc7ff8ff720663cac32a421b844e1ea4565804500de48240f086251ebe0db413587290c5202c44dc821b1dee0afa10dc05f165a34743808f5301fa086a15fc04504a6011403780af1e76245c15f81650aa637443c6821b9f9611347e6414386c2050c82d8dc883c3059410d84ef008a1ea448b822704d62b2c03792090e52017c2f1862106620e8419f80bb1e76509c32e892903c23dfc7da8f9d0006075425b86c502de0384099926312563e943d883890ef20fec15782ec83c3086c27783a1008a1ea4037920900be089c13585e30c421ca419f80bb1e760db4038859d1fb242ec6ef80e1096e498c0f081e321560f9485b459d843613bc02c80450f52245c113826b00de4824394805f0bc6188419883a1067e02ec0ea859d2022401425b849900721db4457459d83aa01c40708deb24c612dc844421b808a1ea4904805f044e09ac2f187290c420cc410d43e586ba416c486940886630db4113860307ca0964a1383310772491c695421b89de0e8402f80450f5201bc904822704d6178c30680bb15963cec48b859d0d42086c22383c1103a207c8da886302ca183419f94270006197449481331f061b1435687571825086e35082270f52245c022826b1e762b2c03780bb241218341d084ef0b3a0cfc05880af1f623df43c9816502de1b14494821b1f460fa447746a1844e1ea448b804504d63cec565806f0176482430683a109de1674259805f0bc61884394833f016202bc1b680710d4205940b7821b1bb63f5c070926303c2078c85490b106ba537428f905b2811086e259805903aa23541e292630a26145c3e380e120123ff41f4821b25c51e4e022822704d60594a1346a187821e4c40c85ed25120f941578da28b3b01140b2833f284e17b42ce80031eee3e6c35081328b3b12cc038879321363fd40ea892089df017c02287a92412089c13585e30c1a2b2c79d891709de05642ce901b1eb20594a138fb70c06069481b8d131c020f022cec05f008a1ea4904822704d6178c27781590c1a245c0b294270bda180c2ce8f6320b21e4e24c8039088e0fbc1e094f90815167627784c1008a1ea4037920900be089c13585e307420594a138603125219740b7815900ba02ec79d89170d8a16743d984471eb601c43c947b396d61d8c6094793a0423d6c825904120263ee22cec05f008a1ea40379209044e09ac2f18165284e180c494865d074213bc0ac805d0c421ca405d80b1122e0db41ae923b29ba416c48684df09da154c2de919d105a2ac46248be1183230b447e877b18461c4422387770b3a4d02277c7a9159613bc0ac903889df0114904805f044e09ac2f1862109de1db615783fa89df0e8402287a900de02ec79d891702b241748118f5d02ca05bc3628fbb2086379c1f487e90f250e8602287a92412017c113826b0bc6188419f8acb1e76245c1d083fb055e1db40ac84ee8edb1a341698fb5217637bc0b290108d1b42747ce816520ad13be82e82d320710e86022920900be089c13585e30c420e841fdc05f008a089c1b687a904d601bc90487291e060c1c82d891b015e491c8be83fb0e020ecc27783b087f701143d4806f044e09ac781838b24760c1c70392090e520db49108dad07f639521d0c0a700be01143d49209044e09ac2f1860d067e3cec47f83a10d1a0594a138fdd0c06038485a86a124b91a363d48917008a089c13582af241218340b2833f284e180c3468def02663ec4350cd770f651a36001900b16560f021d0c8ff0f52089c13582af067e2b2c79d89171bf601143d4806f044e017c904826b0bc6491c310872906da5374276835d121a416c92482d311fe04bc15f860d067e02c40578acb1e76245c0b29427066e180c32e85531ba24674277882d0d1a421c1ca85bb074203843b68bef0d4226aa1d0cff51ff2111c1d04dfb85a60b646fd90991bde05947f948ffa48e0abc05388ff05b20b4c0ac80450f52482402f822704d6178c310872915963cec48b836d206a406c7ac816506ba5374a138fb7121a13b432e8035034a154c2de8db491ff1ea456588ff02b2)) (q (ReplayFast.packedGroup 6 0x2aea7a0c3bd27493ae620986049c13022c25440f981f20dba106c20d039d13b620a84ec9a7705842e541fb83f64a6a46ec59b2399045e2ee85df022d13b62ec842509d91ace1dd8ec086c31d8c46b88d886bb071c42141fba7b215340fd42698af209a20fdd3d90a8607ea134c5a90b9507ee3978f41003e4f6431c826902f223747a086391cce24a42ec91bd1a7641fc3698f410c723ae435988b90e524e4c38283e705de0b1461681fb06ba312460c92650e86172a0fdc729272602ac62393a506c215e40cc85c50b9207ea0bcc7050d9a1b4c2c181791c12131c94f8e39058a4fca704d1a523ee2536164917682f31b34382892911721acc7a4841322ee05e44a642698e5e3d0400f93d911ba1c1449488b900a609a4012841307ee0fd48ff934907ce1794055922f247909a649488b900a6176439487050c7218cc69d8d3304d21b343698f4d1bd61abc3598a5f1c113ec698c929e9f4f1d845364f9f82820daa69dc6051a76181a7cdc4251abd120e305841309053e0e2c88cbe9f032b2c36948dd8eae196446e41798e821d0c0bc83d90da612a4163922c9eef1b347bb8f4c97ff1d045ff4f7f8ec6265a32ac7410ca93df63ab8bcc9eef1a3c9b14f658af21d3212bc0270036095a668c65119a10f461e888ca9ec7237c262857a99a319146684bfb8ca219645fd457b89d615ec73e80ef0ae93d8605790dc9ebf1abc3664f5d8e0e1cfc27587009eb7054491e44ed8e0e13b46bb4f598e5e13727aac56f0e8e1c024f3c72f13cd3d4e1e980b89e831d5c3b186511789045e09581169e5753142e549e1894a27842544f078226073a781c1550b952f6e0fc80b8822f045c01448a187720c1ca11838b11420cd2279c4f31b792b165628bda9ddf1d7460b4b29a7e22c2e3ab876316dd072e049858b039529262c1827e926b162c52445b78b6e2a8c2db8935161516de59483c30b6e2b0276bc3030ab93afe18781f703e602941ba4e95a5520dd273ac4e511a9396617e8b1497f719145fd455d88da13940bb916b0ab938fe434887b263538d60bb91749c47048c8f04327864e347270dce1b092a124c7d14e1ba27212647d3492b9256124c24c8e949c0f38d44004e019a660dc26fdc0d501351f6e9958f448b3b08fc86182e510e61f6c2ce44e989d246a2401c4e9100537ae274905a89ef13a427b490d89d22432277c4e909dd37562748dd4822313a40884ddf89d23c1a694c4e91a5133f62748cfc96a313a45a8449d89d21272557c4e9155d03ce27480f29bb713a49b3473189d21cc26dec4e91b79224627488908bcb13a42f24d3f89d234fa043c4e9010d34762748d1c9b9313a4a3d4d9f89d254526bbc4e92825357e2748e3e93f713a44fd420d89d208326a7c4e928a916ae27485aa9a9313a49f14d3389d24ba218ac4e90629120e27484829a5713a49a64ccf89d24b1a64dc4e92589312627492c8985b13a46a44c2389d24bd260cc4e91a9d304e27491aa914313a44504c0189d2461a05cc4e9017100a6274802889db13a427646558e1219525ffc585076e24549f9815e8297052c7684beb813603543684be796ba15b45b04be58e120eec9f94be19b3e15ca482c9050b592e9e08d923096fb05dc7a04a49877a024c9f081cd08ce29225b5c5e124892cc60a5931e95631d9455841bf809a06fa595d0c3047e0b940a5c14b10e52c9623691850ad92c8e2369196958b2f9c5f243eb88ce0faa558c76716c5292e01191de826f1c1452586f1026d292e27482a32922292c8e183a70846104c5f54421820a3f1c001441187664fca09cc411084204e2525c3ad29211446212936b0a21280604e93490096028209bc4e90bb6225c5008136948f0edc9cf4a0188460a8c1d1905a939b2fa48388c00827313a42159491032204e22f4c4e90bd10d461a8949893730eb40cb41258a2e3d52089c4e9024a044a498c4e901261e34177858b24620734401941b08f6131423c8931055a001c4b7493180460a7c64d492b958a3a42204c3ef081123fe126941491fb093416648f584e63412478cedf0b823c6a477c4050b9e357a46ac641275d20b632093c2903f15e49f947e98af639d23f1ca47211e3ba413b90948f2703a43c947b3896610f23d4c555090d1e4e2aa817c8f1b0ef404982cc813f027c034477982364aca3b6c1d904091a362bc85ca89d313a4498868c86870d0c86946ada9424132350c27b1ddd0d0e30b90d886830d0c1a09030868b0d14882468d8d1a1d5c47a468d89d223c232ac3b322ed193638083af295519263248ccf0ca63022324c6470c823002314c6fd0de61be437f942c84633afc1188f368c43188459184d11649188626684d31661178e2e786531f891676320916c89df1c143a08ba71cb10fee2ef82270c0d0f9624a886c803b452c8a284bf228a429c823801d1e390e862c584ac86db28044e642bf857e3f02198cd8d1b950afe7e781a5033e3d9210dc5790b0213ea105cfa9034a429a0a5c7e30565050e0a186510c9219645ff4143828634cc60941438c9a192202fc2270f5209ac90481430716017c0a581e182ca4aca0a5c04500de4814833405f80be0114113836d0f522b2c03780b103c226e413592090c52050c183890d0e52416c312814b1b921814a13414383c24824312822704d64dcc02f8045044e0db43d4826b00de) (q (ReplayFast.packedGroup 6 0x6c01391c51bd61cf4245480990120f3c5488b108fcf260c3f3502188b24ecc79a501f97961d746714f258eae4f1a62fcf27089e455a61dcf25089e455260dcc1b1876317a601cf7f16052a9e0938b02951f23843ae89f100f22dfa265c4cb154e0f1c1e58a8e96cb300c3ae8b64987710042028c3a9837100c2028c1aa03b172413f4b738aee4d7435d4ac3984e2b0c1e58b729ecb1cfc7b2501b86121f5c6a45019923a18fc4a350178e7a30a2809c4851e99260e2218ca70b2232323f3c443197d04864c187e70242164464a5011922e0cf416680432329403e391873a9d831d0c39f873d0156530c760500b8c0619ca5c4cb891705402639387310c6d401e29187009dff148412686fd0c0d0afe15f93d49caf395c22a8efe9caf3c84227915089e7395c27980289fe71154227912280ab0154943900684b71cf42f0825a9e9700942164f3d8ca6281a63dc5bb0b952dae3578b6a857f0afc13b8c7a9dff111c7914cdd9dfe3bea5bacb7508aa3372612cc25189a166c6174cdd888e3b0a55ecabd15812e2661e827b19ba301a496cb8912593cb679686110c26451a796d0f70c1e43fa77fc44f21ed3ba679684471e693a6e028842c952b0a1414c90f7212240ac54a90fa8dcb180c2d740bf817e1b9259ecb3d209e41141a390fa987b30f474d45af8b5e10b2760c4ad09150a4e149828d050242fa55ec75915793a6e77f84471e013a461af817099bb0a0461ec455089e441a60ac02f005a000a608ce91088e3a4a603cf0b088e3c325c4cebb1711114e06282088463114c118443989ca10e2549ca93088e2a6a5d3d431174d2e0e5c193d297cf145c8a34ba79e3a113c8a24b9990ea20f25c4cc0718292e164d6875913612e0e9de8e9a887310dc21c4b7b880a30e4513492d925a30425bcccdd1dd1263e39f898e824f049c7e045878b0e1c1c10b4b678db61412093c127233524d68ed8777020224d2449d1db0eee04041ff8892824f3cf409349918a9a007a4c7c705273d25ee39f939e824f1d8c0934969842a2e9a4b3c2c1094d19fe3a594468c37263c4c8843712f516b648b8db10599057e12683b9124a0cd4207841d1a91049e94d87571f8a1d5c4f293d90b5a186c2a6815f0e2619643998ba3113e21f441f87570e26196439789af09c246fc90d83ff020224a45858969024e46746c68a5f08ce1b44347867e824f227c41f8cb7114621e44b38b7b0dba049a4b4c609000e173464b8b208c371cbc51185ad27b2057c38986590e5e150c2a68733113e228c3f7883f10f2186c4b48b828c3726bc8df83ff1252186ca478ff31451186e30d897092d325a451745ad8b5a2c3e3ab8fc48b5b3dfc9ec89e50e26196495785ad10d64f3452ec54d1615283e5078b8493cb150c9ec4969a91e25a20afd3d9042a16140af837713ca046c1dd81cf039249440b8854d122d279661e815e934b104c6a4415fa7b2057c2a6839d2535259e41f84e1112a174c5b38cb716f50e76397801e82bf4f642c282150e2619640af839d134a0eec0e48f590e66227c435883f12ce0eec38486551a6a3b041eb8f4b015526960af865927b208541ce854d0e261ccc44f886b107e259c91887ef1349259e27e8b7926b62f9a1cec7130cb2040408d854d0e66227c43587ef265228d49ad8a2882bf4f642c282150e2619645cc89e5077607240b9854d12ce150c5c4815f0e662c3c44f83030739279632c93d90e262e642a689670e66227c3f7854313c9259e10a92310a86259c52e8b889733047408d8b8929be28b25bccb8917322d9465b8b7894bb2dc452e8b5e962f19a458b4de38826378a802c241074902d605a801e8db30c7436c87329ff7352419a4ff9a3261e327fbc1d319dd186e132861b12f13fd620a8d489fe728dc2e9812784ca10dc30e4115824e04546af4ebf8e7e15e413f4eaf84fa444a4d2ceaf13d6269451a4eafa63e272e120823f1395396e3ab8b8093cb2e244f291d914591ace38486b2822f396c08b8eae97f70f4c75f4a478e82291a44bc73f112d24c61de89308c932fec3244fe5819e407a726c7111c9900ee113803a840f03341034c1f818a307a20dc669083526e60f889b89ee30fdc8074eb98bba3ae2741c0731ee10a3e1d4828e86bf0d7c74145e58e121792004c1f1001135be2648d6e9afb0b4c6be417b83ba05ea7eec22924413f6e32e9520955f0064557456581961592051c1d9014500ee00c803a9fb34874a55420783b2081a0f3c1e718453f5e3ab83609f9f44f422391448897455c793844b22a53d8e2bd8489016e467c7b14fcd965a01442174fc391724a8a285c701165a142c9794b85970a2e0a49ac3ff12693de61639234933746fc4cd441b8836182a092d0a51ef24284851812520393da68ed921b18ed0016897913120ee00147d0418f831e3da42b986ff28c93da60c7857491ff0ee447f49b792de15ca48ec91d136d18a6375862898f73da48788fc320c1110e221859318f539c637e830b061a34ae6958e709c6b138c71a4fcb95a22cd65c083c3166919667ac86589f8b0e241c08ab898d705dc635451b89c2146a7e0c7631f7f1d5c55c4fbd85fa0c7a7ddc30318ad126e417849a863f041418f4fb98246001a229d327089a114c7944fb78fda1fe48e046598cb22c2a5f6c75d17d93ed68bb93ce9e9b15e473e4abb8eb6) (ReplayFast.packedGroup 6 0x3ae397812b022e1964093867901420ffc20b87570ec61d7c7e092a3135e3f14228871311721ccc5e6889f11462274132883f10f21fe41a4834b09fe46fc07586db123a16dc132925b0c3a520c16c843518861ec2095ca6105560dcc09581a709ba2a3c3ae857b188a2f0a224c5790ae104ae155831b07ae0dcc09586fd254639c445c860926922a3c3ae8f25203e32847d543999fda3aa413b8fe286e70aac4e48c4d142a01e41cc8cd906e6112463684070af70f5c18d8f892692436a224cbd90a86475a1ccc2ab02560c2c37e89c9189a285403c8b0907ae0c6c5ec876719d622e4304826f19c64d241328f9285572c3c22481a707321d5c7398cd11f8a3dfc4d78763055511260958449024e028471c8639161e0ffc3ab8e730e66227c41f89af0ec646fc5d1450b9816433a224ca0b024d0cbe3ba829104f23c12095c12b00460a92095c12b0892535c19783d706363f0c28584dd151e3e22285c9c9189a28541b980791f110cbe2bd84490256047c09387310a161d5c0938fc5065d142e39e8709014238e432f8c590a16353c311946a8af7048c224455d9f8a1fc2224c12b06720f5c0d38fc308920c6c9e784dd0a9a109c4e690da89bb0dcc3ae8ab713e10dce1b98cd888930ddc1ccc127065f4a8c7af86390cc62ca473987570e66227c3ff941126aa3dfa155c905170104ae384872d07321cfc155812b08923f3419783d7154e049c4fc831b127e26bc20390db0eba0dce11f8a14865f1c24155872d073204ac39f84491f9a0dcc49f832f06fe221a197c31b07ae1c249e7881f065e15344e6912a86e72c3c1eb94d706e613747eb8fa089bb1c241978fc888931cb41cc82ab02561c241eb8449024e0c6c3458a0d023e2caa224c72d07320aac39f87090bb6028471c845d0a1504ae39f870902563d742f4857a85570e6419d83390aba0aac1eb87e90636137421384488fd30e6419d83390aba0aac1eb87e906e61374224cb290ce605bc2244373928e132c1b98757080e3f2a3f4c4dd084d0dce4a3891d053a34bc26542aba79e0e6419d855d07ae0dcc093831b0d162834155468b85e61adc400869322410dce19c83730c372834152455d8e961cfc39687090fd23d742758b2d1cfa1a2c58043998aba186c3968709116a047c1cc873d0bd22d0245ac1230c35190e334860a8abb186c3968709024622d409386431dae2834a29826f12c2157469c86691f6122d639e8b328c374f3c19c88b50a86186a1ccc127154e26bc20c83991379186e1eb81990a9a2ca43248673084e23bc224908122ae454c93d81691ef62e9430d48b586761d143968709166e15342a188b5166628341fe812704de27fc76b4b418e02292c1524b3786761d1439687090a86190c599c5db1169179627b85e49657357c6f54b05980202824fcc9f918822cac5bf4b01a90a39f40c980b709112b9e0578bde9423250478082731e1920065088bd51422200255bc23f17852a7e087811f0051271671f931e90b3100421b8fac90af2dfc5e8846d175921460258f7890030b9c4f8471d90b245d21ccc39915fa2a7c4ac8acf15ce19040bb8c612a1d0e662e8871d10ae2adc18189c510a22f2c4008398956f2d343208840938b0c0c2e98c9710a21fec42a8e45175a38d44bb48579666262c6208b7f16fa30ba321c1270e3a10644de8b010ba6190c56e8a9f12b22c14567885715cd190e2e98b5706062adc428864313892c067588cde956f09942e9817510a21a444e2c80113891c7e137902d29a91c7638e8add0e362bf238ec71d0e3e322a505ca8d014124fe5e1893f1721277e12489de937b049c5808bd1137a270249fc93f13e127fe2ae8960927f2adc5e58ba1163e0c0c38e85cf127e430a4efcd5f1a550dce3848f65065a38e41b980a093b310dc67249bd93fe2d4a4b0c9a3131626744b089bd12b227049fd846d0e363eea2aec9d905ca2cdc4ef8a0b060627fc8b98f3f0ab9282e55f8acf15ce2c042008c6a93ff32ac5be8cda93bf2d3454f8b4116662d4c132846d00f243bc6fd8f9493b3276450589df12762df44ff4b3798a62b546318b7d166d3eee2e98fba980f3fcc6034ef18de652aa657c75d194310dc5d047518ea2305a45ac8b50c112d5e58f876716ad27164e28b571de22c146508caea0331bf46a484230c113fd600c80949f93207c9e74f9f8de21e62622cc45135d306e2a7890e939b306c4e64f6d816e065a2aec55d16990e665a689bd194a0e6457e4f639ec61d9c3b48cb88abb26f46458ca50aba31027b1cbb10eca2f022bdcf63238a15ea790cf6d1f92000a76bc977156e2dfc5d08b1f175a3b5c5e84eb18ece2f2a42bc69110ad22d659688b49d4747ac04a4e058e5e1d5c3b189c7251e11b45c04ba5880210144c347d78fae00a25a2d4090b7630647cf47999d02479c2b843c3880e487a119c3c30f3208ca570cae117492c4675184551d6117ce6078be308da2fc222bc57f24d1114659083031571112e20392d10be5112622584491e4211448a8444988ae112479148ef91de16da586d36915b523be4a3891d2032132c477829c951b10947fa43cf951a0f3c1e58b0c951b2a341e38aa4934b108c4d24a9181ba02e2002ce05207e41dc07480048c23319c631869b18d9183e308860f22010f0e5a28bbb07862bca404c09922e10a76404829c9307)))) (q (q (ReplayFast.packedGroup 6 0xddc6e683b91aca091407988a113ca1cbc7ac929b041e1d5c3b18b0b135e2e8c5e681191a5d179623f89668b7f1cfc2f240f3821e013c18387090ea616fc0798dbd00be1ed231ec91700de011c25645af922e12b21e4c38913b9088e9ec853725360f249ec89e71d7e0ee42bd823906ee3734091810103f62284111820f8e7a083ca5e43c9a7b21cbc2f6854d0ce50dce75f823902460404111c3730eae088a1b9c72f108621bc98f928e852b48241b8425b8c4a085c10642239ed20e245c9420d8e520f243414119880a100c5b8408f816e1afa044c72f01120a5409c81270e7a0ef42f6808f002a3ed2047d41b08fe11ec049858b0f1a046404794fc82330ef41228113041902263288295024e04e42f693d9011217b43978127052a3d6409c873d27b21acc1c98b0b02320f5c12d82550a861ccc44f82230fca1e8c21c90ce85d3036c401411989023fbca5e89170ce62e9a044d401042a150c2a6858b076e14ac31e811910ea1bac174808928ca34fa047c58b011e233214ac139052a024c1de8d93024e17b410a85430a9a21d214acd930a9a19442f6872f0cee4a942a18139042a0dcc14a83bb0232406c2d789ee852b04e40938d930a9a17b4952872f0cee14dc2a1839311aa0edc14a48d5842a21d448b8ba690eb162c8d284ad1ba211fc74d46b582ca05ac918463d831204340e445e78bce40540f1907c8bcf076c0ef904485d3179c15180288233046417444398eae29a214dc027277104e6587872f25461cbc09c81270e7a15b421c87570ec63f049e78a4905361abc2f093e5293218f214dc9f3047e2f3433d85cf04ca21a435a829b10ea0b6c9988a108cf72f3486189f28c7b1abc2c186550da20a948e982f10032008c2e59009281111468ab8617220904e639792a3027210e631e864f024e1d5c3b18b0b0d462f3209cd29b0e5e4f3c09c856d024e1cbc2f688970542263c5fe88d51dee14fc585867b0d1e271c3ab8763179a11445d185cf087123562b681270272263c44b872f138e26bc9e487570ec63f0427188d51799263e39e86af0da2005415d91768447227c41f898f14a62b94111498f94c61d7451848978b06120444b82c3095119ee33986cc82731cbc09c93ce84b71c4c7e04139931e14fc2b68127131e405c1df85830bda04e43ab867b0d5e52f4368847b074648b48e9825b18f504e627581392385225e2be8481112e1ba4373856f1c264f940f98e091a7d2856347939a8adb1cbc9e78a3f0ca2150c7e087130eae3f143978905135d04ae1a5812b1efd01862cd80608257285409583891cb504ae9ec8757142a04ac2b68e23151d15b63b18757142a0ddc09581fb0e5e2a3c6b28537135e2e8c1dc84070ada4d3c4f94a8f8e5e2fba546c4070a09285650a8a3f8ec6396a51dc0792695285650a812b0ec61d5c1c5857b0d0e0ee404e8fd713e608fc7c34a158e5e069c09581fb0eae1cbc9bb8763135e3444203824127e904ae58787631cb61d8c7df86510e5e1d5c095831904820bf4505839321ae2c543f9886f0bf6100c58592a30cc62f32095c72f0eae25e47df8713147e4f3c095854d16dd04ae09386510e7a1114201812b077235144828b9282570d2c39788d7025627cc0038fb9047e535c2138f8a8cf71cbc3b18fc127922f3433d89f2942319046aa45698ad22c32505c37b200927fe1bc900491fb0ee447e49f98a2639324f7c3bb21bd26f61dd8f06826f1cf409b464da43a193249fc0cd1ae5241e39f8f54914f076c5ce487d914e241a3dec1d30f791b26a5a83748cf7090c72c4643a8ca16e21cec4070bf50dce118816f1f9d0d2e1a5839d0a9a24fc1b9439da5360e744de43738e5e0dcc9e744dd8d921cca20ec0c320e50dce39792a309ba26f432c872f003e0dcc3218669081e10742e685df0d9a4a7c34784c92362062c29986c90e66227c702887d0cf64a3a26ec9bd0bb61cbc26e49dd870e28da453c389114d26f64f289bd01d6279a4dec0eb0cb2263e39788d9a79226bc36b88d892c325bc1df49418ec60e1c51d493f81d61cbc7d348ef9282284477941158df60454a5f48b58df61bd474f475fa7fe3f1a31dd51d292615c214ac72f0eae1d7c31d89ef052a324c5ac82ff1715224e28f85ca910f16e426486d090130594404482f883a103c4fd47ff877a263a36bc1050dae4a1439947f9820a4e44a4747e9905e330a176c0c305d91ec614e85b7086e24723bac3cf18951cc616b8e848d171d2c166455d8da213de10882191a7d0cee6a784f7074e15d2194c45d0aa503ae19d86fd0c1203ac209901881d70cec18380eb0dfa1824546929b1ce2049c30386f90e0a22e437f86f328e60ee4345832928a2404472a86cb0eae1572345c72f279e03ac1dc833d06ee3afc3ab929b11721cbc19d830717fa1964399889f107e03ac37e8609151a0ee43458893138d1a2e3b18b92867703ac1dc833502ce0cea32fc5dd153d17a674a937e8af70e2c6b240eb8e0a03ac1dd811b000e0cec37f86f91de11376951837393ba007a075c0eb069722e494d40eb81d61cbc1a5837313ba4a8a1a5c757069510d66d889fd21050d2e39780eb071647841b986091aca0d2c530872f279e1b241ff874b1a76163c3b18b93179a2dbc6b08ba28137026c9c38bea86e7177c2ee8a9f23c10d2e71180eb81d60aae003816715c5) (q (ReplayFast.packedGroup 6 0x19549e741178cde1534208837700c60e1c1f3811707922b8c711811f2196186c33a41fd96da2e445bf8977174227c442b81fc822f018c1bb8d650e960e1c07584110792045c08f810f1abe18241ff8417279e34ec2c78101135e1d643cd883d0a0d1e6e424875d192a338c9e08c168eb32db45e588cd17411b865b68b9117722f2c5d0865117b10d861b08bcc8a4f2e4c5e68ba312f22dbc46b8859170110460318377082111eea05852708f6305a293cf2508f71e3446788e1203e10dc03c84011f591046183833706724acc8dc43e7877209346b243c9870e018ca728c1a87130e24581438781e60e1c60143898712265a1c3c54f0821018e23d854d00c5091637788b480c711ec2a7806301e609141c3406380c614dc23d406381e611ec2a78387079217643a880630e0a23243ac88b91252196c5f7824f02f2150c43e91bd08521e6c9df8e67196e0f9ca5e883d1e9a26ac8ea8a430a4d0f2623d853708f6153c1e487510c8e11ec2a78751119220043cd83c90e3610dc07983870e0a018c5f788d5042e1fa4370887d0802481c8e646e18ea210dc38d879b11aa1c1469a858f2782213443c86e113564fcc1618803233923562c1857910fa149c20088dc8fd311ec10883d906ee0554981836a8eb311ec2a787e90eb22fba400c54308f50e1e1c3880088f711ec6ba8a6c919350dca1c479ba86a2942293c5270f350f261e4940f17951fa64a08a828f833c842238f6e89073f9c014824f09051a36774844f08aa457a31ac5df048e182207cc0f90e01018e4f380628a4f0e2431a433b8af20cec7b243618ec62c2c1b08ba3086e3eca031c063119219bc2a7824593224a8a0feccb708021fa2031c06311921a0c0fe40638cde14dc03141fd848a19ba031c66f0a9e018c2a68751287240cc293854310fa07f452845bfa45a4c642dd41fd97de32dc41e93c9203e07f442494290b1e1a349fb4527a87240cc2a68d350ea2150c2c78a5103fb13849e485bf203d018e464866f0a9e4a8c10c852706ee018c532887d05e2153c819807903fa50e469c87510a86294420088d509c21f0246ac091020a0b9452c8a7b086e3e72031c21905e208642c188b104221b4462d8ccf00c605541b5403b9b12525401d826c919b3b2c6b048c98cde03cc2a7880090070ffc8e6480194ea0e0c5e14751919229141c18b6c870f0e241c38a348d071ca4494865b11724e4c029948a8cdf11ec9e745e1a04245a2293c527139d16fe8f68105239511ee1bb84112366243a208c0f31ae104567cd811486c7197439d42878c0a181c029890c84b701140ac8e0084af162c96f421b8826108c699420f81e63d8a106cd4f095103ce466853712ce246c4668307050e1c24079837706c608346e683b911420404087811f0246359401382390b7e106446a820f043626bc9478803119d086e2c1847b14be1b4c12d86d0841b0d8c4668967060e0a1c2f68377041a086c8f48c71029e1a0a10dc21b0766515a10dc5ed0f5e095c39483070e121cf42f0870104364a8c2088b6a841b259c1bb8363060e2b8c8be820c88f745dc69d873f08ed0d8e1b188cd050e03cc11c85430a9a1d444d74363919a0a1c4b380f30bda0ddc6b28e5f077211ec1b1874b0cde1b4435f84c91a7519be98c854d0ce64a7a23dc96706ee397c6b283b90e962b8c48d88cd050e17b4400930308f63e7c0a7836a88f71d2c15280270cde11ec4ee86b1131d2776a3594590da111ee3a5847b1a762d14a0482f10da119be33782f31fa1263e5a28d3a9003397c1838c848d2713dc2e54363999a19bc40082f30d6e1a4a12ec36304b91a4e349912892cf0a1c9e488cd0a9a0a1c5f78967119a0a1c5f780f30a8629441438f2504822dec29b8a7e92cf194c79248d5850e4a8a466c287279d149e1c189f0850f153c14383770a4e37341dc857b121e0a563929379029e0c1c14a45278aa2149a2f1c3831775149e2a4890f26f214f42f18527119a29041c18b62919b10144668a5514ce0a3651384370e360a32466c40507062ecc5cb88c19e8a49c451345e38216230453983770e4a1cec31c853d0706178c46a48c18a922f3a2f1c24116f5149e5278383170d0a1e2a8828726e618e42a4853d12ce23040858bcf16f61d7464143d1944e0a362f18842850f0ddc1e8854912360c1c39287030bda08e46b28ae31cbe1d1454c853d02c2053c0b2906506e2149c91792111d02243c9bc8ced04da292c2aa823f050e0a344f18e8d1dba3c2c75e8ecd080603a43de43d187a2152429e83770e4a1cec31c88cd12cf042c3b48bcf16f623563ad8ba2919b23041c18a4114aa2dec52748c196c62e1c5bd8b968d4319b439d43d18bda272c3b4836c85271c9438183d106d509d613a82930d423bb213ac28704ea0a3477c48758b4e11e45f0447b816211ec458480391822a323a9c46d1b020bfc9e44751a03e1e343a987511e491e36a768ba08ea7305c64a8ce30ea318fc5bd46518e2a10dc2ca91cc86e731342038c6c848b153c95142239ca24f94a488f6103e613a20d5c75119c503ce3978a6101e607ec39787570ec64f3c5d189f3047e150c4d78b7b14b9046638681aa81e74f644f383b906ee3594384822303f603cc2a6929b22ee1b4c56587b481e704640fd822313ce0ddc6e683b91aca0914079837327b104660fd822313ce) (ReplayFast.packedGroup 6 0x43ac06b909101a23e44038856521e6385470b888c92634bbc0ea892d82b240aa01bc0d921d603447c880d7212206e43fe8795107612cc05d85c103b213643608036911b1a24147880b0c3e4e1a3fec491092a43e4398c3f50a0106e6023862d0922125487c83f5037210a42878fea8c5b3cbc1fdc1651fd500de02380d11f2201c406b909101b243ac259805d006e43e41fa816502b23fac81580e103721e3c3c592590aca04cc0d990f3067e4a4487d41b987f606e430190c0806f12cc02e83f301a23e4424a80d72122036487580bb0c5a430401b83dd05621e2c3c88795115e20343e6883b08e619e483190fb0b82468417182088c5b180c0b281590cee3fac8158549034a00d479780e1140a1e3c14d87a71ad9120e0ce81a120de03bc707442b994643ca20bce031df50fee2158cf909223cbc7f5425787f609aa123c4b30192135441a92730f0a22320e6c669003d072e60080ea82a33fa475982771fe105366278b3b06ae296205ac0930e0a25348d240059faa0012049c6f5012602d475c86070c0a105c0a68a5f122e1b4c4c487b50d8e31f42268a9a829b1d140a69525246d053639f86f50dda1cf43da810d091e2a6c263844d0d9a18b44968ac8821b02ac7ad920b2492018c4d040b58e8602d430182c1095902d63a0873d2486024c3a2873f0dea12441578609082e104c2d687e112be25ac02d80b5059a1ff40a880371b1e053456481df0e6102d63a0873d248625ac15e82731311024e38283bd012602d491881cb01de0c8c8c187ff04ae387405b8ec0816b162c1de870527e6024c2c583bd2622104c05a81cd021a091c0c4926a821b24c47fc40b5a622104c08684831462199c05a4a31a622104c08682471ff1288e12690cb1dfe01443054a118bf2281e4228b6692cb45345f3904882d3180c213405596ba28a45af805512c9057679d815d02d20cf24f7c7851c0525664ac810515a90156082805493d74ab48a4841d1f511eee2b594808983068c01a80e300e6017426082d30f3a4bbc3dd928902fa01f42aa8491090d0d16284842c8683538c1a0834493cb3a940c649e38d86135a2d8c5550b61277e7c88fa51d1e51047d149dd84aa382c4e7c9dd297209044e749dda972281a4e5cdf5137b340413e8df0870b18a4279437d80c60df41c2950886fb018c551837d16d926ae2ec865d0e42482c3194997849a03aa4c7c68700dd25e65f68b6092cf113c42b49418cd24fc2486c34b27e123761278d9e85330a6433388d78cd22ca23e0c87d0f8225da46acb6d17e2305c5228981164e05dc94b487d9cae301c0b6887c919b2eb45ec8b6d1742166c346487d87c62c4242cc15906d51236246848705423db2123c24f048e00a242bcc1500d121360318a228d931bbc37e86c91b490a6699d85010d990a0e14182991df9212678990f3050a44ca174c5790ad60ba42e5482f8d9a1a142a1854d20fd08b6380822d01f63722401c669100618246d886d090072b2c36848019812305c34d8c0e8fe3017403a84b924e91fa64e58a35047a27aa13ac2750fe105260a482a88fb70c749e4467f8e1208a49f983b30549103e78c8f1b0aae3b3a098c4ff135d044e09881131d2e0114029846482271c14089852b2561044e09886690fb635441148113105e0a92089c7db026219a41148d51081e014c91f86cd0d621b4c4288c49038a044c12941318cfe04c400f858504523a5c00d804b042a26f412a47db8292515a33fd3cf02631c0c33f866725620c8c9b281311aa21d3c21491e323fd19fe33f82548faf2ecc3cdc75b179919fe8f192b08c6b0acc72e931a8b5f1f6c7a141119dee2b7457e8abf086e191c1dc8393144645142d78673159e1e6c08890d30fae09dc1398f171b62445a088cef715ba2bf421b83b914460e4c32391450f3618d430491370bba100456a81110cfd1e6e16586031f4a126489b45af95fa2afc3238ef715ba10dc1dc8393144645143398675077a1d2c3cd82c5205a180c88b90f70b5e09f478b479baa2e2afc77b8add07720e4c511874b11722bf432384371172434c8a2879b0faf09c487b479b84ee09cc78b91171b6216ba3acc6cb0fb1187632085cf0c3919be24c918f0781130e227912c882312c4249889a8793111c5fc4389a49a48e428b84bf1d8a06ca1c3c74107ae1f443d88a9a86c745dc8e28487103e12221aec459089a3c8a197c0171e950c9e197915885b71f044a4425da31651743694249a7aa113c7b7420f8e120c9a0d7cecf089e41ea08bcfa5089e3a3a07cc05700ba3c5a079c4c30982450a031cef700c60ddc08b820f01e60f9c494865b01f21d0496181af298503e608b872901e6176403183070e12083c45c892900a609246f58377188e34747b88de901f24acc02f825c81e703cc0318117041e4d441c4420f86ee045c394820f06c64a8a107d2a30a9e083a08bc0631236018c1c38411022e09443cd837700c60e1c1f381170cde4b9c3ac82db03f60d741b0c7570ec6149a1aed2e70c061d5c3b1836085b7018c1bb8387079219bc3ac811705b60f9c973847b135d0b6e1c38063022e0924301837707ce0f24208866f0eb209b411c816525560b6ca05878d119e26bc9f882b306ba32da3cdc3c9021e15344ef8cc68eb3104409180628cdf0ddc03183870792104408b824904a20f9c08787d7023f))) (q (ReplayFast.packedGroup 6 0x3bec3fe8e03082e3e42005c00b006e02bc1d483d88017144c01b86fd0de61bfc3fe80b11c2a385c87985011f22002c84880d719363bec87582d10a12077483790f71c061e0491c947121f208b413a45099df6015c03887fd01760f1434244c184b20cac7f5400ba1e6144c3fe80bb03ae130477d80d921d60b4429290f7001640aa280c0d101a63bec84884c18a1243da241c4b121f10b762418fea83ff03447c880d721223cbc7f580bb015e01f4280819d03421554040c8c720dd00de04090f703fe3e4416e803721ea126406b909101b243ac3fe84c121fe14bc12f44c180ba12cc24c851f21e61ff405d84c11dc650242de851309aa46340f5451f81ae424406c90eb00e215943c5862c898312643fe8555098241bc2b590f91ad2144c2cc44c18932035c84887bd01c60fea01bc2dd01ae424406c90eb03fe3e4487b8081017602c4023845f006e124424a90f907ea1eec214906f0a1e074c7f584c10cde43fa01bc2dd08be036487581ff1f2243dc25987fd0176147c86083dd0f2a20ec12f84d721fe1b1c01b90fc8a3f0b740ff8f9121ee02043fe8e151c2e147c2ccc0d7212212cc3fe80bb1ec216f426a852f90664a24316451f88be011c291851f0e021804693852f16510b760ff8f9121ee3bec16e84b30ffa02ec70193b70f110b76058808121ee07fc2cb9091193643ac77d8f910922125424c82dd21f1165e7c88efb09661ff405d89830f9620d414b90f50b8613546df8491092a15b683791ef21f1140605d80af1e5e01f4712894c852f12cc24c93b483ff02043fe80bb01a2035477d90eb083a43d402681ff04ea01a414b802f21fa3fac22e850f02d2022c37241ff810243dc068841d21ea035425987fd01761e043c4883b0a02135c26d849103fe2a2a284c5130a4a0d6660f902a83ff16f491c804d01a6424406a90eb01a21ff405d845d0a1243fc0ff90f90406180c13a41ff85a648e402e8467294e38841ac860d03fe2da45b745098ffa1cc487c8f610a2651c2280d2390102034420e90f501aa43ac77d90f71c2a385c36086c50d8e43fc87e845d1a46183430f930f0a12462487c446f87c623942b2441d81aa43ac0688efb21ee12cc3fe80bb006610746e780690c1a1e043c48785107611bc36086c508e3348c87f446fa47207ac28980d32122035487584b300ba1ff405d8e151c2e04f426d90f90b7a0f7c837807303a6159405690f3111a43fa20ec0d1082f035454543f1811215b2170c4b713c508a62de8f608103020410fd0f7015e02c487d85c12122308c7c880d71df6036c875821f21f208a4248849905bb43d41fa8de51b5209d2114c21f21f202bc05885c12122308c7c8807101ae3bec02b80db21d612d43fe8229055e0ac48608dab237643fc33c82d30d8a35f44548599188620e2114c0af016217048488c231f22035c77d802d00ae036c87584b50ffa02ec436878f0f2a49cc41d8de504ea135c36082e1115e165c0f5844121ea1834301845d0ce1087e2e0909101b643ac05780b118463e4406b8efb096a1ff41f98495043e0f943c7878b24e62034a38859108e1087e24a87fd01760abc15890c1237619e4239880d10620b9c26b4081a1f61ff487b83f11f22020484880d701b63bec875802d03de43e44af82dd083907be06b8efb01b6105c25a87fd017619bc26a883304ea4a2443682af1b55020620b807100ba12d43fe80bb0102028c41884d50922125424c850121f1020620b84b50ffa087c77d80d921d60b448798623106a20cc93988272512020487c83f3092a51c449784710a2e41bc2aa902b075a07ba040c0bb0d1219bc1ee90c1045246ec23782af075a258c040466f89221264280c50107ea43d2311c7fd017602c470a84d509b62d0c24884950d8243f431190f8843f076425a87fd017602c44c1883510be135426d8491092a126487c90f52706155410f4417896a1ff405d90ff082e43ac06c8efb0cde43e424a869909a919be87f841721d6036477d80db212201743fe86b90cde226434cc983106919be20b90eb01b642440ec80d91df612d43fe80bb01621a5c34c866f21ea260c41a885f09aa168424885552705260e3fe89ee8d733bec84880710ffa028c342c7811c05105e038805d0ffa0b4c3628fe5127e20d4848878501ae105a1f8d0f700ba43ec3fe80d501a643ac848868521f201d41f890ff05a61b1449f43f1a1f20fcc06a90eb01a23bec3fe868f07e21ae487a43f1806610442498835106637641448813104e102c4e283f08d73013406a80d104ea0b0474b860315151a1606a90eb096a1ff405d80b11c2a262426a84db16863f9424886c121fa43fc311c6850a021ae431189829313034c84880d11df61ff405d883524e6000406a90eb01a23bec05882d321fe1a244c4848907da37dc445498981aa43ac16990ff01a2022c6d5827492c70684837400180ae20d4418878501460004034495f9df600b402b8071096a1ff405d8495083a1354157883104ea258c05992b120de0eb4879494d9fd6120c87c47fd888a02ec66e90f701b2034406b805d0966111c22690eb1f22424487a90fd00e206e4944803721fe0b4c498403781b243ac02e84b301ae42440688f9100e206e43c5856521e61e5441d880d01761ff401b90fb129a43e41f98e2508e6155433c8ee320c616f4990494d81b2) (q (ReplayFast.packedGroup 6 0x529c23986970cf20202069c1651df601940538161212203140a7902b0aa643dc02e805107fe040470a8e1725e6109c1f683f521f201d425c8cdd183e145c28c851521f602cc63e8ac50a0e20f48ea80d102d21cd48608d85006252dc17d87810f064cd491c880d0442222c3b785d301d2156c23a40d1a1fa1b0c87f84c91b82348a059c667231600fc2648b8d253d029e87b851302ca3bec0b0814f06b24242040c6b721fd0196040849100c9020628790f500fe13f40b28efb006653dc3c18811081243da03fc45502ca3bea03dc7cd0b860812032d0f70a1e43d427e8009088e0fbc08e8165116e3bec7c8803329ee12649d68782809343dca38844121f21fac796403781863ebc03e400b82aa40aa004c00b1f22034406a8009058209d2004c00b1f22034477d805701aa43ac00490fb009242440ec85c1096a00dc37e86f30dfe02ec70a8235054a19341d4906f21e601cc412400b801243ec024909103b2170425a87fd0176019426a88370f9a081403d8feb0092424400580af033a068404040658932019487a407b801243ec02490910b8212d43fe80bb006a069407b90f500ca4fac03e4065801602c42488495270643e2024c00921f600dc05880af18463e440248feb00ca1ee403d82af03fe41bc0ef8235054a068c0718c3080f701943c780af0162308c7c880d71df600b400580bb1b460f9403f90f521f212449c14065815e02c46118f9101ae260c77d4049815e02c46118f9101ae3bec01680db006e1bcc37f87fd1c2a385c078804900ca08ac1958dd507da2a2c12c82530bda180c15790f50932368c40a840a80cb035c06d82748093036c06b804f04e9002e2aa800b00ca41bc0248f9103463fac0d0806d82c24242024c009006e1bfc2aa806511be15dc837800b033a034c848819f1fd603c402481ad06123524185848505590196005819d006e02bc07d83af0325002e0058009043d002e032909101b6035c0058f91001243ec03680a712be43dc0f790f880db02ec3fe800921f612d40058f9100ca424406b8efb01b643ac03680370b3e144c0c6902b06be43cc168850880db00b442e8861251220dc03d82e709b5019600490fb096a00dc05d85c103b202cc879806d205601940c6c00928d103de24c93eb1a2502ce00490fb03b217040058f910176081400490fb03b2170425a87fd01761f1c3e7885b1076168444c84d50eaa1b0424a90ff24ae1a2487c400b801243ec25a80370ffa02ec06880d501a63bec875909100ae1704005806d21e60f8c16882070f8e11bc059854d11d901b60ec835f0a2601962cf88650f9e0812005c00921f6034c84885c10ffa02ec8158c0d0f8e0e2487b4009806e1ff405d800b03624244114800921ea01b477d94f700661e043c1878702a64a243e6818d20de019468992a1040a3e442de80d515ce43ac2aa83e302fa43cc07480f680cb01947c88009083a43d20c6c00921ea01b477d94f70f0220340c68037015e03ec0ca9369082d019600490f5036201b477d94f70f0220340c69091006e02bc0d0806520de43e407d81950aaa36ea036c1b1212203447c8806d034a0fea036c00921ea03447c8818d006e002c0d890910452344c3c5815300da0d7c1d5940920561e4c837406d81b206340d887fd00da0a3a0c6c19d001243d40c68efb1aba10747c8418d833a002487a8037001606c484882290ffa02ec06c80d121d63e4424c8d130f221e543e6883b04be43fc4f2842a801300dc00581b1212208a43fe80bb00123bec06c80d1008e43ac7c8807108be43dc02e84b3045a06e40b28feb038a00d40ff807b0f1611bc1e290f305a6063487f41b9836242440048efb008e03447c8822d08be0364875800b006e1bf437987fd015e0a3c1af83ab205641bc59781b921fa18cc51c897f0c8a31f47968981007e4e1a147d0eb21224ad4879422d806e02bc0ce81a1034a41bc7f58db30a1e234a114c1d703aa43cc07bc35f205501960d282dc801306c48488065006e43dc2cb8235001201d403990f920de03ec0434009806e01940d8909121ee165c06a90eb00ae03dc81581d5096601341168785046a002c37f80af045243cc05690ff051e0ea46b780fb26de0022116c065006e1ff405d806904ea08b4017822b0c061302114c0650362424487b859701aa43ac25980f72056075402b800b07c615943e3822908a503de03280570362424400580370ffa02ec057835f01ee051c8798311029e3fac017806921ee1e04259859701aa021c87590f900ea15920d8c50121ea02c464d90eb015e308c7c880d71df600dc3fe81b10922125487c83f50f7641bc1ee888f03463fac0788051046a00a21eec037055e0ac4860822b00a60c5415241b18ffa380c3c19289005a00dc37986ff0176385470b81b107ba01f415781ff21820674837822b00a633fc15281a3062a10541848f0f1fd514060588c9b21d602bc6118f9101ae3bec01b86f30dfe1ff405d8e151c2e1264280906f1aba06c40d182af05623fac86080f1009e375467f83ed0bda4f12280c0af0162308c7c8849901ae3bec3fe81ff0361105e2aa841683ff00dc37e86f30dfe3854157864c8017144c00590f503fe3beca7b8781247207ac87b44179b7643e20ffd0f7001643d40688f910072126428981eb1032209c94481fe8017002c25990f6845b) (ReplayFast.packedGroup 6 0x6940d1909120de05ac77d8cdd10ae1e040aa902b07120be487d404987ea127c02681070092151c2174049820e11740268009093e025c9808fe7010e01249c2857f01bd0126084810708ba111403f804921ee03c444484b321fa0134004849f012e131426390fb031643fc796863113861b0c22186790d4d037e004849f2602013404b83f501be1222084c04d0012127c04b930107ea385c2c28f41299d041e0268009093e025c98083f51c2e5384214407f809a01fa06fc3bd1c2a4fca032c3bd27e501660198feb006b0694016c107005a2a2c0838efb03760164029860319ba223c1578e96805b041c66e810700ca0abc77d81bb00663fac01680e320de037c01a806d0922125487c83f50f7643ec0e182f72121041e0dd805900a601fa02cc1bb0362016203fc00908be01ba02cc0df00b2019677d8cdd111d0166157800905ea09d2016c0331fd600d402c8efb005a43e424a8cdd00d900b602c8efb0376030c0198feb006a01dc87b8cdd12ce01b43c08789249a20ec016909100ca01fc87d81b3001501fe01980c300ee003c87b89670f1220ec25983f50b8e01fc1ef81ac80cb424400790f709a2019487d84c5243100b60dd85c3005901660dd83ff018600cc7f5804708be05ac8488159205643dc02c90f907ea042400781068213075401a84330212124448c410781be030c2de85c121f613141ef906f020e13342688c7c820f00cc7f58035001201f40bd8bdb21e501662598059018600d4038849507e601f468d878f0f161e9c92c8013101a041ca0e830108e6145428c85d7266906ee06190f51aba344c77d87910f9a05ac0ac90912056170c60641ad8aaa06b48374037896600da06fc0df21ed06e60b5909081bf1b040198feb006a12cc06f90f5006f1264223803681bf037c0d8c00908be420a06fc6c1018600cc7f580351df6357487a8cdd1c0601b43c08789092212540a9883b21f2003c87b84b309b616f403290fb07be52cc83785551be606b4848406591320e240059090809336dc87b804d093e0024706930107ea144c0198feb088a117c22e852d1df643f4217802f019212cc7f38069010e1e0406f92390372012481585250315003e289800900ca111422f845d21ee3bec87e8e0309661e0491c843d0882003c79681b9098e40ac29290fb0386205c848406583623bec29880648363030c0d890f7096600cc7f580350a2601a43c09239087a003c0dc902b0a4a43ec0e181bb2121070e0198feb034a170401641bb8a2643dc0d880c300663fac01a806909661e0491c843d001e002c0dccb4b236a002460f81b3212206de24e90fa80cb46247c881b107ea43dc2598513008e10a424880331fd605ac0ac909120563cbc0ea80650f1506c61fa851300663fac2228cdd008e36dc0b5853108523e44848815909223cbc815878f24b250720d6c0331fd6068c071878102a605f400481df03ba43ec87984c5199d06360658ca282eb038428b85a3036505a681580e10365051628b892c826b00cc7f581f703da07cc815909120de067c60640fb82d63bea068d4f71b8a104205ecc01025901fe2629481270a12447c880c309a900ce0048033017a059477d85bd1c2e43dc0688cdd0966032403f90f50a1e03ec248824709aa183441a878501e2380ca5b8f91218248442c18603059633ec33940fb80fe43d406480bd006616f40048e0d25e63e441fa8e0321f21e2424a814481a31534019407f817a00cc2de807f29ee371444d40bd817a03447c840d38922127c24184d4817b00cc0ce85bd01a643d40b28efb01f6424466e802d817a380c016878721f61f343b640fb842a00ca07bc1db249a054c1e28b1324ee0f3419f839507aa43ca069c165033a357477d406d9c0602f46ad4065a472493421e800f026900b6066802d1c061e0c3c392890f9a01f49418dbf092215b2000c1d9019a20d441b80010f0a1f3470194b708a63e4416f90c114be43aa019d0f702c242440a7902b03aa059477d8057019a019429d84450966307c28b90fb0066014422e806d20de01cc07887cb24ea02b487580d31f22170c6df40ad801202b416890ff183243ca069c16500ca00cc22e80d281e33bec3c28e031f222a2c069c9430fb101b687e8efb00ca11141ef81f321f201b43c28e031f222a2c3ec81b714bd01b600488350fe202e426490ff05c20b4c248849521d64b3c7c84033829e40ac0b0909102ca3bec60f851721f612cc06680650a76111400490f508ca00cca7b83ef1b9e18e43c087830f121e14926883b052e3e44036906f036e06ec1ef84a5116d01b660f85150a32075402b80cd00e603a4589876f060a175444a81750ff633541a4406580ca01b203fc009092222dc24c8f9080cb034c00481651df6031403290f500fe53dc3c4883b01e222dc24890f715620f22078d0f529ee1e2441d80c51f220a5c87b40d382ca3bec03290f5033a03446ae8f9081a307040e18e151c2e1d32053c32b1da9020617e8fb711cd0196069849100ca029c0b09091029e40ac0ea81651df603142a990f719ba12cc60f851721f6020474d83f707f20fd441590f90aaa384c1118e2503e620342dc88310992135c87f92411d75020687b84b3018a154c0598c7d01a2180c32e90c1296e1e043c1878524722034944808121f246241ef8f911c7641ba040c3f30fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f62017d4631e3d00b62369166801f07cc3dd8d3f1ca9002e70d8265159d0026005909102aa000400581b8800340ac87b800121f200cc7f58efb005e002466e800f28e1002677d8009205643dc289851721f6337400590910b8e07b40198feb005e000487c90f707e612e406480690f021e2491c880d1076529c712847309ae1a442aa8fdf21fd0026004902a801f207497e91b50f12027ca0f40098922000487c800b2122002424a84931f2243d40268dd726021df40ce906f001e032407d400f83b600cc7f580e121ee002c848800121f2003c3d592590f6e1fc40be855721f607b461184c921fe0b4c03f400f80663fac070800121f243dc25c805d0016424403a81b321f607b40b58efb19ba00bc03480f70f01002e0198feb0012002c0ec8059019a17047c8804121ea003c2488e0d033a08143e5925921ee00b40b4400f80b23e44007807b00ae00d203dc00b0b82033400090f90976076403a807b01461dec3e3846a80f701ec8158097005b43dc016815919b900b600090f907e61e1493980cd00663fac3d9802d183a3bea04bc0591f22010487a804d0016170406681d9000243e400487cb106a081410491a1033a0b8c04a807f857a43aa03dc00b0b8203340ec807b00fe49643e5846a80ff00cc7f580e100fe002a03dc0331fd6038400585c1019a000487c84bb09b201ec41a407f836643da03dd0f724b206ca020c00f00b23e4400585c1000243e40688034801f43dc2228041001e43d2020c00121f20fcc00585c1019a12ec24980d109aa3bec41a802d24e61eca007c44500b23e4400585c1019a0764004845f08ba03c43e58835001e0812016c1450015003e0ce80d31c19002e87d800b001e016466e89171f21003e0198feb21f6010477d802f018a01a43c4883b0f02054c9268785001e000487c90f70972017403a80591f220134016902b01c2075492e83c500f607cc0fc906f21e60f343d6402da1f6003c02c8f91009a002c016897921ee000487c84b907e600cc7f580411df600bc06280690f0248e421f871b0f1220ec3c2805d00ea002470a8e1703ee01ec0e9822903ae41bc87980f524a230641b390ff165a1854014821d0ed603940738b3f09cd01ee00090f909720fcc91c843f00ba01d400483c5015a02e487584c921fe1a5c03f84d68083003c0058009210500d648b8efa801f000487c90f709720fcc01690f50082003c4198783006a10fc02e807529ee033409e8efb12621b04306869708e1010687a800121f243dc25c80331fd616f4066849301a2135477d8833106e4a243e68f2f1f220cc40ce8159181a40aa01ac02d000243e487b84b9103249cc41a800f0b7a033424984d4801f000487c8827001d00b687b800121f200cc01a8fea801743dc00090f900663fac222802d0a9a002c01ac5130a4a51c404c902a805b111400090f921ee0fcc25c80331fd6002422f845d1df643f4066802f00d203c43c087cb247210fc79684e90b8604d2005d0f5000243e400584631df653dc3c0880d001f16c46dd400ba1ea000487c8493019a111487b90fd001641bc0f9800f079220d44199273104e0f046dd8f2d0aaa3f7a007c0090d8613a487f400b800243e424980cd00663fac01e83f30972017403a80e3033e00b47c8800f1b22002c87590c1127217c440788290ed619e410e82bd054d003e0cf81d3019a01ec41b400b800243e424980090792364436090eb058e0bd2000c0331fd6002c8488001006a3e42000d0f700164244020849100663fac00790f5018641bc03981d3033e037c0838001012e002405c81f921e60b6416890ff21d61a2415e8ff5054d041e0198feb00164244061906f033e074c0398001012e01042508491001e43d4004931103920edc06f80b903f243cc16c90ff0d120aa206fc4470966017406688ad0eca33ba061c097001200040f980b88003010400790f5088e12cc0059091019a124487d810703b2170410284d5033a20d4000927301be3bea04bc041001e43d422384b300164244066849100663fac262847921f6041c0ec85c1040a13540ce819f106241bc1c492a9205501060059091001e43d40198feb0012033402080b7095e131426390f721f6041c87f844703b21704102819d033e372c04b906f1df6005ca7b8dcf000206543c088990aaa216c34a85a08083002c848800f21ea00cc7f581090082144c29290f7205612cc2238d43013346dca0e4041a1ee042400580331c2a030c77d8dcb01320ef402085c50c564fcc2b58e788083030c77d8099055e372c02084b300ba04240059091019a00cc1ef906f0c5601cc0e9857f0b66122c0fc90f30d124b3c87f90eb05b21b1482a40c38966003c87a83ef00ba030c084858f0016424406680331fd600f423394f71b9e1e0491c815303d61c6c0bd85bd07be41bc03980e303a6067c3d2817d0f5a1dac8b784e505fe17548e7417b801e43d4a7b87870f9a04240059091019a002409a80b88213002c84880cd001e43d487d81d90b82041c1028209033a372c77d8455000207a2083d0f7001e43d43e5878529ee3bec93990fb01bf05140f540c3801e43d422390f68093372c48a8098801743dc024800a80ff124496740498092003c87a816b1df653dc3c0924d001206cc0db404980663fac070800a801f00cc7f580491f22003c87b802d0186) (q (ReplayFast.packedGroup 6 0xb0c7a385690491040e08485c70a86176c30480871a72059c07c8667039a163c38293f30d9e14dc39e8a010c360e8c1d38d8504921c2c081411380d223ba084c693020f021c36840fb810e157207cc0870da5028e79a84bb1e65021e2a680a301f2176c043810705724bc2043c5db010e517c71c40878a6e028c04387050a561d3c00b80f90bb61cf42de865b0d964c0c4268803054228048e9931905e203ec05d8579103e0ba42e5839f0746163c2b382990e021444385872d1f8e0cfc12481030c062e0c72b8c3d1622056c0eb820516ea1f2c92c879702664eec74e41038696182480f899d132a0ffc03491cc810f006439e870502060a9448a80868207176c30482b90549021e3a780170032028c3828dc9010e011c028834b054a0aec40f93f303320a6444285c9049103e605185370e7a1acc08186670cb61b2c98180f90032005c00d81cb160a407c04380510f420a9413f8ebf091a14842af9383060e4a4c18d915b17ae40747b540f98206176c36588030a6e028c33486670cb64c0c39e86b30cf21c14360951302120a8418480df07664c64178922d0af20d8c05d85bb2706121c39680250716018c0ca92b3001203e45c1814f12f225942f380f313be0b5c03883c50f3e1e044318e03005e1aa2084c1030cd2028c2ed92bb020f18241fa8502820720bc051c5db0a6e1cf438294bd1caa1ac43658e390c0a4aec9048851057227540898053020602e4a3080db0cfe0c241d985790b0215342dd8e67237a36147958ee71932347c031944b06aa00740fd901f152a028a081ce550d9638e415c922c81f7176c2439383149a231207bc57901e316942e540e38b96224c80340c3802e009463a890081173abc789407d91d63132039c8e127920c7c4d7406d9e5a3d42003cae302c6001a010c08b00421cfc2be80df04aa04dc8dd40598c06196c256804b1d45008601081370afa008439f8a571172037c045805900da25bc014406d917215ac07140598afa008402c873f01be26dc0368073117215f409389b700fa407c1c9884d0c0e030c07280e784e20022072c2770685030e5a386cb26da0022036c021117201642be81270e7e037c4db807d203e0e4c42693a5011601b467e827100e618246c581bf005e3fbc23c86be80fb01cc679406d8afa1cfc06f89b7004201640938b1714ae22e44268393203e01f403680a30042016458b88b900e6181c21a860881473b7c7678e8f1e2e0684034407d80b215f4010873f01be21341c9806d095646bc2788dc711724a7c25685fd0846148c277406d804222e42be8127203e295c045927b1d9e01b48d792e5093e1824039d29120e901b6045802114ae49ec76f8b1711723c5c034819f1d4e47ac90840598afa008452b88b9011600a401080e7083e378c2be80e5061e1cfc9d28705162e295c45c80df0116155423c896f1b5e127c405929f0bfa10d43808de1073e0cfc1ca86c109221afc36882a700b2036c01180bb1ec2060c2de82bf01460d6c7ab806d040a1f2c3e487cf0f0a1edc41d817f00e601f4a3a84b309b101f601882771a6e3d9a039d06d12ce3b22036d4cd067e0afc061806d182a417ca65807300f901b6018827721263dd4227806c81873bac7708eb71d8e0b6425b88a68147018c00480c3014609dc76f40a380c609dc7538ecf01463a3a073c0210afa1cfc9d288b901be386430484ad08f225bc3778bfb23d602e2072c02111724c0a071c57d0051034e3f4875d13a2282411e8a7680fb503403e8f8f1f0a3dcc16b8ff68187422c8358f871fc2028e0e98432805312a48f588b08043038c1d18749005212042be80d30186202c010808b08f21cfc051854701ce0a9c91692f901ca150c2dc40e78e7e120423c880b0da2187c35f40a381c60edc01484810afa034c010808b08fa11e405180af245a0a9c00c8095020600642be842d0959028e2be80e30e9200a424080d30186202c010808b08fa11e405140e58e4e1c8c33940a38e7e0a9c00c92f91af202e42be86d101aa028c25640e38e7e30a42be80df0052120404580d30e9a1bac0619465280611e405c8cfb004236b423e82a70032008c09680a3095a49ec06a8ea30cc6038c3b189cf1ac637f4680845529e9038e3f489ca81bf1c249d140c38e7e030c2b840d38e7e0e9c2b5874d0e1225ba010c08b0052120415382371b5a11f423c857d01a6037c32a86cd0b521b4c35f83690c66008439083930fb1037e045802909020a9c23c929f046e022c6d681570c65034e39f8b73018725bc37493a280533fbc2be808b0052291c45880290afa1cfc3a683a71c2613ac37883a301aa1b4c252845d13c102b64e780858ec61fa2014cfef0dd2285c7098191011615f438188b1094a035404286d3015a52f415180291e9e19ca056c6d30e0e0a9c01380a388ba10b2045c57d0e7e0ed405680a3031e1d3400a80c3059a022c27486d08187028c1608fee814702b41da857d0e7e11e4061874d076a1bac00a94650172022c05140c3815a11e41da831728ca02e4616808b059a15f439f93a506a64232056c0ad0afa1cfc1da8d030add02b6150835312dd028e1da82cd095a0a7c6e4409f861a300480c409980c623e204bc0630eb62ae203fc35d18bd01ee1328a2080d3267421b898080b34c6491680b8808304144d3403589c624d2019cb0906fe) (ReplayFast.packedGroup 6 0x14165805480b3000469a8583000a1c147b2874d08ee024c02aca5f00b21b4a000c5c90001012e02a8b0b1ddd000605a80010cd23cec301804b0186213446b816d1705030e00080b50096030c3348f3b0c06235c54980b50da2000407f86691e76180c9d2832d1711030e00080bf800a192a05ac0010e0a172436980b523a60b1410b874d245220bc05540b58da6172400091d3009f0b1404993a48097199c02586052316013c91580ab098e530a027c6670b921b4c06d800119f60b14178404b8cce000437a85c90da633ec16291d280930f5c4bc829d00fd00062a78005042a084400080eb00920ddc031809915c60c6c1eb854d02d6171c29b854302c21f4419c901d0dfe1bf46d98609089226941bf81fc80931724025800101d60844024854d02d605b49f883d909863c4a025c00101d61724024831b0716058472f40498e82037a000c001109a1b442e38211043208540b585c902da14dc0aa854302c2012c8e988b9000a1c1410b83d900760dac024404b909a26849d286cd0cd218e436888b9000a1c1405a8217185a0b2443a84ad032e0ffc02584dd0ec6227c507883f0261012e7a3814d0096013a024c127009102d64b088b08003171c1088219042a00142e4854d02d605b40aa8543000202d4458884d12de26841df93a4816b000445c817925f604b2000c8b90e0a0d2c506901f016a085c426826d07b22684000836b274a099408840b585e2283445c809f84da09d2030c0870b1e001438285bb2632131410b80b51c96174c3c68061189a32cc5ad84e50ea501862e9869b138e018446740878e2a1c6c64a40718bba1822027c80112c9012e08b81af0346242a024c2710636142a022cbd1175a2e840308b7e800f51b486a4005800a157402491d3000b001c00287050b064fcc8068007008a0bc4024c705000a160c15d93f2808b00142c184a9090234d48ce9409000e0bbc00284130846176c68587050b064fcc39e853501c6007c04f8315077d001e00286d1000e160c34484a8801b3ad408b81a1035d001e00285db000e182420986d30cce07346858d350d9e1c142c193f30e7a245c24f82c311624c0c006940900420a9401180450396407c07493f0808b0014382858327e6176c00382c30da6199c0e68609093e22c469a873d001a5024007c021077d003607188930a460e8ca554007800a1b4c33381cd1a6a1c142c193f30bb61cf430191c3233a3634165804b012a11fca0480e3285e027c12940058bb6021ca3f8005001a012c022800701f609a454840078bb60014043801b28fe121c72a84f70bb6001400680530036021ca3f8487000e4ac4007874f0d9e4824022804b04a203744268103180e30f45c183931ea609f443e892b1cb5003e2ed8005001a014c302874f039a021c3679209008a013c0258251000e006c69c853728fe03ec08380dd1a7e09a4958884d27e22e0c1c98f530092003c3e040498c0a073469c85cb119a1604084887d1711003604386d109ee14dc0438d390d9e176c002874f06960064136901f0c12011c30381cd022610940268051000e006c00b80dd057e003c2e5857903321e8447780bf0211001e0038005049e021c2ed8609009a0b343a586930da1001e0438005049e176c304804d06961d3c1668f470e96011c00d8d39100a4bcc15086070e0a1cf448a801728fe15a400381ed049201c2003cf99017100160438d390d9e14dc2ed873d0e0a03e4333800d009201bc40180af01ae26442a18007019e0a840029409103e46e43048901237a0fdc809400591fa199c4c885cb02de05940ac874b0af20b341ec81971b1e4c0c426860306d60b6c0024007801a021c69c80f90a86199c4c887050e7a01243678537000e0d2c3018360800f00340438d3901f201bc33389910e0a14dc00381332812207c1df80871a7200342ed806f0a6e04cca048543000e030c97885430bb61c143048a0d067504ce00680871a7203e403780d70a86176c3338991000e030c7e386cf203e02bc382873d009214dc2e58f2b02de15e4978884d0c12274c1ff8995133a27240348bd71a59001e006800702de0782003c00d0a864ac4003861a82132f8c4fa898100f22fa406184211489040e69c8b0a801b03e404386671a72003459440cf819e03e4038824d0472021c382873d122a34e4333875105422c2c46a40cf81f201c4382881f054246e2038c0871a72199c486400d81f2199c04386cf0a6e00342c080710696033c80f40e991de32bc0d540cf8d9e2834136834b11de02fe21b878c80e3021c00686d101f217242e285790b0a1b3c2de860316221a3403892f10d12280458881d9180e482461e92b1244e02fc0b3827b170502fe60382cf00b6033c58892b302b60e2c5ba80bf1372395c43e827d068e24ac55240bf84923a0c6774071849a0abc04386cf2412180c61e8c070cce21345c181670726056c19f8b7504fa3aac6f782c11821003607c870527e604242e38103001a085c8dc400d810e34e436785370c06301c9048c3d059e016c0678b110cce073436885bd1402037460c8d3f1cae07440f981f707c62dd413e8347182201c42a180bf0412208429387cb001a03a43ab92a704ce3b4c21d8ba08207021c3678103025b4c0c13a41038bb618241a580f90cce021c08481cd0b8e1c149f98d390a86059c8de8103042e))) (q (ReplayFast.packedGroup 6 0x7640ef81e503c641a4855902301ea387429592a88023012c008802d001a0d2c301800f0d8216f402a80690da203fc047912304fa441a047c0c9244e01cea7b84551ab101a600680bf069501568af80d122c9012e006834b000a012a008c00d06960014008804b8c9650fa008c00d06960014325800f0016028c799802d001a0d2c3018f291e6a000477286c10b7a3c3406586d1092603fc26c8f011062016c1678010805b153400680050a86012c377860518b200b451182a6805b153402586ed0a860034377860500aa0ddc1ff86f31cce14dc2a78393188e00b44e3865909ba227c41f943a805b1c1402586ed0dde181c2a1854d001a181462c806104a6245402a854f07261bcc7338c4706ee0ffc11c907f0a6e001480f93c9005a28ac4d740558a9e15340258055003e1bb4379800d0a86399c62380630dde181c30291bd0016000400287050d9a023c0ca8069055e23fc76a81711a3e4e2404e40698a9a012c02a8543001a1bb43798e67188e001403440558a8600342a780050a6e153402586ef0c0e18148de8061024e3164379800b0002007c02a8a23237501561298ed502e24aa40a38ddd26fe02bc442831b1c1a3daa025c04b0c0a00342a1854d237a3164303805500e6024c8fc820e81271534025860700aa01cc9249393001a150c83f8e670a9e002c007899101261ed454d93050b6a25ac32c86131949024e3828701069a0e4a039c05506ee012c302800d0a8615348de8c5907fe41fc3038e670a9e1c140558701041e007c17d807280ab012c302800d0a86153403091bd18b241fc3038e670a6e153c00580010e0a01540558701003e029c0b8809304a621341578095061e02762a7854d003e00342a180610c0e08e483f800b0b7a1b4c5d3951313d6196446a4095800a051c314808f0d99024e0068605237a288c18386d3245a051a02ac04b0c0a00342a1854d00c210a483f86071cce14dc2a7800b00021c1402a8a23003e0274086870111563a4202ac00d0a9a46f400580010e0a26444268ed5134205c41af87008097150c2a6800d0dea177c02a90cb009616147a086b304a5012e2a68543001a1764002804b144601a2025c54d0dea015400580930a86003438286fd1b0a00141fe854f0da6544c118804a8127059c0a786f5001a1c1437e85430a9a01546c285d9000a024c45a8126812704042a1800d0a9a432c11c85370a9e002c20c809304620df44898be88127150c006854f0a9a14dc049800b0461024e5f48a451446027423d4055800a0154305824f0bb201a67d886d280ab153c2a6801f0a9e176400680530696407c02685dd0a9a150c9798537000a0ff42ef800b000201540b892a904da0afc0164055801a014c1a5804d0bba15342a192f3002e176429b8e670a9e002c0078001000a1c140ad85cb0e9601541c986f5296a407c1fe86c9005a0afc0f894c4805b27044d1898b130201a4323802c80c3517c3034055803600641288a9f263a181a005c54d001a1c1400580550c0e182c37a86fd0dde011c2a18d8480ab002c2a68f8080171534002865b00160f8456589fc8017196c333800d0696407c2a68917001e00042e5854326b21d2c0b2853702de0cf400584610b5a46f405794c5109a274c4a28069127608f4869400b801e00042e5874b02ca05bc19e8159001a1d0c32d86670696407c00294530a9a245c38286090df61bbc1229473109a002c004404f84f23a2a014cf8d1f2e09dc74c400f801a001473c804f0a6e015404a80930cd2196c03081f9011e02ac2e2827f0da22134007901f27e21e340148437228d01862e2853720520154049865b0166003c04a901f001a001473c8705042e01841ec80ab04fd02d618785e8812714dc0498055001a001473c8705016e07e4055929f1e9231ca04ac66700aa14dc00680051cf2024c0fc80ab012a023c8c540958cce003438288b912521c842a58b8d1fb6093c9c98541069e361202ac0050a6e16fc04a865b00a902ce81486d0812b14dc2df86d28127502460940558da2023c814404f8a6e1a3c998800f2316150c366865b203e1a742c7800d000a200430880870f1a10dc8e68401119d00a680f8001274a14dc0b380610f1a07cc916843705923dbc7a3400f8d3a00340028e790696003c4288acb0219003e006834b0e0a003c1628c72801f4c649168b48801b000469a8583000a1c1400686670a96462c05986d30722132439b86bf2726526c1128fdb24920d3c0278c75298608ba006c991000234d42c180050e0a015445c800d1eca1d3437a80930c1213d4014400d80aa2c5c0008d351172160c002800d23d602d404a927b0052006c21184c5091e09a4010800f01d61a1c1ec831b1cae4fc2007c005000234d402a88b90b0602d4014800d23d6131404a801b001e123a05ac00500aa22e400680011a6a0b2447d86d080b32d6c6368357150d003602a88b9000234d42c18005095211dc2628269001a30b402c400d80aa2c5c8ce80011a6a001423b80f71172160c25484c5253e17f421a802104d2108c1fa8daf1016003202cc6bf0da1003645c83d9077e03ac448872d00c60e2c9f8800d110901560008d350b06001438280590e8a0154254919d08ee0fd44058daf098a1804301805304d200843698c13253e013c9028d77077e049c18d83331ed6221202ac0590b06) (q (ReplayFast.packedGroup 6 0x2fcc1c686a12809028e57480a30ac232cc02e8bf307224d0c653826501cd028e1bf8bae80bb230c05187210a92315406093790cc2011448f8c9f00ba2eba060ccb10a9e0302051cca70146327c29e8c770a9210dc38d80dd18a903860518c9f047e329c323853d0a9231dc5bd8c548147329c0518cb10cce4dcc29e827115d2276463b40c18eca3272051c767175d010e2a5804280d70ee41c880c080bb298c4e3855117e6101402e8ae926f214f465388c118ed017632982411416497c3f98cad10de00f47a28ca680871da464e401382ca004c03580d7214e036488e89171f52400c021820b1bce1e443e680a3226605648238d7b1bdd010e88e8fa9055e0ac47ee90d6802701bc02189170026400c0b5820a802745140839083227a0fbc02e806f0086400c1f090d70056245c7d484991a26111c3c788130816056476d823b01c2004a089ccb504ca2baa088cadd01d22962086d30b1da104261f0898e820f041c3b181070eae23da083c10711e61d7449941078a9e041a04dc1890135041e1cd88ed0eba248a081c3b30206407c1c68ca9114a0a540818c1b203d040e3b1879b17663df42a7901e81f707ec03187330db21b5499640f9997a099457740f781ca00ba027c71913f23252014c029009e3a241428f84809f0a44027407b80f629e2078c603251503ae120840706421fcc3fa886f142103a6132837b0011038e6468aff18ca13841bd893681bf26fc0828c64802300444d440dd880a0f4206dca1d020a254a06ac75d173503462e09044819f4aeca74864a81970ee41268334818f099456340c585d60b9450140c38b9e282c12086412659030638f8008817f041405ec241064a1f5450387f48167090499b40ab8e6e2e9a053c0bd1ff502061bc80808147075c0c6409d87ee0d1201cc6ef0071026e1898468812b018c55440878e1e021a049c0631f89023e0318c2a80731b9c45a4037807200da030c7410bb21c147f3806109e60c3c1c2407590920a0c7938281220901ce3ae8aa280d32af45608b6500022aea033caad0eba2bca02cc0530c15015e5768cbf07962eca02acb6313b22e5a029c2b90da5012e36b8bce808b26ac45c403d8cc23d7a01dc71b0c8e1862016c06314662ab41c18a1a804b090c2e882ff259a33240d487f30fda00f40e38881252a43b4159867d0d02345c06081a3092e0b6425e81dd24fd00460828bce801f0e44a0c400d9e121ce4788400ba93218ba002c583042d00060058579000203c42a18005001615e439f800d1d7e037c154400d804a199c32d8011203e00b4006800f000a002c382863911c215e44268045042e233c043803b135e10043c68cb710861efc02c4045909a233c4d793c90802502c11e8a2a8077319c96c89b516a500b6012866700222502012c54d00160034016803b0af2003c3828f65008a009400d91811cfa432c1d9821723fd01160058579001a00b401d856f0b4e001494f88b91252014c281403ba67600ea007c00b0e7e00143ff86b3001e0114025801f0d060972025c04b008a003c002800b0ffe1cfc3668d3916a2311ca2e404b801e002c006854d00590116007800b0e7e1acc00285790002172c2d382690e0a14ac1eb80110da64a7c6a9825727261c841c9831b109a2122016c4eb1ccd0046008872f1321004632c872f0a8600444cb8044802300341a5802d0bfe19a40088543000a1964005812700c60d2c97389290e5e1cfc46c85ab06c100ee0058579001a00040028cd30b9500b60068005001615e40088605290a00b42ee86fb125245e42b785a7253d00b630285df0dde1bf437d89290e0a085c13681271b861e641ba4011802200341a5860100a6180c2a180050e0a002c2bc854d237a3164733907f0c762b6c10b8252802300341a586010c06150c00585790e7e037c2a691bd1cce41fc7a6400b802200b400585430cce18e401d804593ce236201dc537001a0014005854d0696093401680110cb6150c301809b06c10046016800f8cce0732005c0050a9a00b4333865b0016003c006901f0022303c21b8537191d004680f85d30d361d7429b8044801f00b4333800b0cb6153429b81aa8017003c0068005001612bc24584b11b35002e01686670cb6004480f854300161534007800d0002001401d86cb00aa015c03a85f300ce301c034868d171230f4025815b02ce09f416782651d86248475640698cb603fc506826c80cf180c62c826d11dd015e005802d00761b2c0068005287e196c8928f33260609f4884403b8a8600b432d800d0002001436085bd0da200ec02b806900ce442406480731386441a033c0670c06270c13b90e080cf16f403390af019201ca033c0c50b7a01cc033915c80d3015c00686d10016001479980678c96514a02bc00d0a8600b432d86d100760004007935900161b042de807500ae3b9479a8f391e02012c066805b05ae1dec24a84931d263ca406a8e0c80af0014006802d0cce00442a685f30a86196c01d800b001e015c346910b0c0609dc8714057805a00342a1865b007600142a68667002217cc0338537203e16f4025805680cf443c13b845521ce180c8b140578cce17cc03380570d3e1a94674405780ae17bc03a86c10f3e1e74431886100d2166c355846d184901a6655869b0b41015602a8ee501963c3202ac0c7018a4272025c0010e0a) (ReplayFast.packedGroup 6 0xa609a8fe700c209b2010c001026a0ed400b802100523cc431884c90c8500a600b800100423d8409a929f016e304a010c0011de9005e09a8fe70e0a008418780170e820a1c37d8e6a804304d47f3826b002e04d47f380210a76181c30586fb0dde177401481190a52056c3ec4029876a0b340268529122251e2010c2b9026a1b4a00fc1351fce09b409a8fe704d604d430386050e823f9c0008705061e1ca462384ed1a3a03f4052924927a2154a00bc135002e014c3034017826a014c37785dd00b2007c3a087050bb21bec37e8017119600849bf8ddf032202d407780f50002106c58b8131109a04841c993c9167a256480040178dfa176402c801f002e1bbc2ee87410e0a1bec4658021005204d439d816f00a605b435e403b81be29f2010c127016a008446e834a805304d47f380010052093c30583ff084a1da43704029a03e21341da94791b3e0dd4090839300aa4ccc54040178bba176400f86fd00b24dfc1da86ef0df61d0409a8fe700021c14465802d002e357ca3c8d9f01de0dd4093803b0e76014c2a4816f0c162f3c1ff80290fce015c61d8bf48077407c5fb8c8113b22bc200bc001026a093c3058425179e005c0c1804707fe00b453985530f8600a406a84e1024500a60008a730bda00a4082831f05fa01a43238150805325f44cc89d912a1007e37e805926fe05cc1da85d90bba1bbc2e686fb0e8204d47f380010e0a39dc0c089fb031200ac127808d1bbe045430588cb003e0ffc67d92f3008e1f0c0da80290d7a29cc02b8bcf18de2b8441e84e323aa22fc2ad80c115e500a600081350c160ffc157803b0ed20c9c1cc87e300520764481403b979e31bc4218879110200ec3e9917b262e249a01dcbb316c62e5c099803a80b305145d586fb12de04d49b9809b00b20eb42bb409b8df6007c04d8dde80b31c1410b8145175604d400080590a8e16340a98b1680b31c140a2813517564dcc10b80010aa6143402c41538bb2177437792090c0211940a6c16f04b505162ec8135253d04de0108ded12dd04d6000935681c7316c54b40d581aa323206fc0df01c504ce307845082630ed43a08cfb00021632096d44b0cda01b2094cd410a9e2f3a02ac39300a9048e57687f91351046656595250c15045e3ab8b388223000494d40fb83f6018c39987630eae1cbc95193cf00022f1408c81112792090407d41118a6601b2083c7050ebd009608380248217041c4904109820e33ba081c107127d03ae264813a81471884660406d814601b4053c54f0215028e03693f1161601b61c5806300da2e0c08480a300be0594959920510b1028e72f816500da018c5c1406d80da0e2c18380a3029e0cda051c3b3237201b40a791e080db01b405192050212018c1c580a70e521c9439580eb174d028e05387290e4a1cac05180eb8ce619d480580011c460ca2051c38b06d6029c39487250dde018c07595250026017c36988da80db029c394838b014601b4136836a80db029c392872907162b8c805810300c60d9403680eb021254943698cf681d70e2c0318ba68147009c05140a787160c1c3848371014e1d041d98ae3165a089c69440a7a0ca0e2c18383710e12018c9029229021205c44d0812315320f9c8be40a3804600641d9838b12362be495980a708590266058923b1d81025e2038241006603ac36e86df0bf249c454640558222407a019c03306fe0e0404b8055205d025e02a8c1a812b02bc907877908ae084a047c3b904964b6a02ac0550a9a04a202ac099034e0154019838106fe02645e18b6d0ca6023c3848b91022e04b404a84e1012e1cfc73d881f22ee2f444208b7e812f026404a805500660e041bf8bc3080a194c05190850eee025c43f883d203e2f448ea94bd08ce35fa096c537025302649e741178ca600cc1c0837f17b20eec1dc83b312ee27c458f823f27fa2dec4348ba1279e4a5495e817302ee04a4051409980aa153c6b883770a9e4f44019837f0fae14f42a7803306fe3014019854f0a920dfc5cf80330a9e154408580979b2a2e64513408f812e023c336884c811f00cc047805507020dfc1bb8a35147a28a49e8853d146e28bc6ca8877107e289c2a48a2c812f0ddc04b93d11099025e04b85511099025e03182710066023c02a838106fe0ddc51a8a3d146e28a4329900f04ca4e5c517405580aa01ce00093ce80ab0004019837f00c60ddc9e88667201e09c42a880730eb601545d9407396de2f344ec8ba28067045c2a8803300c601cc56040338066025c3ab8098812f153c04b4033812e018c049854f0065025e031808f025a28940968117012e11140318377160e2ae49e88aff0c8e04cc333891f201e23fc13886ef15be276c3028437026104ce0318117025a152456b8377012e2c1c9e88aff15ee14f4202828d15bd04b608b8097088a018c1bb812d0a921d6c5778bcf155a4f4457686470e2a04cc575853d080a2b644a583d082670ddc9e880630cce247c80788ff04e21bbc4a589d70c0a04c688682e50502449ca928f36825b023c484802c822f02643ab80930131025e03187651751023e047811706f60e0c04b41178632153c01640dd8eb62bda060c5930b362b62051c06301822aac1c18a190eba028a060c38106fe01765d6854f00861d6c3e94043975e1584659805d00862fca051cbaf0ac232cc051872500ba)))) (q (q (ReplayFast.packedGroup 6 0x3d600a93e681df005446540ed802a2782075c0151ec9038e00a897a81c300545ff40df802a45da06dc01527e5034e00a8fd8819300548c140c1802a14aa05ac0151b0902b600a93fe815700549be40a7802a2cb2052c0150e99026e00a870080a715140294093802a085a025c72f19ae012c47140818afa00c203ac75700c2007494c40618ec64f642a18093008a3dfc09480610c9e02244828e5a80c31c343898ab880bb00cc8a282851e2d01662ca913080af00541914055899e0112018c0310ac20172021c265010100d6202804480631d740214005802a0012013c6171f490056013816f00b2005401880350da6394c00a8e31004e1c1437386e30e063334319828b00be37e201ac463004d00c672480450062111c7234031804e1d1c3828707008e109c21683f5122e12a2013c055153a00543688027006a00c42a680ea8063015c01a8a9d002a00c42c786e30dd61c0c384888703ee21341ba839300e9015e2a6802680ab14ec0134031804e2a7400a86d30cc64c0a013c045004e346401884471a2900c601380310e0a1c0c32486731a4900c63828707004e1c2402a8d0f002a1c143a487030e1200c468040558e0a1c1c00a8d09153a1c2402686d30da210b4312829b1a0a09cc6804027808a009c22a80450e0a1c1c2138054804f0114013845500aa0112013c069002a38dc38387050e8e2a7436986d100ae12a4026842d004e52bc04d40578e0e005471b80450e0a0fd450282892a1900d6030851300ae00d4a828d0c806b015c01a815b19e9015e030884f0a2614ec0ad805680c300d454e80150da21b4c36087470dd2029422280a7019201846d084b508ba36646cb94f70f021e2491c883b03d6226426d813d0792360c2c885951b3a126402184c71a62079c2b84061814e2a7400a86d3014a111436087030e1211740ad8155109a391c7278dd300c253da053c03519ea1c0c384815b109a3432052c0350e8e1c0c38380a519ea3c0c2a940a5808a1d1c38187070aa6172c0aa80ec80ab39842278d14806b04bc4278a9d002a1b4434786d30c721c1438480550472095484680ff014e02ac0528035015a02d4381870914b21c1c62780151daa26740828cf11ad609f46b340b5802a1b4435886af0dce1b8c37587030dd2376c09080e3120d02b63818705190e271464740358e061c2446487052a221a3c01a87570e0e12fc0f1870918a2296c3b08175012d00d638387090eae296c613808901f6314436b899f0dd2227c451883f10a651f46488e51006a010a055c0150155029e00a8a9d0da61b4402a80ff014e02ae6908e3d04fa389a053c517014b005471b8d19013709f470f4055953a005436886d30136189402a409ba6060152046c0db15a502163ae812880ff317408289b280ab01544de828911e9015600a8d091bea09dc7084031859a02b200ac03100aa023402287050e06050c00a86591e7900c603f808d0e0a1c0c960808d006239b469289171596026a03fc031011a1c14381870900fe19cc3248d251cfe0364037801904da38ac7368617203e279c0b78e5280ff023438293ef0e0619dc00a898d0e0a1c2412a80310e060292018c055011a0114a8187050e061c1c384807f27f211642138e6d092219dc2a986c1002a1b2c2de82551cde37fc04284b700620bb203fc08d00d3113c02240558e0a1c24157825500aa0abc04687470e0a1d24381870700d2029c06c8db1122e01fc6a589cd101204aa053c2af00aa021438287030e1202960568d00810b023402292eb089e3532034c08d008a01a46ab89172a1501a604680450e0a1c0c3848659139e34f448b91c680ab01a438282af00ee1c24042805900a9021604687030e0e540c2a987470e0a1d2438491d302ce172c0e78085084e04ac4e789cd1bf9021604687050e0619dc36586730e8e1b9c37186eb0e921c1c25684a90c6e0cbc9b4917d06a20ec2034c2af014a1c143848e0b010a01a2052c08d0e0a1b9c37187030c72050c3248f5f1b5a18ca04dc0450e8e1c143838d25088e398c213832f155e011c10640938eae024a046c54d29dd01d637587490e06390c727946500e901fe3a3863c80eb4f6418d40698e0a1c0c38489dc80c31e2441d889880b31c0c384884c80af011422795051c9101560698df880a714fc9e7404982ca05ac48b89d2808b029c5944007800e436200fc135003d00fe0b78012805308fc66c401f9fce093477f865f0c0d007600093cf002f199c9b985510cce007401f80171fb6097200ec66726e6007c00b93190cce011494f85490cce14f40228551003e04641388017245a0f6c38286c10bb635448e980291cce46f4a3080490c9a051c1c88075003a00cc055401da99a00cc00e8009152a0b5478d81031dbd00a600f80170cce01142a8811904e248b41ed802900ea0e44a3040298cce3ae46a883ff003e005c2ed874f1c72152429e80450aa2046491683db00024bb448f83911802043c37892b3044600a42db40498cce38e400b94611dce4ac2014c04900fe16dc265891d04661e8c2f086510b22038200fc6670da5005e09a80290bb6005c00f4029802e04d430392bb0da5005e09a80290dde176c39d8391002d00a609a8607049a00861508016803f3f9c1564017802e008401480530dfa0c5c6ef801e80a70ed409a8fe70002190c26485eb04d9) (q (ReplayFast.packedGroup 6 0x1f659888070c6901e672080010052300c042814d0b3a033c08840778246049c039823f00f24a3c03e8077279e46748d283ff08ce055c946407980f204a4039873d01c61acc9e740e38266049c11f811d01c602140a690c3279e21a494a81ab1db2033e2a6806c810b52f4233817f02ee38a442a86a310ce00d40cc85fa80fb049c11f8129056a1f7c3ee886710f6430c946931b029a285401a4079823e01ce0908073180601f404281170256049c0718ef70286138411f8079080e043494780cf029a173c3208d46819f52f435184670936033a08bc75d00fb04849008e4100fa01e4537811d05ca1da408b8001180600a40a38a3b056e1f7c36d8e6882435084090807d023a480453782e500e6300c0148be502964a3a090c073135e300ca108121035906aea27813282430eec0d5833f13ee05143ae8139047e2f940998407251e0c0c09041ad8eba246c76c41ab8e824e9407041a982ea036a0b9d19302e104d62078069228641ec2ab9140822b03542cd8f82809f068c0348f1c8043007c78a8069226d007e0d281a11e2d001600293cf02ea024a002c00502e60a84947801f18060ed43a081150272174498b93cf1dee220c6a281350e3900169518005076a0ec417d9389003e300c150928f0ba21d049e78ef7022a35140278135027211b462b401f80424f2400f92a280430c6401092a2824706a49e740cf8252048c27f4087a842053406781ab035e06b420384e30b9e1d2c320882d089621a44708ef7028604048ea8177010e156c1e1859b05f60c0c19b838b022106be9e78583027106b69e78581135d06ae0ba93ce81c34f3c0708c028353000460140fb81f6041472041a78336066457a41918336064457d404588b601120d2c4470089068e226804483431154022419f88b201120cdc647008906663298044832f134c0224195886e01120c8c6570089063e2aa84fa831b15540cb418b8aaa066a018c571006106262b98030830f15d401841818aee00c20bfc481006105f60c3803082f713e401841798afe00c20bac579006105a639f803082cf00cc2b1416380664fa20b0c0331341039601980e4811700cc045415b8066142a008c01114e500ee3ad803a82af10c47164153946e2ef458c8563178d054639c90a2827b1da407e40eb89c617443bf88070ab1033e6708132818317e442386dd14e1012e2668044800b4f3c2a683b50e8235140028001027a012c36986390002300c150928f26622e3a025c3b501d600c43a08d4501820014000804b019e02dc1e981f503e207e40a8884d0726054c0ab810f1542060c5ca817082af153409e4153876a03ac00282a10915054617793a10555033e00083db019e0ed406080050002300c3a08d45054205449e440cf876a15ec1c580ce82a3090494788e1135e1f1409c404ba79e48a42e480928053012c014404f8096013a0a6c04b203d051e0258372828b012ca05414380961e3209ec04b139904e602588ce826f012c18d40918096024209ac04b27f504ce0258b1e8257012c5bf4127809627c208ec04b17b1045e0258cca8223012c58440fb80962a1a071c04b12ed037e31f804480e3104c038408980be053203ac58301b501861728ab480a7266c4c9404b8e5e4f3c0888f7f00c2012c03180de8097012c029808907e207ec07d889f10d601d408b812a80eb018403a86f729c2014a03ac06101be038c02980750a7e4f62071c0530096049c095811d0266038c029804b024e04ac07d889f10d607eca5f83ff262a090496c413380a6012c093812b0b120194030412781f6227c43581fb0112014c08bc2390bf6100c2a3804481c702240fd80fb113e21ac2fd80530806011429f931f1179014e030805301bf049c9ec80150271014e39789af03f603ec44f886b00a608e41ce80898ec6012c72d405381f6227c41f8f59008a014c09a803080a70184025812b077a038a025c061011207ec02983190266045c3a083b5061e04f494d80df026e506c025413d80c2161c08bcef7027a1d5c08b8061028615f439f82af0ec646640524143811203ec44f883f1eb20114513871100a61fbc435889d03f60bfc96981010286174498a87630ee60ffc26f88b30251050e04480fb113e3d64022883f144e04cc39787630252150c468413d8ec603f208bc08901f6227c3f7805327ae045c3b085431981045e04480fb113e20fc7ac804500622b9408b41338e5e04cc951413595ca4aba099c72f034e3d64022808901f6227c41f80610e5e4f6444b803115ca26ba029d37700c20224450808903f603ec44f886b00c24ddc1dc857b04724c7c09980752846040402980fb113e20fc7a7803123b631a2099c06126ee0ee404481330af617944504133a6ee01d40308089081a2282098c56f00610186098920300c2246c099806100c607ec3f2937680c317b403041338bda227c07d80619eb20182098c133087204c49bb4133826204e407d889f0fde21ac0fd80630e5e17d436e87da826304e407d889f10d607ec09887630eae27cc9918bd2826301d409c80fb113e21ac3b1929b0d461d5c33d412f867e0f3c59a412388020112090ce07072d04669d38030822b00149e7410fa27644e42ab90788207090c19240ffa256447c1f490a881fb30142a79507174101d60368074802b00545df40f1802a03c2032c01500c9) (ReplayFast.packedGroup 6 0x73a020c149014219c47e8403b81d2041a01bcb550171000e7ff8003006e3ff200fce65003d008e1eb80f6803f00ec039803b003a007c9a2800f1dee01e40198271001201ec07c802302ca05ac03e81051fa6080407e851d1569008e1388ef700760184019801d070e008c0b98a8b04ea180c01040238066017401180ab0041008e019800f0306008200fcef700f200ec030804100e6010c0b2838700660184039800f003e00845398bcf0106060c11c8023015609bc3ec4043807600cc03c8061008201cc77b800f04e200240cb8a73179e52747ff81a51f7a252a020c03b00e601e40308033001e09c4004819714e62f3c082949c807700cc03c804100c23bdc01d803f179e01fc28e80d50086066c03a8c88808703f402180d4807f003c9a281a714e601d406e403b80c2010403c82710023002477b800f007600449a2808d034e00d401f913d1a1e1f6201dc00f0c7200449a2808d007629cc01a8105016652744a7895b1096065438b851a8077287c08289548023099401d80108083032c03c80bb0c72030477b804100fe04349a280dd81ba2bac28e8c7881bb037428e813c821b01d49a2407f801e29ca029c00f01c62a12020c07901c6032c05d80c1001e29ac03c80530082065c03f405380f23bdc0869345006a0414029897512ae211c3fb89fe821b065c5e781051709041e89581a5225903de004815b01ee247207fc0ff222a0f8c85041039792065c5d940fb86e20dac187922881d304bc1e78ad0800318e40748069000103c600293aa81d716442cd801680d73c3c0358e9a8003054400040e996f20002072d373000100f601e8000801b003400040e3a7a20002005c00b000103869d4800081b70a4c00040d7927a0002067c7250001032e39080008187197400040c18cca000205ec661000102ee39d8000815f0e3c00040ad877a0292018c031030e131409d40478742011c19793ab1a9e4cba055c0010e6a17f40564095832e501a048c54b0001023e3b480178002243c00b8cbb033200042a48001010e29cc2f1890f002e32ec5e78035011e090405f89b100ae30dc1ce887110e621143fb831d0dbe13fa047c001121e005c65d8bcf006a021c5398cc10002005c65d8bbb0b5e059c65f803d1989021e0008391001d01f64ab80e9137501d60198035017901060208bce80db30e48df406b8bfa041a027cea700d23ffa022d13f034a451a009d1030001003e0008079008a00cc00085510026013c896804f0026003c0348f12809f013c1eb405f84ca0452009c001002601e4022c12d121d004e0008045171a000403a8013008a005c02f8033123a01b41799497049a0394035406d808a01d403e801300da09c4019800904ea09f430180858342445203ec001002e057c335934305e601b60368a8a80eb00042a8800e80e72e34000406da05a361c1374013808a004c492815f0196269403640138002011400b805f00660bcc3d180131e1101b60008045002e017c03c806d04650116000805f00f2011448e93d1121d01b602581970ee90116000853d0002018402f89470a920a7438d860d0f62173c0cc84cb006a138427f884310de208c43c85f7008a09dc30e40618aa2000202fc0010aa2013a02cc2e700c1004e17382e51035003e00783910001003e000891700260eec007811b02ba0f8404a81c48027013c009806f0032023c1524013800214f400080d7122e026405d80af0026013c39a81650a9e3d84039833920a2017c02c818d032605ec03a87ae80b300042a78f6102ca01b40ac80d70176245c02783d700b101ce000854f02ca01b40ac8917009e0f5c37f8db3015601660398f6b00b22cf435684bf0066002483b909f207e098c3b8405980da013c1eb894f12a2256c019805880e7013c036894900660122009c00102ca38cc000806d0672017c56586d30e7605643908073032200cc009407380da013c1eb8341033624740d186ac809f00041c892b302ca00041c8807300fa00cc027914480fb067c0d18001072200cc78b40798a9e000202ec0330012013c02e407380021ce4959816506120ecc3a083350e6a01cc03bc033004101d62ff809a80e7143c078402981fa2ec45568e7517650056539875b0eba2ecc0618aac800b00744874001a79e150c9518073005200549e493cf135e1d7403b800117de211c60187f700ea338400280e1028a03ec0814075a79e00047a18c0280e700a400a812926f601cc09993cf00ee20f442392950fee345c03a813680ef3bdc8df814280eb00046018073026600549bd806327ad01ce09480051dee03f42708127002a4dec01493cf0002300c0708243012222ec0608504805326bc9e780011806153401a40158052001401993cf135e01cc09c807519c20054947807702d205d413f4077a79e0004601807302723bdc5928142802b4f3c0008c030772001400a4075806600a44d7807302724f3c0008c031dee050c1dc8005023a04cc03a928f002b036c0d48015010e2384a5e817707d501d60008c0300ea09fc592816880eb05d42cd80ea80e74f3c0008c031dee050c27083b9000a292403a896902d24c1494788e10ba201cc08e81330e2e166c0bb91d11b720e2c76c4073a60a05a467081770fc205bc6dc402980e601dc0a2875d279e26bc172858300021954601802919c201f49478be500f1))) (q (ReplayFast.packedGroup 6 0x15c00293cb005a00f41208129006a06640068b211636537c001800a800f399412081290c7202f40608035002225d402b800d1639001600a80071cca003c9e5801504820004094858b00ae2c6400287f310de004c01a8199267a005c03289ec8027004c5e64007801e2f3400380138eb602445d940098d8200b2000c06100f20002003ce65025200d400793cb12e206640084001802a00b4000804b1d4100067328129006a003c9e58bb316ee02f401e8bb50002001c4b686cd00361a3c0cc8b22800f39940948105012d00067328bb5000223a409493cb13d2090c00380090a720404009896d0232330200acbc500f2339a007c00f003a01e46b8400f8032000c007801515721da403c8066802b183403c8014801f01849e5803501be173c120800e803b0074016401b82d2007a00cce652689002e03c8a7300c2002c3ae8a89156606640b3400f8c4e003a00bc03302a5004e0198024802300cc05f400f80660e92006c033169d00260198a2a800f00cc041400580664b32000c16d0001000e057800180f2004c77b8019001a0504030800301ca018c4d08e650042001c00085b1000a131421386710102221c25480f52631000600c814f00c200340318003009e00840aa813f0282268473280cf0012109c24880012312013425180ed013a0c3c00b4009800e02c400c814f00c200340318003009e00840aa813f01ca26840088e65019e00742fe8b5500121244038821b0002026c8c484a3031e062405281bd058622c2004ce6500c2316404f40078032053c030800d00c6000c027802102aa04fc0a080e513423994067800f0b72001c18780a70012109c05a801d0bfa013453980d70002063c025805502322f3c08289ac8013003403180031342018401080cf000e0c3c0538019028216e40a7804f02aa04fc73284910002462402684a301da357c05280d7031e0e9c0c44007801a00640a085b9029e01840318003009e00840aa813f0022001c24880090002080c026809d002d0006006806101ca018c000801b00d23c6c47894fb1d1d006e006806322863e942e094fa802f003403180291b86062c2c58130801300340308003002200640318021028216e4003930307b2018400680630042033c10d944c800f00340a08e6500c2109c62c801d002e028c136800d00c6002413a949707b2001c0ad8277078e00bc0814019801a01840018063003200840308e65000a109a00cc00d00c2000c0318021001a018400180e50036018c4d08e65019e003c011817100d6162c05281c1001a018400180e5019e399403189a1001e006c011817100d6014499783f51a660062011c00d004e008c37f80cf01dd009e00680cf24520dba00dc00d00c2000c0318e65019e0c3c1b8802101e209b2001c00d019e0564001830f00334c0c1b84003801a0564067800306de1be406d40038022479c90291f5000612440308917001a056401c908300de006430480cf04da0dc46d38063001200ac00d84a7074203841d586710092179c35d868900b6003403186d1008a0bc416b82af29923a140134003921e481403091f50022245c00681590072420c03780190c12018c136800900b6369c8f3816502d60cfc36080e107b2074405481f10092000c01b82af024a033401886cb008a03cc16b810902160342018ce6500c2003403186d10d161afc01886891c36043c4c28035130d00de00680cf01a5008e00680cf02aa03ea008c0051cca018400680cf00c6003c687829b01120082006c061006600b4071800d1dee09c40ac838702aa053c03c8e65003a003c01b804f002204640bc80ad04aa008a01bc02d01c6003477b8271001249440aa814f02b201e4732801d0b6200dc0e280112002017c01f40378042080c09a402d80f2243a014c1350301007e0bc80ac802f025400b401381c6243a006c00d019600a4009800d01c6007c03c80731cca2f3c77b800f14e600b4020803b00aa30845bb8ac7006e30ca01dcaef176e32e401b8c7e805b003c01682f304aa0db401d90c9018a2eda020c58b077a1ad40b080a48077003c01682f304aa0db471790c8806f00d49d889fe80271da40094029818202ea009c0131cca04a2009c00d005201840098ef701fa038c31c80c30eca2f0401a824100d900a6029800d80c201e40068037003a00a47328426805300a403b403780660104073400d801a007c2c5802900660584007801d015a015c12a8271004709d43ac8022801b007c02b801f005209c40198161019200241eb82f30116058c5458275123a1e8c338860304ca0164042800c805300cc7328079003e018477b816502d600dc00e8917008e109c007803b14e62f3c02180d91a0e09c408380090466044c08c8bdd01fe00a2021ce6500f2007c0308ef702ca05ac01b8917003a011c213803b179e06741f0806f003200ac137800902262f7482090a11f4643440ea823f1b6900ee025804307ae00ea021c917038a04640c285b107b6041c56180eb2286069489d4037922e071401b80d904e2026401980090082015c064920d265e0f7c67b804301f2425c3ad8a128087065c1198e86808301040218197018e30d2021cc3f04ca2b32020c04b00aa03e201bc917038a420c037801b006e02dc054818502fa0e843d480331c3600ea01bc06f003209bc84183e1122e00dc02083bd0d16) (q (ReplayFast.packedGroup 1 0x4f2c0948015000200241208005000e00b401e800300c200d40cc801112e617440b3928d0a722574434808110f6024c7bb8260800701847328001002a) (ReplayFast.packedGroup 0 0xc2021c00e807900021d7404740019cca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39930 : (runProg 6 (evenMask 217) (s39930,get4 s39930 0) p39930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h84 h85 h87 h96 h99 h104 h108 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s39930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7134,(R u1 Z4 1)⟩,⟨Z774,Z5292,Z774,Z774⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨Z2596,(R Z6376 u99 99),Z2596,Z2596⟩⟩,⟨⟨Z271,Z3806,Z7368,Z271⟩,⟨(R u20 Z978 20),(R Z5414 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1905,Z5800,Z1905,Z1905⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6712,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z440,Z4566,(R Z7598 u99 99),Z440⟩,⟨(R u57 Z1244 57),Z5504,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5974,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2964 121),(R Z6811 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z625,Z5000,Z625,Z625⟩,⟨(R u20 Z1403 20),(R (R Z5607 u96 96) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2386 126),Z6172,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z6944,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7194,(R u65 Z27 65)⟩,⟨(R u1 Z821 1),Z5324,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1756,Z5718,Z1756,Z1756⟩,⟨Z2643,(R Z6424 u99 99),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z305 7),Z3861,Z7445,(R u7 Z305 7)⟩,⟨(R u85 Z1058 85),(R Z5430 u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1959,Z5828,Z1959,Z1959⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z481 76),(R Z4670 u127 127),Z7704,(R u76 Z481 76)⟩,⟨(R Z1312 u58 58),(R (R Z5520 u96 96) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2219 108),Z6018,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3046 121),Z6848,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z5031,Z654,Z654⟩,⟨Z1476,(R Z5623 u96 96),Z1476,Z1476⟩,⟨Z2425,Z6222,Z2425,Z2425⟩,⟨Z3390,Z6992,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7249,(R u65 Z62 65)⟩,⟨(R u20 Z879 20),Z5356,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1790,Z5745,Z1790,Z1790⟩,⟨(R u20 Z2670 20),Z6532,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4070 u96 96),Z7491,(R u7 Z337 7)⟩,⟨(R u85 Z1108 85),(R Z5453 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1996 7),Z5847,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6756,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z525 76),Z4946,(R Z7748 u99 99),(R u76 Z525 76)⟩,⟨Z1346,Z5564,Z1346,Z1346⟩,⟨(R u108 Z2280 108),Z6050,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6886,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z695,Z5052,Z695,Z695⟩,⟨Z1553,(R Z5640 u96 96),Z1553,Z1553⟩,⟨(R u40 Z2463 40),Z6272,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3454,Z7054,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,Z7294,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z919 20),Z5395,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1860,(R Z5778 u127 127),Z1860,Z1860⟩,⟨Z2697,(R Z6602 u99 99),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z4395,(R Z7546 u99 99),(R u1 Z389 1)⟩,⟨(R u20 Z1189 20),Z5481,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2086 57),(R Z5867 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6784,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4977,(R Z7801 u99 99),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1381,(R Z5589 u96 96),Z1381,Z1381⟩,⟨Z2325,Z6112,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6915,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5234 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u64 Z1613 64),Z5660,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 Z2544 121),Z6326,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,Z7085,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,Z7149,(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R Z5302 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z5700,Z1734,Z1734⟩,⟨(R Z2611 u118 118),Z6392,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z288,Z3821,Z7398,Z288⟩,⟨(R u20 Z982 20),(R Z5418 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u69 69),(R Z5806 u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u85 Z2761 85),Z6717,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R Z462 u12 12),Z4582,(R Z7612 u99 99),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5508 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2164 108),Z5986,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6829,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z631,Z5007,Z631,Z631⟩,⟨(R u20 Z1412 20),(R Z5611 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 Z2393 126),Z6180,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,Z7205,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z5340 u96 96),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1760,Z5725,Z1760,Z1760⟩,⟨Z2652,Z6440,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7453,(R u7 Z316 7)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),(R Z5434 u96 96),(R (R u85 (R Z1073 u69 69) 85) u87 87),(R (R u85 (R Z1073 u69 69) 85) u87 87)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5832,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2848,Z6739,Z2848,Z2848⟩⟩,⟨⟨Z485,Z4722,Z7732,Z485⟩,⟨Z1317,(R Z5531 u127 127),Z1317,Z1317⟩,⟨(R Z2241 u99 99),Z6026,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z3059 121),(R Z6856 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5037,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u85 Z1484 85),(R Z5628 u96 96),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2431,Z6232,Z2431,Z2431⟩,⟨Z3422,Z6999,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7256,(R u65 Z66 65)⟩,⟨Z899,Z5369,Z899,Z899⟩,⟨Z1821,Z5750,Z1821,Z1821⟩,⟨Z2677,(R Z6542 u99 99),Z2677,Z2677⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4107,Z7512,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1116,Z5459,Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5851 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 (R u40 Z2898 40) 64),Z6765,(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4952,Z7757,(R u76 Z573 76)⟩,⟨Z1363,Z5577,Z1363,Z1363⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6068,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 Z3206 126),Z6891,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z701,(R Z5056 u127 127),Z701,Z701⟩,⟨Z1558,(R Z5644 u96 96),Z1558,Z1558⟩,⟨(R u108 Z2493 108),Z6294,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3470,Z7060,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,(R Z7300 u99 99),(R Z163 u12 12)⟩,⟨Z958,Z5399,Z958,Z958⟩,⟨Z1876,(R Z5785 u127 127),Z1876,Z1876⟩,⟨Z2704,(R Z6632 u99 99),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z398 1),(R Z4441 u96 96),Z7564,(R u1 Z398 1)⟩,⟨Z1197,(R Z5487 u127 127),Z1197,Z1197⟩,⟨(R u121 Z2112 121),(R Z5871 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6791,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4982 u96 96),(R Z7830 u99 99),(R u76 Z589 76)⟩,⟨Z1387,(R Z5594 u96 96),Z1387,Z1387⟩,⟨Z2334,Z6120,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6922,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5240 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1623,Z5670,Z1623,Z1623⟩,⟨(R u121 Z2551 121),Z6342,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7093,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R Z7157 u99 99),(R u1 Z17 1)⟩,⟨(R u76 Z791 76),Z5310,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,(R Z5704 u127 127),Z1743,Z1743⟩,⟨Z2620,Z6406,Z2620,Z2620⟩⟩,⟨⟨Z292,Z3830,Z7413,Z292⟩,⟨(R u20 Z986 20),Z5422,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1924,(R Z5813 u127 127),Z1924,Z1924⟩,⟨Z2826,Z6723,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z470 76),(R Z4618 u127 127),Z7630,(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R Z5512 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z5994,Z2187,Z2187⟩,⟨(R u57 Z3021 57),Z6837,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,Z5016,Z644,Z644⟩,⟨(R u76 Z1436 76),(R Z5615 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2402,Z6194,Z2402,Z2402⟩,⟨Z3376,Z6961,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,Z7225,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z5344 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R Z5731 u127 127),Z1764,Z1764⟩,⟨(R Z2662 u99 99),Z6494,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z322 71),Z3915,Z7465,(R u71 Z322 71)⟩,⟨Z1088,(R Z5438 u96 96),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5836 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2854,Z6745,Z2854,Z2854⟩⟩,⟨⟨Z512,(R Z4730 u127 127),Z7738,Z512⟩,⟨Z1328,Z5539,Z1328,Z1328⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6034,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u64 Z3089 64),Z6862,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z680,(R Z5041 u127 127),Z680,Z680⟩,⟨Z1496,(R Z5632 u96 96),Z1496,Z1496⟩,⟨(R Z2448 u127 127),Z6240,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3428,Z7015,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7263,(R u65 Z70 65)⟩,⟨Z910,Z5380,Z910,Z910⟩,⟨Z1828,(R Z5760 u127 127),Z1828,Z1828⟩,⟨(R u20 Z2681 20),Z6560,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4263 u96 96),Z7523,(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5463 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2044 40),(R Z5856 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6771,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4959,(R Z7769 u99 99),(R u76 Z577 76)⟩,⟨Z1372,Z5581,Z1372,Z1372⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6080,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 Z3220 64),Z6895,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z705,(R Z5207 u127 127),Z705,Z705⟩,⟨Z1574,(R Z5648 u96 96),Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7069,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R Z7325 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u87 87),Z5403,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,Z5791,Z1893,Z1893⟩,⟨(R Z2715 u84 84),(R Z6652 u99 99),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4462 u96 96),Z7586,(R u65 Z421 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5492,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z5958,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z6796,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4986 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1391,(R Z5598 u96 96),Z1391,Z1391⟩,⟨Z2344,Z6134,Z2344,Z2344⟩,⟨Z3320,Z6926,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),(R Z5245 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5685,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3566,Z7105,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7185,(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z5319,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1751,Z5714,Z1751,Z1751⟩,⟨Z2634,Z6416,Z2634,Z2634⟩⟩,⟨⟨(R Z296 u69 69),Z3840,Z7435,(R Z296 u69 69)⟩,⟨(R u20 Z990 20),Z5426,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u40 Z1937 40),Z5819,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2834,Z6729,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z477 76),Z4654,Z7691,(R u76 Z477 76)⟩,⟨Z1288,(R Z5516 u96 96),Z1288,Z1288⟩,⟨Z2209,(R Z6002 u99 99),Z2209,Z2209⟩,⟨(R u57 Z3031 57),Z6842,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z650 u69 69),Z5022,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5619 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2411,(R Z6206 u99 99),Z2411,Z2411⟩,⟨Z3384,Z6983,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R Z7241 u99 99),(R u1 Z42 1)⟩,⟨Z864,(R Z5348 u96 96),Z864,Z864⟩,⟨Z1779,Z5739,Z1779,Z1779⟩,⟨Z2666,(R Z6508 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z3947,(R Z7472 u99 99),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u85 Z1103 85),(R (R Z5442 u96 96) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1990 7),Z5840,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u87 87),Z6750,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R Z518 u12 12),Z4931,Z7742,(R Z518 u12 12)⟩,⟨Z1338,(R Z5550 u127 127),Z1338,Z1338⟩,⟨(R u108 Z2276 108),Z6042,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3117 108),(R Z6868 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z684,Z5047,Z684,Z684⟩,⟨(R u126 Z1544 126),(R Z5636 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2452 u127 127),Z6256,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3445,Z7045,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,Z7271,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z914 u84 84),Z5388,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1837 40),Z5772,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u20 Z2686 20),Z6580,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z366 71),Z4291,Z7530,(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5474,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2054 40),(R Z5862 u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2941 57),Z6779,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4964,Z7794,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1376,(R Z5585 u127 127),Z1376,Z1376⟩,⟨(R (R Z2316 u46 46) u61 61),Z6100,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6906,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),Z5220,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R Z5652 u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6318,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3509,(R Z7075 u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z267,Z3789,Z7354,Z267⟩,⟨(R u20 Z974 20),Z5409,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1899,Z5796,Z1899,Z1899⟩,⟨Z2719,Z6702,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),Z4506,Z7591,(R u65 Z428 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5499,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6807,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z615,(R (R Z4990 u96 96) u127 127),Z615,Z615⟩,⟨Z1395,(R Z5602 u96 96),Z1395,Z1395⟩,⟨(R u126 Z2377 126),Z6158,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,Z6936,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5692 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6362,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z7125,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z7135,(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z5295,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,(R Z5697 u127 127),Z1724,Z1724⟩,⟨Z2602,Z6378,Z2602,Z2602⟩⟩,⟨⟨Z272,Z3808,(R Z7370 u99 99),Z272⟩,⟨(R u20 Z979 20),Z5415,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1908,(R Z5801 u127 127),Z1908,Z1908⟩,⟨(R (R Z2745 u21 21) u61 61),Z6713,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨Z450,Z4570,Z7602,Z450⟩,⟨(R u57 Z1248 57),(R Z5505 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5976,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,(R Z5001 u127 127),Z626,Z626⟩,⟨(R u20 Z1405 20),(R Z5608 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2388 126),Z6174,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z6945,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7195 u99 99),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),Z5325,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,Z5722,Z1757,Z1757⟩,⟨Z2644,Z6426,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R Z7446 u99 99),(R u7 Z309 7)⟩,⟨(R u85 Z1067 85),(R Z5431 u96 96),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1968,Z5829,Z1968,Z1968⟩,⟨Z2842,Z6735,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z482 76),(R Z4671 u127 127),(R Z7705 u99 99),(R u76 Z482 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5521,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2221 108),Z6020,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3047 121),(R Z6849 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R u85 Z1478 85),(R (R Z5624 u96 96) u127 127),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2426,Z6224,Z2426,Z2426⟩,⟨Z3412,Z6993,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R Z7250 u99 99),(R u65 Z63 65)⟩,⟨Z882,Z5359,Z882,Z882⟩,⟨Z1791,(R Z5746 u127 127),Z1791,Z1791⟩,⟨(R u20 Z2673 20),Z6534,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4082,(R Z7494 u99 99),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u85 Z1110 85),Z5455,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u40 Z2884 40),(R Z6757 u99 99),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z529 76),Z4948,(R Z7751 u99 99),(R u76 Z529 76)⟩,⟨Z1347,(R Z5565 u127 127),Z1347,Z1347⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6052,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z696,(R Z5053 u127 127),Z696,Z696⟩,⟨Z1554,(R Z5641 u96 96),Z1554,Z1554⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6284,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,Z7297,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z922 20),(R Z5396 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 Z1864 108),Z5781,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2698,Z6622,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z4407,(R Z7549 u99 99),(R u1 Z392 1)⟩,⟨Z1191,Z5483,Z1191,Z1191⟩,⟨(R u57 Z2089 57),(R Z5868 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6785,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4978 u127 127),(R Z7802 u99 99),(R u76 Z586 76)⟩,⟨Z1384,(R Z5591 u96 96),Z1384,Z1384⟩,⟨Z2326,Z6114,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6916,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5235 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5661,Z1614,Z1614⟩,⟨(R u121 Z2547 121),Z6328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z7086,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7151,(R u1 Z14 1)⟩,⟨(R Z784 u12 12),Z5305,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1735,(R Z5701 u127 127),Z1735,Z1735⟩,⟨(R Z2612 u118 118),Z6394,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z289,Z3823,Z7401,Z289⟩,⟨(R u20 Z983 20),Z5419,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1921 u69 69),Z5809,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u85 Z2764 85),Z6718,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R Z464 u12 12),Z4594,(R Z7615 u99 99),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5509 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z5988,Z2171,Z2171⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨Z632,Z5010,Z632,Z632⟩,⟨(R u76 Z1423 76),(R Z5612 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2394 126),Z6182,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,Z6951,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z7217,Z35⟩,⟨(R u65 Z845 65),(R Z5341 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5728,Z1761,Z1761⟩,⟨Z2657,Z6442,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R Z7454 u99 99),(R u7 Z317 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5435 u96 96),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1975 u118 118),Z5833,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2849,Z6740,Z2849,Z2849⟩⟩,⟨⟨Z486,Z4723,Z7733,Z486⟩,⟨Z1322,Z5534,Z1322,Z1322⟩,⟨(R u108 Z2269 108),Z6028,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3060 121),Z6857,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5038,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,(R Z5629 u96 96),Z1485,Z1485⟩,⟨Z2434,Z6234,Z2434,Z2434⟩,⟨Z3424,(R Z7002 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z7257,(R u65 Z67 65)⟩,⟨Z907,Z5371,Z907,Z907⟩,⟨Z1822,(R Z5751 u127 127),Z1822,Z1822⟩,⟨Z2678,Z6546,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),Z4114,(R Z7515 u99 99),(R u7 Z342 7)⟩,⟨Z1119,Z5460,Z1119,Z1119⟩,⟨(R u40 Z2035 40),(R Z5852 u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2911,Z6766,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z574 76),(R Z4953 u96 96),Z7766,(R u76 Z574 76)⟩,⟨Z1365,Z5578,Z1365,Z1365⟩,⟨(R u108 Z2285 108),Z6070,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3209 126),Z6892,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z702,(R Z5195 u96 96),Z702,Z702⟩,⟨Z1560,(R Z5645 u96 96),Z1560,Z1560⟩,⟨(R (R Z2504 u104 104) u128 128),Z6296,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3471,(R Z7061 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3776,Z7310,(R u76 Z178 76)⟩,⟨(R (R Z964 u84 84) u87 87),Z5400,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1877,(R Z5787 u127 127),Z1877,Z1877⟩,⟨Z2706,(R Z6644 u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z402 1),(R Z4442 u96 96),Z7578,(R u1 Z402 1)⟩,⟨(R u20 Z1200 20),Z5488,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2115 121),(R Z5872 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6792,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4983 u96 96),(R Z7831 u99 99),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1388,(R Z5595 u96 96),Z1388,Z1388⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z739 71),(R Z5241 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1625 64),(R Z5671 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2556,Z6344,Z2556,Z2556⟩,⟨Z3551,Z7097,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7173,(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R Z5311 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,Z5705,Z1744,Z1744⟩,⟨Z2623,Z6408,Z2623,Z2623⟩⟩,⟨⟨Z293,Z3833,(R Z7416 u99 99),Z293⟩,⟨(R u20 Z987 20),Z5423,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u40 Z1925 40),(R Z5815 u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2827,(R Z6724 u99 99),Z2827,Z2827⟩⟩,⟨⟨Z472,Z4622,Z7688,Z472⟩,⟨(R u121 Z1277 121),(R Z5513 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z6839,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z646 u69 69),Z5018,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5616 u96 96) u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2404,Z6196,Z2404,Z2404⟩,⟨Z3378,Z6962,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,Z7238,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z5345 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z5732,Z1770,Z1770⟩,⟨(R Z2663 u99 99),Z6496,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3923 u96 96),Z7466,(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R Z5439 u96 96),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5837 u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2857,Z6746,Z2857,Z2857⟩⟩,⟨⟨(R Z514 u12 12),(R Z4731 u127 127),Z7739,(R Z514 u12 12)⟩,⟨Z1331,Z5540,Z1331,Z1331⟩,⟨(R u108 Z2273 108),Z6036,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6863 u99 99),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z681,Z5044,Z681,Z681⟩,⟨(R u126 Z1533 126),(R Z5633 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2449,Z6244,Z2449,Z2449⟩,⟨Z3430,(R Z7020 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7265 u99 99),(R u65 Z71 65)⟩,⟨(R Z911 u84 84),(R Z5381 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u40 Z1830 40),Z5766,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u20 Z2682 20),Z6562,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z362 71),Z4274,(R Z7524 u99 99),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5467,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2047 40),(R Z5859 u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z6772 u99 99),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),Z4960,Z7774,(R u76 Z578 76)⟩,⟨Z1373,Z5582,Z1373,Z1373⟩,⟨(R u108 Z2289 108),Z6090,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 Z3221 64),Z6898,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z707 7),Z5208,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,(R (R Z5649 u96 96) u127 127),Z1591,Z1591⟩,⟨(R u57 Z2518 57),Z6310,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7072,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,Z7343,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),Z5405,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,Z5792,Z1894,Z1894⟩,⟨(R Z2716 u84 84),Z6664,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4463 u96 96),Z7588,(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5493 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z5960,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),(R Z6799 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R Z4987 u96 96),Z599,Z599⟩,⟨Z1392,(R Z5599 u96 96),Z1392,Z1392⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨Z3321,Z6932,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5246 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5686 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6352,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3568,Z7119,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7191,(R u65 Z23 65)⟩,⟨(R Z808 u96 96),Z5320,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1752,Z5715,Z1752,Z1752⟩,⟨Z2635,Z6418,Z2635,Z2635⟩⟩,⟨⟨(R Z297 u69 69),Z3854,Z7436,(R Z297 u69 69)⟩,⟨(R u20 Z992 20),Z5427,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5821,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,Z6731,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z478 76),Z4659,Z7694,(R u76 Z478 76)⟩,⟨Z1302,(R Z5517 u96 96),Z1302,Z1302⟩,⟨(R Z2210 u44 44),(R Z6004 u99 99),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3032 57),Z6845,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z651 u69 69),Z5026,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R Z5620 u96 96),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨Z2413,(R Z6208 u99 99),Z2413,Z2413⟩,⟨Z3385,Z6984,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z7246,(R u1 Z43 1)⟩,⟨(R u20 Z868 20),(R Z5349 u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨Z2667,Z6512,Z2667,Z2667⟩⟩,⟨⟨Z334,(R Z3971 u127 127),(R Z7473 u99 99),Z334⟩,⟨(R u85 Z1104 85),Z5447,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u7 Z1992 7),(R Z5842 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6751,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z519,Z4935,Z7745,Z519⟩,⟨Z1339,Z5557,Z1339,Z1339⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6044,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3119 u128 128),Z6881,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z685,Z5048,Z685,Z685⟩,⟨(R u126 Z1545 126),(R (R Z5637 u96 96) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2453 u127 127),Z6260,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3446,(R Z7046 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R Z7276 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z5389 u127 127),Z915,Z915⟩,⟨(R Z1842 u44 44),(R Z5773 u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2693,Z6592,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z368 71),Z4294,Z7531,(R u71 Z368 71)⟩,⟨Z1182,Z5477,Z1182,Z1182⟩,⟨(R u40 Z2055 40),Z5864,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2945 57),Z6780,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4965 u127 127),Z7795,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1377,(R Z5586 u127 127),Z1377,Z1377⟩,⟨(R (R Z2318 u46 46) u61 61),Z6104,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6909,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5221 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5653,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z6320,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,Z7080,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z268,Z3801,(R Z7355 u99 99),Z268⟩,⟨(R u20 Z975 20),Z5410,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1900,Z5797,Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),Z6704,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4510 u127 127),Z7594,(R u65 Z430 65)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨Z2131,Z5968,Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z6808,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4992,Z620,Z620⟩,⟨(R u20 Z1396 20),(R Z5603 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 Z2380 126),Z6162,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨Z754,(R Z5276 u127 127),Z754,Z754⟩,⟨(R u65 Z1703 65),Z5693,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6368,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3574,Z7126,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7145 u99 99),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R Z5297 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,Z5698,Z1726,Z1726⟩,⟨(R Z2607 u118 118),Z6380,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z286,Z3809,Z7375,Z286⟩,⟨(R u20 Z980 20),(R Z5416 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1914,Z5802,Z1914,Z1914⟩,⟨Z2757,Z6715,Z2757,Z2757⟩⟩,⟨⟨Z459,Z4574,Z7603,Z459⟩,⟨(R u57 Z1250 57),Z5506,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5978,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,Z5002,Z628,Z628⟩,⟨Z1407,(R Z5609 u96 96),Z1407,Z1407⟩,⟨(R u126 Z2390 126),Z6176,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z6946,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7200,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z5326 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5723,Z1758,Z1758⟩,⟨Z2646,Z6428,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z312 7),Z3863,Z7450,(R u7 Z312 7)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R Z5432 u96 96),(R (R u85 (R Z1070 u69 69) 85) u87 87),(R (R u85 (R Z1070 u69 69) 85) u87 87)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5830,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2843,Z6737,Z2843,Z2843⟩⟩,⟨⟨Z483,Z4702,(R Z7712 u99 99),Z483⟩,⟨(R (R Z1314 u30 30) u58 58),Z5529,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z6022,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3048 121),Z6853,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R Z5035 u127 127),Z663,Z663⟩,⟨Z1479,(R Z5625 u96 96),Z1479,Z1479⟩,⟨Z2428,Z6228,Z2428,Z2428⟩,⟨Z3413,(R Z6994 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,Z7254,(R u65 Z64 65)⟩,⟨Z895,Z5361,Z895,Z895⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u20 Z2675 20),Z6536,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4086,Z7498,(R u7 Z339 7)⟩,⟨Z1113,Z5456,Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z5849 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u40 Z2888 40),Z6762,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z531,Z4950,(R Z7752 u99 99),Z531⟩,⟨Z1349,(R Z5571 u127 127),Z1349,Z1349⟩,⟨(R u108 Z2282 108),Z6062,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z699,Z5054,Z699,Z699⟩,⟨Z1555,(R (R Z5642 u96 96) u127 127),Z1555,Z1555⟩,⟨(R u108 Z2481 108),Z6288,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7298,Z141⟩,⟨(R u20 Z926 20),Z5397,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5782 u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2700,Z6626,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z395 1),(R Z4423 u96 96),(R Z7550 u99 99),(R u1 Z395 1)⟩,⟨(R u20 Z1193 20),Z5484,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2950 121),(R Z6786 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4979 u96 96),(R Z7820 u99 99),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1385,(R Z5592 u96 96),Z1385,Z1385⟩,⟨Z2330,Z6116,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6918,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5237 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1615 64),Z5665,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2548 121),Z6338,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z7088 u99 99),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7152 u99 99),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R Z5306 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1739,Z5702,Z1739,Z1739⟩,⟨Z2613,Z6396,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3824,(R Z7404 u99 99),Z290⟩,⟨(R u20 Z984 20),Z5420,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1922 u69 69),(R Z5810 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2766 u118 118),Z6720,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u76 Z467 76),Z4602,(R Z7616 u99 99),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),(R Z5510 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2173 108),Z5990,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3019 57),(R Z6832 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z635,(R Z5011 u127 127),Z635,Z635⟩,⟨Z1424,(R Z5613 u96 96),Z1424,Z1424⟩,⟨Z2396,Z6184,Z2396,Z2396⟩,⟨Z3373,Z6957,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R Z7220 u99 99),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5342 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5729,Z1762,Z1762⟩,⟨(R Z2660 u99 99),Z6444,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z319 71),Z3875,Z7459,(R u71 Z319 71)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),(R Z5436 u96 96),(R (R u85 (R Z1075 u69 69) 85) u87 87),(R (R u85 (R Z1075 u69 69) 85) u87 87)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5834 u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2850,(R Z6741 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z491,(R Z4726 u127 127),(R Z7734 u99 99),Z491⟩,⟨Z1325,Z5537,Z1325,Z1325⟩,⟨(R u108 Z2270 108),Z6030,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3069 u127 127),Z6860,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5039,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u85 Z1487 85),(R Z5630 u96 96),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2438,Z6236,Z2438,Z2438⟩,⟨Z3425,(R Z7009 u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R Z7258 u99 99),(R u65 Z68 65)⟩,⟨Z908,(R Z5372 u127 127),Z908,Z908⟩,⟨(R u40 Z1824 40),(R Z5752 u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u20 Z2679 20),Z6548,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4118 u127 127),Z7520,(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1128 u118 118),Z5461,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u40 Z2041 40),Z5854,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6768,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4955,Z7767,(R u76 Z575 76)⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6074 u99 99),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6893,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z703,Z5201,Z703,Z703⟩,⟨Z1564,(R (R Z5646 u96 96) u127 127),Z1564,Z1564⟩,⟨Z2507,Z6298,Z2507,Z2507⟩,⟨Z3472,Z7066,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3778,(R Z7313 u99 99),(R u76 Z185 76)⟩,⟨(R (R Z966 u84 84) u87 87),Z5401,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1879,(R Z5788 u127 127),Z1879,Z1879⟩,⟨Z2709,(R Z6646 u99 99),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z415 65),(R Z4443 u96 96),(R Z7581 u99 99),(R u65 Z415 65)⟩,⟨Z1206,Z5489,Z1206,Z1206⟩,⟨(R u121 Z2117 121),Z5954,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z6793,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4984 u96 96),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1389,(R Z5596 u96 96),Z1389,Z1389⟩,⟨Z2339,Z6128,Z2339,Z2339⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z740 71),(R Z5242 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5679 u127 127),Z1659,Z1659⟩,⟨Z2560,Z6346,Z2560,Z2560⟩,⟨Z3563,Z7098,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7178,(R u65 Z19 65)⟩,⟨(R u76 Z797 76),(R Z5312 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1746,(R Z5706 u127 127),Z1746,Z1746⟩,⟨Z2625,Z6410,Z2625,Z2625⟩⟩,⟨⟨(R Z294 u69 69),Z3835,Z7421,(R Z294 u69 69)⟩,⟨(R u20 Z988 20),Z5424,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u40 Z1928 40),(R Z5816 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2830,Z6725,Z2830,Z2830⟩⟩,⟨⟨Z473,Z4650,Z7689,Z473⟩,⟨(R u121 Z1279 121),(R Z5514 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨(R u57 Z3029 57),Z6840,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z647 u69 69),Z5019,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1447,(R Z5617 u96 96),Z1447,Z1447⟩,⟨Z2407,Z6200,Z2407,Z2407⟩,⟨Z3380,Z6965,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,Z7239,(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5346 u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1771,Z5733,Z1771,Z1771⟩,⟨(R Z2664 u99 99),Z6500,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z329 71),Z3931,Z7467,(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5440 u96 96),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5838,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2863,Z6747,Z2863,Z2863⟩⟩,⟨⟨(R Z515 u12 12),Z4921,Z7740,(R Z515 u12 12)⟩,⟨Z1336,(R Z5541 u127 127),Z1336,Z1336⟩,⟨(R u108 Z2274 108),Z6038,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3105 108),(R Z6866 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z682,Z5045,Z682,Z682⟩,⟨(R u126 Z1535 126),(R Z5634 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2450 u127 127),Z6252,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3441,(R Z7021 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7266,Z88⟩,⟨(R Z912 u84 84),Z5383,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z1831 40),(R Z5767 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u20 Z2684 20),Z6568,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,Z7528,(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5471,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2052 40),Z5860,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2939 57),Z6773,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4961,(R Z7779 u99 99),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1374,(R Z5583 u127 127),Z1374,Z1374⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨Z3231,Z6899,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),(R Z5209 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5650 u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u57 Z2522 57),Z6314,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,Z7073,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,(R Z7346 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z972 20),Z5406,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1897,Z5794,Z1897,Z1897⟩,⟨(R Z2717 u84 84),Z6668,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4466 u96 96) u127 127),Z7589,(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5494,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),Z6803,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z606,(R Z4988 u96 96),Z606,Z606⟩,⟨Z1393,(R Z5600 u96 96),Z1393,Z1393⟩,⟨Z2346,(R Z6142 u99 99),Z2346,Z2346⟩,⟨Z3322,Z6933,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),Z5256,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5688,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6358,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3569,Z7120,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7192,(R u65 Z25 65)⟩,⟨Z811,Z5321,Z811,Z811⟩,⟨Z1754,(R Z5716 u127 127),Z1754,Z1754⟩,⟨Z2637,Z6420,Z2637,Z2637⟩⟩,⟨⟨(R Z298 u69 69),Z3858,(R Z7437 u99 99),(R Z298 u69 69)⟩,⟨(R u20 Z996 20),Z5428,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1955,(R Z5822 u127 127),Z1955,Z1955⟩,⟨Z2837,Z6732,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z479 76),Z4662,Z7695,(R u76 Z479 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5518 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2212 u44 44),Z6006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3033 57),Z6846,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z5027,Z652,Z652⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5621 u96 96),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2414,Z6210,Z2414,Z2414⟩,⟨Z3386,(R Z6985 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7247,(R u1 Z44 1)⟩,⟨(R u20 Z875 20),(R Z5350 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1787,(R Z5742 u127 127),Z1787,Z1787⟩,⟨Z2668,Z6522,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z4059,Z7477,(R u7 Z335 7)⟩,⟨(R u85 Z1105 85),Z5451,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1993 7),Z5844,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6753,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4936 u127 127),Z7746,(R u76 Z520 76)⟩,⟨Z1340,(R Z5558 u127 127),Z1340,Z1340⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6046,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6884,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z686,Z5049,Z686,Z686⟩,⟨(R u126 Z1546 126),(R Z5638 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6266 u99 99),Z2454,Z2454⟩,⟨Z3449,Z7051,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R Z7277 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z916 u84 84),Z5391,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u108 Z1858 108),Z5776,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2694,Z6596,Z2694,Z2694⟩⟩,⟨⟨(R Z386 u104 104),Z4298,(R Z7539 u99 99),(R Z386 u104 104)⟩,⟨(R u20 Z1183 20),Z5479,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u40 Z2056 40),(R Z5865 u127 127),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u57 Z2946 57),Z6782,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4966 u96 96),(R Z7797 u99 99),(R u76 Z583 76)⟩,⟨Z1378,(R Z5587 u96 96),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z6108,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6910 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5222 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5656,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6322 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z7081,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z269,Z3803,Z7359,Z269⟩,⟨(R u20 Z976 20),(R Z5411 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1902,Z5798,Z1902,Z1902⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6708,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4543,Z7595,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5501,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5970,Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4995,Z621,Z621⟩,⟨Z1398,(R Z5605 u96 96),Z1398,Z1398⟩,⟨(R u126 Z2382 126),Z6166,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,Z6938,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z5284 u127 127),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5694,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6370,Z2589,Z2589⟩,⟨Z3589,Z7129,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7146,(R u1 Z12 1)⟩,⟨Z782,Z5301,Z782,Z782⟩,⟨Z1729,Z5699,Z1729,Z1729⟩,⟨(R Z2608 u118 118),Z6390,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z287,Z3818,(R Z7381 u99 99),Z287⟩,⟨(R u20 Z981 20),(R Z5417 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1919 u69 69),Z5805,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u85 Z2758 85),Z6716,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R Z461 u12 12),Z4575,(R Z7605 u99 99),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5507 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5980,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6816,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,Z5006,Z629,Z629⟩,⟨(R u20 Z1409 20),(R Z5610 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2391 126),Z6178,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z6949,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7201,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5333,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z5724 u127 127),Z1759,Z1759⟩,⟨Z2648,Z6438,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z314 7),Z3864,Z7451,(R u7 Z314 7)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),(R Z5433 u96 96),(R (R u85 (R Z1072 u69 69) 85) u87 87),(R (R u85 (R Z1072 u69 69) 85) u87 87)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5831 u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2846,Z6738,Z2846,Z2846⟩⟩,⟨⟨Z484,(R Z4718 u127 127),(R Z7716 u99 99),Z484⟩,⟨Z1316,Z5530,Z1316,Z1316⟩,⟨Z2234,Z6024,Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z6854,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5036,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u85 Z1481 85),(R Z5626 u96 96),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2429,Z6230,Z2429,Z2429⟩,⟨Z3415,Z6995,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,Z7255,(R u65 Z65 65)⟩,⟨Z897,(R Z5362 u127 127),Z897,Z897⟩,⟨(R u40 Z1819 40),(R Z5749 u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u20 Z2676 20),Z6538,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z340 7),Z4102,Z7499,(R u7 Z340 7)⟩,⟨Z1114,Z5457,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u40 Z2897 40),Z6764,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z545,(R Z4951 u127 127),(R Z7753 u99 99),Z545⟩,⟨Z1358,(R Z5576 u127 127),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6066,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u126 Z3205 126),Z6890,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z700,(R Z5055 u127 127),Z700,Z700⟩,⟨Z1557,(R Z5643 u96 96),Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z6292,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3469,Z7059,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3763,Z7299,(R u20 Z160 20)⟩,⟨Z943,Z5398,Z943,Z943⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨Z2703,Z6628,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z396 1),(R Z4430 u96 96),(R Z7551 u99 99),(R u1 Z396 1)⟩,⟨(R u20 Z1195 20),Z5486,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2099 57),(R Z5870 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2951 121),Z6790,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4980 u96 96),(R Z7821 u99 99),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1386,(R Z5593 u96 96),Z1386,Z1386⟩,⟨Z2332,Z6118,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6919,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5239 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u64 Z1616 64),Z5669,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2550 121),Z6340,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z7092,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7156 u99 99),(R u1 Z16 1)⟩,⟨Z788,Z5308,Z788,Z788⟩,⟨Z1741,Z5703,Z1741,Z1741⟩,⟨Z2619,Z6400,Z2619,Z2619⟩⟩,⟨⟨Z291,Z3825,Z7409,Z291⟩,⟨(R u20 Z985 20),Z5421,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1923 u69 69),Z5812,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2825,Z6721,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z469 76),Z4614,(R Z7617 u99 99),(R u76 Z469 76)⟩,⟨(R u121 Z1274 121),(R Z5511 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2177 108),Z5992,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,Z5012,Z641,Z641⟩,⟨(R u76 Z1430 76),(R Z5614 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6192,Z2401,Z2401⟩,⟨Z3375,Z6958,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7224,(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5343 u96 96),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨Z2661,Z6448,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R Z7461 u99 99),(R u71 Z320 71)⟩,⟨Z1076,(R Z5437 u96 96),Z1076,Z1076⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨Z2852,Z6742,Z2852,Z2852⟩⟩,⟨⟨Z493,(R Z4727 u127 127),Z7735,Z493⟩,⟨Z1326,Z5538,Z1326,Z1326⟩,⟨(R u108 Z2271 108),Z6032,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3071,Z6861,Z3071,Z3071⟩⟩,⟨⟨Z679,Z5040,Z679,Z679⟩,⟨(R u85 Z1490 85),(R (R Z5631 u96 96) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2440,Z6238,Z2440,Z2440⟩,⟨Z3427,Z7014,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7262,(R u65 Z69 65)⟩,⟨Z909,Z5375,Z909,Z909⟩,⟨(R u40 Z1825 40),Z5759,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2680,Z6558,Z2680,Z2680⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4259,Z7522,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1135 7),Z5462,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2042 40),Z5855,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6769,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4957,Z7768,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1369,(R Z5580 u127 127),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6076 u99 99),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 Z3219 64),(R Z6894 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z704,Z5206,Z704,Z704⟩,⟨Z1566,(R Z5647 u96 96),Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6300,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7068,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3780,Z7322,(R Z190 u84 84)⟩,⟨(R Z967 u84 84),(R Z5402 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z5789,Z1885,Z1885⟩,⟨(R Z2714 u84 84),(R Z6650 u99 99),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4459 u96 96),Z7582,(R u65 Z418 65)⟩,⟨Z1224,Z5491,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z5956,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4985 u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1390,(R (R Z5597 u96 96) u127 127),Z1390,Z1390⟩,⟨Z2342,Z6130,Z2342,Z2342⟩,⟨Z3319,(R Z6925 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),(R Z5244 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5683,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2563,Z6348,Z2563,Z2563⟩,⟨Z3564,(R Z7100 u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7179,(R u65 Z21 65)⟩,⟨Z799,(R Z5314 u96 96),Z799,Z799⟩,⟨Z1750,(R Z5707 u127 127),Z1750,Z1750⟩,⟨Z2632,Z6412,Z2632,Z2632⟩⟩,⟨⟨(R Z295 u69 69),Z3837,Z7434,(R Z295 u69 69)⟩,⟨(R u20 Z989 20),Z5425,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1931,Z5818,Z1931,Z1931⟩,⟨Z2832,Z6728,Z2832,Z2832⟩⟩,⟨⟨Z476,Z4651,(R Z7690 u99 99),Z476⟩,⟨(R u121 Z1280 121),(R Z5515 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6000,Z2207,Z2207⟩,⟨(R u57 Z3030 57),(R Z6841 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z649 u69 69),(R Z5020 u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z5618 u96 96),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2408,Z6202,Z2408,Z2408⟩,⟨Z3382,Z6969,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,Z7240,(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5347 u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1773,(R Z5737 u127 127),Z1773,Z1773⟩,⟨(R Z2665 u99 99),(R Z6506 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z331 71),Z3939,(R Z7471 u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5441 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5839,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6749,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4924 u96 96),(R Z7741 u99 99),(R Z517 u12 12)⟩,⟨Z1337,Z5549,Z1337,Z1337⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6040,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3107 108),(R Z6867 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z683,(R Z5046 u127 127),Z683,Z683⟩,⟨(R u126 Z1536 126),(R Z5635 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2451 u127 127),Z6254,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3443,Z7042,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7270,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z5386,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,Z5771,Z1834,Z1834⟩,⟨(R u20 Z2685 20),(R Z6576 u99 99),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z365 71),Z4290,Z7529,(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5472 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2053 40),(R Z5861 u127 127),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2940 57),Z6777,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4963,(R Z7780 u99 99),(R u76 Z580 76)⟩,⟨Z1375,Z5584,Z1375,Z1375⟩,⟨Z2310,Z6094,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6900,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),Z5215,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R Z5651 u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2525 57),Z6316,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3508,Z7074,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z247,Z3786,Z7353,Z247⟩,⟨(R u20 Z973 20),(R Z5407 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1898,(R Z5795 u127 127),Z1898,Z1898⟩,⟨(R Z2718 u84 84),Z6672,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4467 u96 96) u127 127),(R Z7590 u99 99),(R u65 Z427 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5498 u127 127),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2126 121),Z5964,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6804,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z609,(R Z4989 u96 96),Z609,Z609⟩,⟨Z1394,(R Z5601 u96 96),Z1394,Z1394⟩,⟨Z2347,Z6146,Z2347,Z2347⟩,⟨Z3324,Z6935,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z749 71),(R Z5257 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5691,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),Z6360,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3570,(R Z7121 u99 99),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z7193,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5322,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5717,Z1755,Z1755⟩,⟨Z2640,(R Z6422 u99 99),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z3859,Z7444,(R u7 Z304 7)⟩,⟨(R u85 Z1054 85),Z5429,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1957,(R Z5827 u127 127),Z1957,Z1957⟩,⟨Z2838,Z6733,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z480 76),Z4666,Z7697,(R u76 Z480 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5519 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2216 108),Z6008,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3034 57),Z6847,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R Z5028 u127 127),Z653,Z653⟩,⟨(R u85 Z1475 85),(R Z5622 u96 96),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2423,Z6212,Z2423,Z2423⟩,⟨Z3388,Z6990,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7248,(R u1 Z45 1)⟩,⟨(R u20 Z877 20),(R (R Z5351 u96 96) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1788,Z5744,Z1788,Z1788⟩,⟨Z2669,Z6524,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z4062,Z7490,(R u7 Z336 7)⟩,⟨(R u85 Z1107 85),Z5452,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u7 Z1995 7),(R Z5846 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6754,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4939 u96 96),Z7747,(R u76 Z522 76)⟩,⟨Z1341,Z5559,Z1341,Z1341⟩,⟨(R u108 Z2279 108),Z6048,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z692,(R Z5050 u127 127),Z692,Z692⟩,⟨(R Z1547 u96 96),(R Z5639 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z6268 u99 99),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3451,Z7052,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,Z7293,(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5393,Z917,Z917⟩,⟨(R u108 Z1859 108),Z5777,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2695,Z6600,Z2695,Z2695⟩⟩,⟨⟨Z387,Z4299,Z7543,Z387⟩,⟨(R u20 Z1187 20),(R Z5480 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6783,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4975,(R Z7800 u99 99),(R u76 Z584 76)⟩,⟨Z1379,(R Z5588 u96 96),Z1379,Z1379⟩,⟨Z2323,Z6110,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6911,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1612,Z5659,Z1612,Z1612⟩,⟨(R u121 Z2542 121),(R Z6324 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7082,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z270,Z3805,Z7367,Z270⟩,⟨(R u20 Z977 20),Z5413,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1903,Z5799,Z1903,Z1903⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6710,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4554,Z7596,Z436⟩,⟨(R u57 Z1242 57),(R Z5502 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5972,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,Z4997,Z623,Z623⟩,⟨(R u20 Z1399 20),(R Z5606 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2384 126),Z6168,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,(R Z6939 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z768,Z5290,Z768,Z768⟩,⟨Z1712,Z5695,Z1712,Z1712⟩,⟨Z2590,(R Z6374 u99 99),Z2590,Z2590⟩,⟨Z3591,(R Z7130 u99 99),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39930 ok39930)
