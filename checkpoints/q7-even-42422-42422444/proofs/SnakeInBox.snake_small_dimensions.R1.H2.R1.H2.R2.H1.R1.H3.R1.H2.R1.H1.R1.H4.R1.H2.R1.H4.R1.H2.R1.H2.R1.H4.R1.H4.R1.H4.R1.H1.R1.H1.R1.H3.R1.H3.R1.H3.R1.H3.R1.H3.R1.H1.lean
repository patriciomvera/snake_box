import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 7010483405318030360596) (lf 90117)) (node (lf 12148056227) (lf 119857237147676) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150469) (lf 1035953265466703930) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925227) (lf 1103512760522489876) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 3506559) (lf 7010555472807673069606) (lf 95118293049477)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 15705260235) (lf 13422395464) (lf 15705260235) (lf 15705260235)) (node (lf 974947) (lf 1103473179177041956) (lf 974947) (lf 974947))) (node (node (lf 47832446984211) (lf 15704342539) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387137825643986964) (lf 117659824472116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255881) (lf 131956025983066) (lf 15101255881) (lf 15101255881)) (node (lf 1720444884563640414) (lf 134702926594110) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 720662262378037388) (lf 963853891597418520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559213) (lf 8412697182392592056374) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 1130488177992351752) (lf 17248821457) (lf 17248821457)) (node (lf 3178785) (lf 7305631303900850290696) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3211615) (lf 7231979442191768993812) (lf 1597603)) (node (lf 10847144907794593103878) (lf 9150593952646429409308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 7896107289032050409536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726061) (lf 1130511268676403222) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731785) (lf 1008900880973791243) (lf 1071957877793341482) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 1008900882987483180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 8486466154184659615816) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1103496268921569316) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768329) (lf 702645113209454616) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 1035926878798266420) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087627) (lf 136354877866086) (lf 6376087627) (lf 6376087627)) (node (lf 3252619) (lf 1130514569895690302) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 774704906270769180) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 1080963974583681078) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 1103492968507588616) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 1071957875511640072) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 7010483408616565243930) (lf 13221568645)) (node (lf 1515687) (lf 810742499382820908) (lf 1515687) (lf 1515687)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 1103478676064174106) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 475143) (lf 909834889216999492) (lf 10403094675)) (node (lf 62126769446959) (lf 8412535051706494795828) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 15033172044) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393365) (lf 819738700165857304) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 7379562420672666271798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794701) (lf 1035947769519194202) (lf 794701) (lf 794701)) (node (lf 3293449) (lf 1130525565549002822) (lf 3293449) (lf 3293449))) (node (node (lf 106113677893785) (lf 864776894657544220) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 981894675969933370) (lf 106115691323553) (lf 106115691323553)) (node (lf 65428391780391) (lf 1130494775330652172) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359031) (lf 7674512144379207122956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 7231979448788838760480) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1116987273641410604) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495625) (lf 1008911878103760960) (lf 13490495625) (lf 13490495625)) (node (lf 62129856716849) (lf 1103478676466827296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 105561572507659) (lf 8781541996272953114686) (lf 99516071190675)) (node (lf 3959857203) (lf 8486367063997741006900) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 123153758814284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105593) (lf 1130534359763107882) (lf 2105593) (lf 2105593))) (node (node (lf 18143888236565) (lf 8265006119719660945432) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288703129) (lf 12214435894) (lf 106115288703129) (lf 106115288703129)) (node (lf 12913288357382577635406) (lf 1080989263351119972) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3227925) (lf 5903588682303826657288) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 864776898818342940) (lf 11476983971) (lf 11476983971)) (node (lf 5570650179) (lf 15704342586) (lf 5570650179) (lf 5570650179)) (node (lf 135805189808295) (lf 1130488178797658132) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 7010555458514021908492) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286727) (lf 3211601) (lf 6493992585651732906004) (lf 286727)) (node (lf 11611185285) (lf 128653330300956) (lf 11611185285) (lf 11611185285)) (node (lf 125357748953282) (lf 1053968763756265530) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630363545428901930) (lf 1130491477466808342) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11544002701) (lf 810733698323546119) (lf 909828290939273254) (lf 11544002701)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436448843) (lf 109959619117128) (lf 5436448843) (lf 5436448843)) (node (lf 679987) (lf 1103478676735262756) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 1032203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996995733) (lf 126455917625396) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430052505) (lf 126458870415456) (lf 14430052505) (lf 14430052505)) (node (lf 17249018097) (lf 138001998348358) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413179532) (lf 1026904286380720152) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 8634085132875273601078) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1130493675550572552) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 828753600028393480) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 828759098526138390) (lf 1409359877)) (node (lf 12282290339) (lf 1035913684658733084) (lf 12282290339) (lf 12282290339)) (node (lf 118210990497987) (lf 9150485886046581620800) (lf 118210990497987) (lf 118210990497987)) (node (lf 1080994218402152620) (lf 1103496267982045206) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436088337) (lf 12080021515) (lf 891813893100847152) (lf 5436088337)) (node (lf 3288719399) (lf 8634112148975479734316) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1008916276150272072) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 1261025489527685128) (lf 94568200896536) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437260579116744491030) (lf 900819985864540214) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107521051) (lf 15704506474) (lf 6107521051) (lf 6107521051)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 810733699934355484) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732696719070832541742) (lf 12885426234) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1876069) (lf 1103503963624030216) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8781505937789120135176) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 891813891624452122) (lf 11074183301)) (node (lf 1450149) (lf 100067101294636) (lf 1450149) (lf 1450149)) (node (lf 114912455614661) (lf 131954281152576) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 1130507970409906202) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 128649974464519) (lf 909835988728627270) (lf 14161207443)) (node (lf 62126769446929) (lf 98961147248692) (lf 62126769446929) (lf 62126769446929)) (node (lf 16107839688) (lf 16107044940) (lf 16107839688) (lf 16107839688)) (node (lf 16712130775) (lf 1130525563401519142) (lf 16712130775) (lf 16712130775))) (node (node (lf 6789122479188201341064) (lf 8486322012608304431128) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 8043645207327418089526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1026943868799320160) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1130517869235929162) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062808) (lf 1008892084880883740) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197630113) (lf 109959619084346) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400238163494748198) (lf 1130500272888872972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391803) (lf 7010456379322219577356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268778629) (lf 3449251) (lf 828755800930730020) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646729) (lf 9150611986836148224064) (lf 1646729) (lf 1646729)) (node (lf 202317723467824) (lf 1130507970812559392) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516071190661) (lf 622603) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405347) (lf 900818886621462580) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 131949851967564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105595) (lf 1130507971886301232) (lf 2105595) (lf 2105595))) (node (node (lf 1946378261) (lf 900803496814116888) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280857) (lf 100064014467126) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967070935) (lf 1053968765098475622) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 7010429355525432049672) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 8265042150715703230492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 981902372551442490) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 1130493676355878932) (lf 16712081639) (lf 16712081639)) (node (lf 3227973) (lf 909828289194442764) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3277139) (lf 828755799856988180) (lf 548883)) (node (lf 15369281669) (lf 8043744272225569259548) (lf 15369281669) (lf 15369281669)) (node (lf 125357547602052) (lf 1080992560946430010) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411765419) (lf 1130494776001740822) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385031) (lf 10469212167) (lf 7231979452087373643814) (lf 385031)) (node (lf 97318390243469) (lf 11543756844) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 125357748158536) (lf 5167996941) (lf 5167996941)) (node (lf 2007267) (lf 1103486373316771876) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 1117015860944044043) (lf 14429659287) (lf 14429659287)) (node (lf 103915996881045) (lf 12080627764) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950489) (lf 15033417824) (lf 16711950489) (lf 16711950489)) (node (lf 17248952513) (lf 134705074077790) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826977) (lf 9150666008041444212760) (lf 1826977) (lf 1826977)) (node (lf 35738356244527) (lf 9150611981338590085174) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 1103478674856214536) (lf 7181492323) (lf 7181492323)) (node (lf 3309861) (lf 828759097586614280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 936849887629803542) (lf 2483134469)) (node (lf 11879637157) (lf 1116978477951549468) (lf 11879637157) (lf 11879637157)) (node (lf 126457260597442) (lf 981890277923455040) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129856929871) (lf 1103512760656707606) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 7305766433879904206896) (lf 1812111379)) (node (lf 4228243499) (lf 9150638997438796218412) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 1035937873914544200) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007221) (lf 1130500274633703462) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 9150359763266782461976) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503480342) (lf 981884780365168694) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126021967331868874) (lf 8634058128869695373398) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 1103503967650562116) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516176400) (lf 810733703289798684) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 35738356162593) (lf 1026926274868150330) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 1130484879725854732) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3375473) (lf 828755800662294560) (lf 73735)) (node (lf 12416589961) (lf 819749698637578284) (lf 12416589961) (lf 12416589961)) (node (lf 14027399367) (lf 8265123235300205346880) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090855) (lf 1130517866014703642) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 29138736029715) (lf 105558217064459) (lf 936859785516154954) (lf 29138736029715)) (node (lf 11216124835161333678096) (lf 1035926877187293236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 1008923970718318668) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 1130500274902138922) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404224881745549475850) (lf 819738703521300504) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 101717107974297) (lf 8633941017687197483062) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701911) (lf 1117015861346893920) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 1130534361910591562) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 85770363158556) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595480224) (lf 128649974612026) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16577847527) (lf 1130507969470382092) (lf 16577847527) (lf 16577847527)) (node (lf 3211583) (lf 7010483400919983849484) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3187075) (lf 882806693040783396) (lf 106507)) (node (lf 11544125602) (lf 864785694911365164) (lf 11544125602) (lf 11544125602)) (node (lf 58829979639883) (lf 9150620994035402981440) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194289) (lf 1130512368859136032) (lf 16175194289) (lf 16175194289))) (node (node (lf 810733705035423890) (lf 131948912148487) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148170915) (lf 8486403092794760036404) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 128657222615126) (lf 14430134423) (lf 14430134423)) (node (lf 2105581) (lf 1103492971191943216) (lf 2105581) (lf 2105581))) (node (node (lf 1946329101) (lf 125354526933016) (lf 1946329101) (lf 1946329101)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338081) (lf 9150666053121420951658) (lf 6510338081) (lf 6510338081)) (node (lf 3408153) (lf 828744803935240200) (lf 3408153) (lf 3408153))) (node (node (lf 55528894341157) (lf 10469605404) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1008926169741606970) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 1103478675661520916) (lf 1892553) (lf 1892553)) (node (lf 3260743) (lf 828744804740546580) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 891813891221798932) (lf 1335429)) (node (lf 1368103) (lf 8486484144393913319452) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 131949851967546) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224435015574619766954) (lf 134702523662358) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1140957193) (lf 11543085063) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 130303739076749) (lf 8634058105779951190060) (lf 130303739076749) (lf 130303739076749)) (node (lf 12248998395249496195084) (lf 136352864600136) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 1103490771363348516) (lf 2023651) (lf 2023651))) (node (node (lf 963870386017198226) (lf 6641530511643681980440) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9002857884217955877012) (lf 8486484157588052852788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354475983000) (lf 136354743648356) (lf 136354475983000) (lf 136354475983000)) (node (lf 3187075) (lf 1103489673596534846) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 94568469331996) (lf 1564823) (lf 1564823)) (node (lf 69823350956079) (lf 1035927978309894198) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 1130507969201946632) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 891813890416492552) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 12416589991) (lf 8043591158634331406380) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 1116998268757835840) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 1130493676758532122) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570224147) (lf 1080963973643681803) (lf 936853188446388286) (lf 5570224147)) (node (lf 7449600047) (lf 1116987274044571692) (lf 7449600047) (lf 7449600047)) (node (lf 62127843385361) (lf 1080973870188331080) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147479) (lf 1130507971215212582) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 8486313005409049673752) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 1053942375476838454) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956382669815962) (lf 1035945570495938646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 1130514570432561222) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 100066027552796) (lf 15100813469) (lf 15100813469)) (node (lf 175926222913568) (lf 1116998268757737530) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369543845) (lf 1130491476795719692) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 7010429357724455305228) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3482023) (lf 891813892027105312) (lf 1122313)) (node (lf 828759099600830600) (lf 981879282807029804) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 8855419045659984740416) (lf 14027399365) (lf 14027399365)) (node (lf 16108085482) (lf 1130493677161185312) (lf 16108085482) (lf 16108085482))) (node (node (lf 83417800140907063963435012) (lf 1035933474257108999) (lf 7674728344649111994430) (lf 83417800140907063963435012)) (node (lf 16174817457) (lf 7379562419573154644020) (lf 16174817457) (lf 16174817457)) (node (lf 14430134467) (lf 119855223881804) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 1130512369530224682) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698127515) (lf 1053925882802421784) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184567) (lf 900819986133090358) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364418639) (lf 8855491123045232099428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 1103512765488545886) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 7896071240443822080028) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 14630469690) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 1130525561656688652) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3383707) (lf 7231979450987862016036) (lf 1155085)) (node (lf 1417261) (lf 11543347244) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 1053947874377547840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952529) (lf 1103503965234642976) (lf 17248952529) (lf 17248952529))) (node (node (lf 1237015) (lf 15033171979) (lf 1237015) (lf 1237015)) (node (lf 819754100241744018) (lf 981883680853688372) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577650887) (lf 123159932829786) (lf 16577650887) (lf 16577650887)) (node (lf 1941693) (lf 1103503966308384816) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186381) (lf 136349643374616) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814563866) (lf 136351656640566) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821471) (lf 1103463281693196296) (lf 17248821471) (lf 17248821471)) (node (lf 3195163) (lf 5903651732698609958920) (lf 3195163) (lf 3195163))) (node (node (lf 10773348927599370608674) (lf 1080949679992700956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 119855223881786) (lf 1613893) (lf 1613893)) (node (lf 2040049) (lf 1103489670777962516) (lf 2040049) (lf 2040049)) (node (lf 3457353) (lf 7010456383720266088468) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7231844334202947633172) (lf 155653)) (node (lf 15369281699) (lf 123155772080156) (lf 15369281699) (lf 15369281699)) (node (lf 11953832472922519257092) (lf 1053967664244621370) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076604459) (lf 1130534358286712852) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 94568470126724) (lf 3539327) (lf 855785095410728998) (lf 94568470126724)) (node (lf 1351106279510458404) (lf 119858310889516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128657491845314) (lf 963880277192048712) (lf 128657491845314) (lf 128657491845314)) (node (lf 974899) (lf 1130494776941264932) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 16107044871) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 169328347742228) (lf 119858847760436) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950551) (lf 136354072559706) (lf 16711950551) (lf 16711950551)) (node (lf 1720444884563640382) (lf 138001461477438) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 846764701413228692) (lf 8634058094784834912280) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559197) (lf 8634058111277509328950) (lf 12953559197) (lf 12953559197)) (node (lf 15101206689) (lf 1103469878763061256) (lf 15101206689) (lf 15101206689)) (node (lf 3211553) (lf 7674566185375712411656) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106663500726404) (lf 3244383) (lf 7674701299961603538964) (lf 106663500726404)) (node (lf 10847144912192639614982) (lf 1008892086894460956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 8043681241621995257920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 1103490770423824406) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 1053936877918584843) (lf 7231979454286396899370) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 8634103141776224976940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 963880279876485192) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1103503965503078436) (lf 2056371) (lf 2056371))) (node (node (lf 18143619751945) (lf 6715389545532692463640) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 9150639001836842729524) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 15436071014) (lf 6376087579) (lf 6376087579)) (node (lf 3260675) (lf 1130517868430622782) (lf 3260675) (lf 3260675))) (node (node (lf 35736342732825) (lf 810733698726395932) (lf 35736342732825) (lf 35736342732825)) (node (lf 11732417495893935570990) (lf 1116992771602710582) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15772442819) (lf 1130514566271811592) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 7231979435594699227144) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 7231844337501482516506) (lf 10000375941)) (node (lf 1368201) (lf 819749694074175532) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154308) (lf 125357211287616) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61030076833839) (lf 1130500273828397082) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 475147) (lf 936856486981271620) (lf 12013707411)) (node (lf 35737416605713) (lf 8633895980591412068404) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353737) (lf 15301640268) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798679) (lf 1103496269055787046) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780617) (lf 100065759117336) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651925158) (lf 864791189114060854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794653) (lf 8855491117547673960538) (lf 794653) (lf 794653)) (node (lf 3326217) (lf 1103512763877933126) (lf 3326217) (lf 3326217))) (node (node (lf 123705863938201) (lf 900805692213379100) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744817) (lf 1008916274136809530) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 1103475376589717516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 8191020978444014092300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 7674701306558673305632) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 94566456180780) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712329) (lf 8486529200181396406336) (lf 1712329) (lf 1712329)) (node (lf 202317723713616) (lf 1130500274231050272) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626131) (lf 13422362631) (lf 8781587032269226901566) (lf 99516339626131)) (node (lf 3557187619) (lf 8633941016587685855284) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 125352782102604) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 134702523875376) (lf 2039993) (lf 2039993))) (node (node (lf 18143888236557) (lf 8412580072309605793816) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 1053942375476985910) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195735) (lf 1117018060370149476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 5682263782215928414216) (lf 3277077) (lf 3277077))) (node (node (lf 15235080355) (lf 900805692481929244) (lf 15235080355) (lf 15235080355)) (node (lf 6644392003) (lf 16107044922) (lf 6644392003) (lf 6644392003)) (node (lf 9076870067985174806694) (lf 1103469879568367636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 855785093665898508) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 828752501322055700) (lf 155659)) (node (lf 15369347237) (lf 131951865233436) (lf 15369347237) (lf 15369347237)) (node (lf 109964384813188) (lf 1080990361923141690) (lf 109964384813188) (lf 109964384813188)) (node (lf 1630361895557480490) (lf 1103472078725873686) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 810733698323546123) (lf 936849888703545382) (lf 385041)) (node (lf 97318390292621) (lf 128654404042796) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 117661166649416) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 1130500274499485732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268893331) (lf 1026943867054456839) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 128654940913716) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868569) (lf 128657893703776) (lf 16711868569) (lf 16711868569)) (node (lf 17249018081) (lf 138002266783818) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 1035911485635477528) (lf 1319067) (lf 1319067)) (node (lf 864795044384964764) (lf 9150593966940080570422) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913040483) (lf 1103473177297993736) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 7231871349203642138632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 855785094336987158) (lf 2483101701)) (node (lf 15503515811) (lf 9150638988642703196188) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520195) (lf 900825487046672448) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 1130517865746268182) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1026919677798285319) (lf 936849889374634032) (lf 5436219409)) (node (lf 4228259887) (lf 9150620983040286703660) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1026930674659786824) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1103475378334548006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 7895981166252251250712) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578662) (lf 100060658876470) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 136355548954736) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 1103490773510832196) (lf 3326211) (lf 3326211))) (node (node (lf 10625612834976674545680) (lf 98966515908636) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 12953575607) (lf 963875879145439290) (lf 12953575607) (lf 12953575607)) (node (lf 195719848542276) (lf 1130525561388253192) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440941) (lf 5534689831825006821388) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 936849887898239002) (lf 13221666949)) (node (lf 12416491657) (lf 8486322023603420708908) (lf 12416491657) (lf 12416491657)) (node (lf 13490512069) (lf 136352327729216) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 1130511268944838682) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013756563) (lf 128649974464523) (lf 936857586492899398) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 12080070708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131956429430984) (lf 16643981388) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712130743) (lf 1103512761730449446) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 8633895965198249279512) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 8855473106447699329120) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 1103503968053215306) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 1026906483658801180) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 622650) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 134702523580428) (lf 16040911075) (lf 16040911075)) (node (lf 3440955) (lf 7231817308207136849932) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490004101) (lf 3473785) (lf 828759099465662500) (lf 13490004101)) (node (lf 90068884532267570048622602) (lf 8412580083304722071596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 1026926276613275712) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 1103489671583268896) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 119852807847943) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840803) (lf 109963242962996) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419007622332438) (lf 136347898544204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056429) (lf 1103489672657010736) (lf 2056429) (lf 2056429))) (node (node (lf 1946378253) (lf 10201169944) (lf 1946378253) (lf 1946378253)) (node (lf 12953526425) (lf 117659958689846) (lf 12953526425) (lf 12953526425)) (node (lf 123160269373654) (lf 9150666050922397696102) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277079) (lf 7231790284410349322248) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 8486403079600620503068) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1008923970718318650) (lf 15235326147) (lf 15235326147)) (node (lf 16175128777) (lf 1103473178103300116) (lf 16175128777) (lf 16175128777)) (node (lf 3162439) (lf 936849886958714892) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3342675) (lf 828759098391920660) (lf 548899)) (node (lf 125906229502117) (lf 8412679153700431380508) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357748953220) (lf 1117021358502264890) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023324234498250) (lf 1130496975025029142) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647175) (lf 10469212171) (lf 8781505954281794551846) (lf 647175)) (node (lf 103915728511117) (lf 8043744281021662281772) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 126457259802696) (lf 5436448837) (lf 5436448837)) (node (lf 2007251) (lf 1130507971080994852) (lf 2007251) (lf 2007251))) (node (node (lf 118209782161559) (lf 1080989262411497483) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 8412679166894570913844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711753881) (lf 126459138850916) (lf 16711753881) (lf 16711753881)) (node (lf 17248821441) (lf 138003608961118) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269911) (lf 1080947481909264408) (lf 1269911) (lf 1269911)) (node (lf 69823350956091) (lf 1026920779055136822) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181459523) (lf 1130500272620437512) (lf 7181459523) (lf 7181459523)) (node (lf 3162407) (lf 7010555456314998652936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 999900282413105174) (lf 4630618117)) (node (lf 12416508069) (lf 810742494819418156) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 1008911876090331200) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129856929839) (lf 1130534358420930582) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570207763) (lf 1008906378532012039) (lf 8781505959779352690736) (lf 5570207763)) (node (lf 7449468971) (lf 1053936879261270060) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8855491107652069310536) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 134702523793446) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 774702707247513624) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 1008906378532044854) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868826) (lf 981902374967394390) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 1130525565414785092) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972785569808) (lf 819740897981153308) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1441187619047604256) (lf 1035933474257109050) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906676963) (lf 1103464381473275916) (lf 15906676963) (lf 15906676963)) (node (lf 3260721) (lf 6124985642184786214924) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3408241) (lf 7010555469509138186272) (lf 188423)) (node (lf 1515697) (lf 864785690750566444) (lf 1515697) (lf 1515697)) (node (lf 114912455614601) (lf 8412697187890150195264) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957436268774) (lf 1130525562596212762) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 29139004465171) (lf 12885426183) (lf 999913478834339920) (lf 29139004465171)) (node (lf 12953460909) (lf 1080962874132086836) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 1026940568519524428) (lf 5839151123) (lf 5839151123)) (node (lf 1117028512710705334) (lf 138001058709546) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10404368996933625331722) (lf 864774695634288664) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 136901614297269) (lf 8855301946572114755638) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909938767) (lf 8634112179761805312100) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 1103503968455868496) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 7379562406379015110684) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933327044768) (lf 131948912148538) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040911047) (lf 1103490769752735756) (lf 16040911047) (lf 16040911047)) (node (lf 3244351) (lf 7231844329804901122060) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3219847) (lf 891813892295540772) (lf 221195)) (node (lf 15704883371) (lf 109962706092076) (lf 15704883371) (lf 15704883371)) (node (lf 99739700883462732043010058) (lf 1035933475868033088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507191877809) (lf 1130514567882424352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 8456339467) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 9150485879449511854132) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 131955757547606) (lf 14967038151) (lf 14967038151)) (node (lf 2105533) (lf 1130514568956166192) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (node (lf 32439015923739) (lf 126456051843126) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 1117021358905032810) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424537) (lf 7231799291609604079624) (lf 3424537) (lf 3424537))) (node (node (lf 55528357404677) (lf 963856087936237596) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161633475) (lf 1026940568519524410) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 134702523645972) (lf 1974501) (lf 1974501)) (node (lf 3293511) (lf 7231799298206673846292) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 936849887495585812) (lf 1597573)) (node (lf 56628540137507) (lf 981870489130188828) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 136347898544186) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444022773874507946) (lf 138001058545686) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731789) (lf 11543085067) (lf 828759099868315690) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 8855419034664868462636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 13422805064) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130512369127571492) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 702645108646051864) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 8634058110177997701172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136353804779672) (lf 15301853284) (lf 136353804779672) (lf 136353804779672)) (node (lf 3195139) (lf 1130511271360757822) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 8043555121041219354652) (lf 1826967) (lf 1826967)) (node (lf 34638576148527) (lf 9150639002936354357302) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 1103489669972656136) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 909828288926007304) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 7674728322658879438870) (lf 9463472261)) (node (lf 11879637129) (lf 8486313016404165951532) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 105561572606016) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574799) (lf 1103473178505953306) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422773267) (lf 100064014286859) (lf 999903583229689918) (lf 3422773267)) (node (lf 1450033) (lf 7379517383576880857140) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1117002667207360584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 1103489671985922086) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 8633886957998994522136) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841239) (lf 1080963973643714614) (lf 105015642841239) (lf 105015642841239)) (node (lf 794715) (lf 8412724223781565628506) (lf 794715) (lf 794715)) (node (lf 3211529) (lf 1103496271203270726) (lf 3211529) (lf 3211529))) (node (node (lf 12953329817) (lf 8043600157037493141532) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421873) (lf 105561572507706) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074083391570215076) (lf 1103472078054785036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 7231790286609372577804) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271621) (lf 3359091) (lf 936849888300892192) (lf 13745036271621)) (node (lf 1400875) (lf 1026915279751823404) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 981890280339488832) (lf 14027399365) (lf 14027399365)) (node (lf 16108085478) (lf 1103473178908606496) (lf 16108085478) (lf 16108085478))) (node (node (lf 10182728842672787832836) (lf 1053947873035026439) (lf 8191237178713918963774) (lf 10182728842672787832836)) (node (lf 131954281685164) (lf 864790089602433076) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 1026943867054456908) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 1130514568553513002) (lf 25233924214) (lf 25233924214))) (node (node (lf 120407060603027) (lf 1116976278525132824) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 109963377180726) (lf 12416639129) (lf 12416639129)) (node (lf 12913153249393756520526) (lf 9150639028225121796196) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326223) (lf 1130534363252768862) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 8043645193033766928412) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 15033172026) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 1130534357749841932) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 828753600296828940) (lf 3375425) (lf 3375425)))) (node (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 8781505953182282924068) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1008900880974053420) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 9150666030031676768320) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 1130525562998865952) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238247673875) (lf 15301640203) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 1008905279020564532) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 125358956118106) (lf 14430036119) (lf 14430036119)) (node (lf 1153058959936815292) (lf 1130525564072607792) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 88521223348365) (lf 10201579544) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414162721943142426) (lf 12214845494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321377) (lf 1130484879457419272) (lf 15101321377) (lf 15101321377)) (node (lf 3244315) (lf 828747002958528520) (lf 3244315) (lf 3244315))) (node (node (lf 10773348923200854310916) (lf 1116978477548535836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530236715075) (lf 1026943867054456890) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974473) (lf 1103490770289606676) (lf 1974473) (lf 1974473)) (node (lf 3490121) (lf 7231817312605183361044) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 7305631310497920057364) (lf 286725)) (node (lf 125906229436579) (lf 125354795368476) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 1130488178931875862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10470137988) (lf 900803493189845003) (lf 882806693175001126) (lf 10470137988)) (node (lf 1351104630041640972) (lf 123156845821996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128657491845314) (lf 981894675969966152) (lf 128657491845314) (lf 128657491845314)) (node (lf 811091) (lf 1103475378200330276) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 16107044875) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255833) (lf 14630764634) (lf 15101255833) (lf 15101255833)) (node (lf 1720444884563509310) (lf 134703329247300) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 846764701413228684) (lf 981868290106933272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058221) (lf 981884782781349942) (lf 12685058221) (lf 12685058221)) (node (lf 17248821409) (lf 1130491476527284232) (lf 17248821409) (lf 17248821409)) (node (lf 3244321) (lf 828752500516749320) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3277151) (lf 828750302432985110) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1026906485403975708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 1130512368188047382) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 900818886352863239) (lf 8781505956480817807402) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 9150611975841031946284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 8265123239698251857992) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 1261025489527685140) (lf 774702702684110872) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 65425170161687) (lf 1053941277307781172) (lf 65425170161687) (lf 65425170161687)) (node (lf 6107586635) (lf 131957099724906) (lf 6107586635) (lf 6107586635)) (node (lf 3285391) (lf 1130525565012131902) (lf 3285391) (lf 3285391))) (node (node (lf 53328528777241) (lf 7084360458003596869660) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732696719620923932718) (lf 900825483422728250) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15772442787) (lf 1103496267042521096) (lf 15772442787) (lf 15772442787)) (node (lf 3260715) (lf 7305766411889671651336) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 7305631313796454940698) (lf 11074117765)) (node (lf 12416589989) (lf 7084369473998944649260) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142154248) (lf 126456722931776) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 69826438324303) (lf 134702523695130) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 123151745236999) (lf 999906881764573252) (lf 14161191059)) (node (lf 62126769446957) (lf 864790088797077556) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430984) (lf 15435874380) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986798647) (lf 1130517866820010022) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 7896026202248525037592) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 630813) (lf 1053962168028708954) (lf 630813) (lf 630813)) (node (lf 3178765) (lf 1130534361642156102) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454621) (lf 85767007715356) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 1035937872303685690) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219142) (lf 1130496974353940492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522871) (lf 8781316788803793485836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 8781505950983259668512) (lf 9740205143286557491204)) (node (lf 58827831861283) (lf 7379562415175108132908) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399305) (lf 8634103152771341254720) (lf 14027399305) (lf 14027399305)) (node (lf 202317723713584) (lf 134702523744288) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 86321931657349) (lf 13422362635) (lf 8781587035567761784900) (lf 86321931657349)) (node (lf 3557187603) (lf 8855301945472603127860) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1117021358502264908) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 138001058758704) (lf 2056427) (lf 2056427))) (node (node (lf 2214830107) (lf 864774699795087384) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 1080963973643862070) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 8855491124144743727206) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 5903624711100845686792) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 109961632350236) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 16643981370) (lf 13356277955) (lf 13356277955)) (node (lf 16175128805) (lf 1130491477332590612) (lf 16175128805) (lf 16175128805)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 828753600833699860) (lf 286731)) (node (lf 12148056197) (lf 136349911810076) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 1117019159478976570) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407546245323) (lf 1130493676490096662) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647185) (lf 85765799510027) (lf 999900283486847014) (lf 647185)) (node (lf 103915460059301) (lf 131952938975276) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996997) (lf 119860189937736) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 134702523777060) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 1026943867054456843) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950537) (lf 131956428636256) (lf 16711950537) (lf 16711950537)) (node (lf 17249018049) (lf 134704134553680) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 9150638986443679940632) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 1008906380545622070) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130494775062216712) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 7305658325498614562824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 882806692101259286) (lf 4630585349)) (node (lf 15503646887) (lf 9150666010240467468316) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 12885524544) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 1103503964563554326) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 98964502642695) (lf 999900284157935664) (lf 1204243)) (node (lf 7449485359) (lf 1035922480751755308) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8634112164368642523208) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 8633850929201975492632) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 12214288438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 16107159664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1103492972534120516) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164750401552) (lf 8264952078723155656732) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12886466742) (lf 981890277923356730) (lf 12886466742) (lf 12886466742)) (node (lf 195719848542244) (lf 1103512759717183496) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178801) (lf 5682263784414951669772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 1071957876719599642) (lf 13221798021)) (node (lf 1515685) (lf 8633895976193365557292) (lf 1515685) (lf 1515685)) (node (lf 13490512069) (lf 12885934144) (lf 13490512069) (lf 13490512069)) (node (lf 110620845065368920025317422) (lf 1130512368456482842) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 131948912001031) (lf 999907981276201030) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 981883680853540916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1032268) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1130534359494672422) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 8855256894083166552088) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 8412580088802280210486) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034767) (lf 1035951068054077536) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 1130525565817438282) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 1035913683047759900) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 119852807847994) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007367) (lf 138001058463756) (lf 15504007367) (lf 15504007367)) (node (lf 3473723) (lf 7305604284502109274124) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13490135177) (lf 3506553) (lf 7010555471708161441828) (lf 13490135177)) (node (lf 90068884532267569981440010) (lf 8633941012189639344172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 8634112159970596012096) (lf 50032947060803) (lf 50032947060803)) (node (lf 17248952559) (lf 1130511269347491872) (lf 17248952559) (lf 17248952559))) (node (node (lf 6641530511650192507012) (lf 123151745384455) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 8043681235024925491252) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248573974) (lf 125358687682646) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056381) (lf 1103490772168654896) (lf 2056381) (lf 2056381))) (node (node (lf 18143888187405) (lf 117657945423896) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 119858981978166) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1080990362862747750) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7305577260705321746440) (lf 3293463) (lf 3293463))) (node (node (lf 55528357404707) (lf 9150485866255372320796) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 1035945568885194810) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 1130494775867523092) (lf 1974503) (lf 1974503)) (node (lf 3211591) (lf 999900281742016524) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 855785094202769428) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9150548916650155622428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 128651317035066) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234498218) (lf 1103478675795738646) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647215) (lf 85770362912779) (lf 7305793449980110340134) (lf 647215)) (node (lf 130304007577741) (lf 8412697176895033917484) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 128656283091016) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1103489671851704356) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 1080990361923141639) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 8265123228703135580212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983048) (lf 128658162139236) (lf 136354475983048) (lf 136354475983048)) (node (lf 1157561459784024256) (lf 134706147819630) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1564827) (lf 1116976278928293912) (lf 1564827) (lf 1564827)) (node (lf 35738356211759) (lf 8855473083357955145782) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 134702523547656) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 855785093397463048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 1071957876451164182) (lf 2483200005)) (node (lf 11208532105) (lf 7379508371979579588652) (lf 11208532105) (lf 11208532105)) (node (lf 126458200129735) (lf 1035933474257207360) (lf 126458200129735) (lf 126458200129735)) (node (lf 69826572574823) (lf 1130491477735243802) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 1035927976698888199) (lf 882809992917844030) (lf 1812127763)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 9150639012831959007304) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 138001058676774) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893321) (lf 810731499703140376) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1026920777309962294) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331803290) (lf 1008923972731666518) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3547567) (lf 1103512763743715396) (lf 3547567) (lf 3547567))) (node (node (lf 10805813401) (lf 7084369465202851627036) (lf 10805813401) (lf 10805813401)) (node (lf 175926223028272) (lf 1053947873035026490) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 1130485979237498892) (lf 15369789637) (lf 15369789637)) (node (lf 3309873) (lf 6493920523659648335884) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3441009) (lf 855785095008075808) (lf 319495)) (node (lf 1450121) (lf 900814488306401324) (lf 1450121) (lf 1450121)) (node (lf 1646791) (lf 8486484164185122619456) (lf 1646791) (lf 1646791)) (node (lf 131957436268774) (lf 1130534358689366042) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 29139004497941) (lf 12885426187) (lf 1071971072872398928) (lf 29139004497941)) (node (lf 16174686381) (lf 1116991671687921716) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078690807826) (lf 1035947767908483148) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 83567984459800) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12953526455) (lf 9150449851752004452406) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451415) (lf 8855473108646722584676) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 1130525566220091472) (lf 3244303) (lf 3244303))) (node (node (lf 3422904355) (lf 864776895462899740) (lf 3422904355) (lf 3422904355)) (node (lf 9445602263833815416992) (lf 8456339514) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040911015) (lf 1130514566540247052) (lf 16040911015) (lf 16040911015)) (node (lf 3277119) (lf 7305631306099873546252) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3416479) (lf 936849888569327652) (lf 352267)) (node (lf 128654404575394) (lf 8486403088396713525292) (lf 128654404575394) (lf 128654404575394)) (node (lf 99740291179273090748661770) (lf 8855491103254022799424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177937) (lf 1103496268653133856) (lf 16175177937) (lf 16175177937))) (node (node (lf 810733704834072708) (lf 14362001415) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388643) (lf 900818889976905780) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 136353804124246) (lf 16577716439) (lf 16577716439)) (node (lf 2007277) (lf 1103496269726875696) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 128653061865496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 128655075131446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510223393) (lf 1117024657439916144) (lf 6510223393) (lf 6510223393)) (node (lf 3490073) (lf 7305586267904576503816) (lf 3490073) (lf 3490073))) (node (node (lf 55528894275589) (lf 1026906483658948636) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 1053962166686400570) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 138001058529300) (lf 2040037) (lf 2040037)) (node (lf 3342663) (lf 7305586274501646270484) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 999900282278887444) (lf 1335443)) (node (lf 56628540203047) (lf 8412724189696705167388) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 900825483691229248) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 1130507970141470742) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 981879282806915079) (lf 855785095679164458) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 8043744296414825070664) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1103492970386636836) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 7084252369413516525592) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 8855419039062914973748) (lf 1499191) (lf 1499191)) (node (lf 136354475868312) (lf 128658296356966) (lf 136354475868312) (lf 136354475868312)) (node (lf 3219847) (lf 1103490773108179006) (lf 3219847) (lf 3219847))) (node (node (lf 1827007) (lf 8486276978811053899804) (lf 1827007) (lf 1827007)) (node (lf 69823216705591) (lf 1053942376819408950) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1130511267736879112) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 936849886690279432) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 7674737329858134196246) (lf 10000343173)) (node (lf 1450151) (lf 8633886968994110799916) (lf 1450151) (lf 1450151)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 1130494776270176282) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570256915) (lf 105557411708939) (lf 1071961177267748926) (lf 5570256915)) (node (lf 35737416622125) (lf 100067638165556) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 14362001484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 1130512369261789222) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094446217) (lf 819738698957897752) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 1116992771199549494) (lf 105015642742935) (lf 105015642742935)) (node (lf 745549) (lf 8634103167064992415834) (lf 745549) (lf 745549)) (node (lf 3227913) (lf 1130517868967493702) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 8633895967397272535068) (lf 15100813465) (lf 15100813465)) (node (lf 106115691389105) (lf 109956263641146) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1130493675819008012) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7305577262904345001996) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 999900283084193824) (lf 40133852274697)) (node (lf 32438747504683) (lf 1035922479140782124) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 8412724209487914467392) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040935654) (lf 1130494776672829472) (lf 16040935654) (lf 16040935654))) (node (node (lf 10182836931262867980292) (lf 1053947873035026443) (lf 8781532989073698357310) (lf 10182836931262867980292)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1080987063388209228) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 1130517867088445482) (lf 3080313) (lf 3080313))) (node (node (lf 119857237680274) (lf 83571339903000) (lf 119857237680274) (lf 119857237680274)) (node (lf 16711622839) (lf 8486403093894271664182) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357932669026382) (lf 1053967665586847844) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178773) (lf 5460866824533992112136) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 8265006121918684200988) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 15301640250) (lf 5570601027) (lf 5570601027)) (node (lf 127008828350631) (lf 1103464382010146836) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 828755799320117260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 828755801064947750) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1026915279751970860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14631395522) (lf 1080969472141819968) (lf 14631395522) (lf 14631395522)) (node (lf 141303419117745) (lf 1103512761327796256) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47830433718291) (lf 15435874311) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856932) (lf 1026919677798481972) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650839) (lf 126458467762266) (lf 16577650839) (lf 16577650839)) (node (lf 69826975227967) (lf 1103512762401538096) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 103914654638229) (lf 8412679151501408124952) (lf 103914654638229) (lf 103914654638229)) (node (lf 11584834533905444192282) (lf 963870384271835190) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345490641) (lf 1103464381204840456) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 828750301493461000) (lf 3277083) (lf 3277083))) (node (node (lf 10773348927599370608644) (lf 85770363306012) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55530505150531) (lf 1117015860944044090) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040009) (lf 1103496267847827476) (lf 2040009) (lf 2040009)) (node (lf 3162443) (lf 7305604288900155785236) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 6272631656766815633428) (lf 548869)) (node (lf 12148121765) (lf 126454307012636) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 125352782102586) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 1103469879702585366) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11543879812) (lf 1026904284635267079) (lf 891813892429758502) (lf 11543879812)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1008916274136842312) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 1130496975964553252) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312262) (lf 16643981323) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996995749) (lf 125356405981236) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711868617) (lf 125359358771296) (lf 16711868617) (lf 16711868617)) (node (lf 1720444884026638398) (lf 134703463465030) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 846763051944411276) (lf 8412724187497681911832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 8412724203990356328502) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564843680) (lf 1103472077786349576) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277089) (lf 7010501413119470108680) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3318163) (lf 828753600967917590) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8855473069064303984668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 8633977051981774651456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 1130514567211335702) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 12080021511) (lf 855785096081817648) (lf 3288604689)) (node (lf 3288719403) (lf 1026915281496997932) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 981894678385999944) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1103512761596231716) (lf 1859763) (lf 1859763))) (node (node (lf 1261021641035644936) (lf 7084324427007554584600) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 65424633159703) (lf 864791188308705334) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586587) (lf 136355146301546) (lf 6107586587) (lf 6107586587)) (node (lf 3293443) (lf 1103512763341062206) (lf 3293443) (lf 3293443))) (node (node (lf 35736342700049) (lf 7379508363183486566428) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732696719620923899950) (lf 105558217064506) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 8634112179769926238370) (lf 1130517864806744072) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309867) (lf 7674701293364533772296) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 828753601236353050) (lf 13221601413)) (node (lf 11879620745) (lf 7379517379178834346028) (lf 11879620745) (lf 11879620745)) (node (lf 1477224663142137864) (lf 128655746220096) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438324271) (lf 138001058578458) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 123151745237003) (lf 1071964475802632260) (lf 12013723795)) (node (lf 62125695672337) (lf 900818886352912436) (lf 62125695672337) (lf 62125695672337)) (node (lf 15034097864) (lf 15704342604) (lf 15034097864) (lf 15034097864)) (node (lf 7986667575) (lf 1103503965637296166) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393353) (lf 8412535036313332006936) (lf 12416393353) (lf 12416393353)) (node (lf 9076626847213796245654) (lf 7896071254737473241142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1567305452923486236) (lf 9150666044325327929434) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3195149) (lf 1103496271471706186) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454617) (lf 10469457948) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 1117002666804314170) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 1103478675124649996) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359035) (lf 828747003226963980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143287027277830) (lf 3424633) (lf 828753601907441700) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399305) (lf 8855464081656258527296) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792661942320) (lf 138001058627616) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 99516339658901) (lf 622599) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 864790092957876276) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1117024657037197388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056411) (lf 1103486374122078256) (lf 2056411) (lf 2056411))) (node (node (lf 15944730714125) (lf 109961363914776) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 1116992771199696950) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 9150639029324633423974) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 828743704423596040) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 8043681221830785957916) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1032250) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 1103472078591655956) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 891813890684928012) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 6494019607249497178132) (lf 286739)) (node (lf 15369412773) (lf 10470015004) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 126452293746746) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900334283) (lf 1103473178237517846) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 385035) (lf 864776894657298443) (lf 1071957877524906022) (lf 385035)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 123158724870216) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 138001058660388) (lf 2056437) (lf 2056437))) (node (node (lf 12282175639) (lf 1117015860944044039) (lf 12282175639) (lf 12282175639)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101141145) (lf 136354475212896) (lf 15101141145) (lf 15101141145)) (node (lf 17248952545) (lf 138002669437008) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564833) (lf 1053925884144992280) (lf 1564833) (lf 1564833)) (node (lf 35738356244535) (lf 8855464076158700388406) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1130496974085505032) (lf 6778806339) (lf 6778806339)) (node (lf 3227941) (lf 7674593206973476683784) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 891813891356016662) (lf 1409392645)) (node (lf 126456052375714) (lf 1080949680932519964) (lf 126456052375714) (lf 126456052375714)) (node (lf 117661167575234) (lf 963875879145537600) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826572574827) (lf 1130525562327777302) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 864791188308672519) (lf 7231979457584931782704) (lf 1543675923)) (node (lf 3154468903) (lf 8855491092258906521644) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8855473093253559795784) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1103478676869480486) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 8855211858086892765208) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 963870381587251254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 16644030584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 1103496271069052996) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516209168) (lf 8412526031313100505116) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1581121) (lf 1008911876090232890) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1130534357481406472) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211569) (lf 5903624713299868942348) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 828753601639006240) (lf 7231862348606289805445)) (node (lf 1351817) (lf 9150404810258172526636) (lf 1351817) (lf 1351817)) (node (lf 14027399367) (lf 963875881829974080) (lf 14027399367) (lf 14027399367)) (node (lf 110621361578709332299202606) (lf 1130514567479771162) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 131948912001035) (lf 1071965575314260038) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 1026919677798334516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 981902372551442508) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 1103478677137915946) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 9150404799263056248856) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639157) (lf 8486367065097252634678) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 1080987064327864416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 1103512764146368586) (lf 3326221) (lf 3326221))) (node (node (lf 2885984291) (lf 1116978477548388380) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 123151745384506) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007335) (lf 1103486371706159116) (lf 15504007335) (lf 15504007335)) (node (lf 3522875) (lf 828750301761896460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109961364447364) (lf 3539321) (lf 855785095276511268) (lf 109961364447364)) (node (lf 129204227498147) (lf 9150449846254446313516) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 8855473088855513284672) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194321) (lf 1103490771094913056) (lf 16175194321) (lf 16175194321))) (node (node (lf 702645114753925252) (lf 123151745384459) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 14430134471) (lf 126458199326806) (lf 14430134471) (lf 14430134471)) (node (lf 2105589) (lf 1130512369932877872) (lf 2105589) (lf 2105589))) (node (node (lf 2214830101) (lf 119856968712216) (lf 2214830101) (lf 2214830101)) (node (lf 9150449853405433594008) (lf 123157516910646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510338129) (lf 1117019159881777254) (lf 6510338129) (lf 6510338129)) (node (lf 3326231) (lf 7674512142180183867400) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275619) (lf 900805695837372444) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 117656200593466) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 1130496974890811412) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 7231979437793722482700) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 882806691967041556) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8412697168098940895260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 1117024657037197370) (lf 56629748359235) (lf 56629748359235)) (node (lf 9224444023324234301610) (lf 1130500273559961622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593105863934033926) (lf 900814488306286599) (lf 7674728331454972461094) (lf 9961593105863934033926)) (node (lf 103915460010125) (lf 8486484153190006341676) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 131954818023496) (lf 5436448781) (lf 5436448781)) (node (lf 2056439) (lf 1130511269615927332) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 1080992560946429963) (lf 14429905047) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 8412697181293080428596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159665246360) (lf 131956697071716) (lf 123159665246360) (lf 123159665246360)) (node (lf 3162371) (lf 138004682702958) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 7379472334386467536924) (lf 1826971) (lf 1826971)) (node (lf 69823350956087) (lf 9150620988537844842550) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 138001058430984) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 882806691161735176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 7231979443291280621590) (lf 4630683653)) (node (lf 1368229) (lf 98967589650476) (lf 1368229) (lf 1368229)) (node (lf 126458200121538) (lf 1080969471202000960) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129856897103) (lf 1103472078994309146) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3422740499) (lf 1080963973643681799) (lf 891817192172601406) (lf 3422740499)) (node (lf 7449468967) (lf 1080958477025542188) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 1053952272424058952) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 1103486373450989606) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 98966247473176) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 1035927976698921014) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 8634112172065223917654) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 1130534361507938372) (lf 3383707) (lf 3383707))) (node (node (lf 12953329821) (lf 819740899189112860) (lf 12953329821) (lf 12953329821)) (node (lf 175926223028256) (lf 1080969471201902650) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676933) (lf 1130488178260787212) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 828743704692031500) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3457393) (lf 882806692772347936) (lf 581639)) (node (lf 1515657) (lf 11543199788) (lf 1515657) (lf 1515657)) (node (lf 13490512009) (lf 8634058116775067467840) (lf 13490512009) (lf 13490512009)) (node (lf 131957436268774) (lf 1103472079396962336) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 29138736029701) (lf 981890277923356679) (lf 7305793463174249873470) (lf 29138736029701)) (node (lf 132504104607917) (lf 98964502691892) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698602707) (lf 1117012562409111628) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 1130511270018580522) (lf 25233924214) (lf 25233924214))) (node (node (lf 10404369013426299748362) (lf 10201022488) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115288719513) (lf 864791192469504054) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451407) (lf 1035953267077333092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1130534362313244752) (lf 3260687) (lf 3260687))) (node (node (lf 6644129827) (lf 105563585773596) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 14362001466) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1103496267310956556) (lf 16577781959) (lf 16577781959)) (node (lf 3309887) (lf 828752500785184780) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 3359103) (lf 999900283352629284) (lf 614411)) (node (lf 15704875170) (lf 900814491930394668) (lf 15704875170) (lf 15704875170)) (node (lf 99740291233317385855918090) (lf 9150639008433912496192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507057660081) (lf 1130517866417356832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810733705035423876) (lf 14362001419) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282388627) (lf 12080218164) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 14362329174) (lf 14967038103) (lf 14967038103)) (node (lf 2007229) (lf 1130517867491098672) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186389) (lf 131951596797976) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629402) (lf 131953610063926) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321425) (lf 1130480481410842632) (lf 15101321425) (lf 15101321425)) (node (lf 3162395) (lf 7674521149379438624776) (lf 3162395) (lf 3162395))) (node (node (lf 10773132750418740527108) (lf 1035913683047907356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 1080983764853276730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876169) (lf 1130507970007253012) (lf 1876169) (lf 1876169)) (node (lf 3424585) (lf 828747003763834900) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597587) (lf 3195229) (lf 1071957876316946452) (lf 1597587)) (node (lf 10846928735012479320070) (lf 8855446047466539712540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 109964048269376) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 1103489670912180246) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 1008900880973791239) (lf 999900283755282474) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 8412724198492798189612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 8265105225299742343240) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 1026919679543509044) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 131956831289446) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1130512370872401982) (lf 3227907) (lf 3227907))) (node (node (lf 999903581619568790) (lf 9150359765465805717532) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 69823216705583) (lf 9150666024534118629430) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 1103490769484300296) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 999900281473581064) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3539303) (lf 828750302701420570) (lf 11074084997)) (node (lf 12416508041) (lf 9150395803058917769260) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 119859653066816) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 1130496975293464602) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 5100748811) (lf 891820490707484740) (lf 10134659219)) (node (lf 62125695688749) (lf 8043600170231632674868) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298487312) (lf 14630469708) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800663) (lf 1103492970520854566) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876937) (lf 7084369463003828371480) (lf 10268876937) (lf 10268876937)) (node (lf 135802505322647) (lf 100064014319670) (lf 135802505322647) (lf 135802505322647)) (node (lf 745501) (lf 8855464095949909688410) (lf 745501) (lf 745501)) (node (lf 3260681) (lf 1103503967784779846) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 819740902544556060) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389089) (lf 13422362682) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 1103473177566429196) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9739988966106397196292) (lf 3473779) (lf 1071957877122252832) (lf 9739988966106397196292)) (node (lf 58827026571307) (lf 1053936877918699564) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646789) (lf 9150593972437638709312) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 1130496975696117792) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 105561572507655) (lf 7674737351848366751806) (lf 86321931657363)) (node (lf 3691421747) (lf 8043645206227906461748) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1117015860944044108) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 1130525563669954602) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 900819989488533558) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932668993614) (lf 9150666049822886068324) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195157) (lf 5682227753418909384712) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 15435874362) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130485979774369812) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 828759097855049740) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 828759099599880230) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1116987273641558060) (lf 24741897609229) (lf 24741897609229)) (node (lf 15705137346) (lf 1116998269160849472) (lf 15705137346) (lf 15705137346)) (node (lf 9445818464107209818288) (lf 1130534359092019232) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447000599) (lf 15435874315) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 98964502839348) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 128657491050586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 1130534360165761072) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386137229) (lf 8855401009271242670104) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 8265123229802647207990) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 1130485978969063432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 7231844327605877866504) (lf 3293467) (lf 3293467))) (node (node (lf 11611185315) (lf 117658213859356) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 123153758814266) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117024664420122824) (lf 1130525562193559572) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3195211) (lf 828750302298767380) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p38000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec16591e78e8e479643987aea3c7477404b51d9a3b2025a8f0c8610ed1477e3728c7d18ea18fc63751dd8ed2476e4308754a397365c02982ad0146399c72391cb024202d48ecc7572246040a8e2c23723890b3e3ac82cf0f6b1ca43da51d7800e108a004c2ad0dce1b9416591810f5a002402980570e32384c712879f226209a43018e26a3ab01cc03a8e3ea3a3474474751d382f645ca8e8c27b1da5473e4388764a38b1bb43759171053a266c0ce8199032a063c8e48075056647147458e0d1c72396475280a7095a37a488481211d1e08fc6c44de982be058404180431bd147164cd917123920acc03a818f033206748e28e631c2e3bec25691cd239e364a884c0532211473e11f8ee4a39b014c01580a1024245ee02f809722f61ce28e2c99b22e247240e7818f032a06640ce86ed0dd60a7413d82412389472e70d8f1300a612b404b51c58dce1b9470d8053238a120478551c984823b4a8e3c84b0ef9471615980750dce1b942538603153209a43d0871d0ea6025c0538e350a5a39ea74bce971b1210f474d51c3856601d47798e9f1ce63d3413d80a7095a46028b8c6e503c1266e37686eb0dca266c8b8919723860a740f0c1e104ed470e8cb91bd1e2d4706224840ca37f16f421351bd877a0ccc1d651b3a25a0b2a8cbcecd237a3bfc8df899b23660a2c77082af00ea01540ce8f5b10ae025c3aa87210f2e460c18e9196a37f46f477f818f1cfe02846d78199237e465e8cb83aca37f1a8c34b8251068d46f68b88ea91d9a07344cd8279032a395403991bd2376029c0c78e7ea37b215c0ce8f5aa3770aa402a809723021d541d78721075a1e5c18e821ea2e346cc4cd8279051e0a447708eff00ea0a9c0ce8199031e3d6c7198e7f10ae014c05380970eaa1c843cb91711d9a46048dcd183075e0c741d65171a366266c1478ee100ea0a4477f82a7033a3d6c42b81991c66014c0c78e7f014e025c3a887190f5a09e416583af22e20eb28b7d16f0f2546168c08857230946de4388792a367376c4cd91b1031e39fc04d80710dda1bac8d98ee1054606740cc81951eb638cc72a8163237204848db51b980a6215c3928097055e08c476651b7848e36ba8dac8730ef146ce6ed899b2362063c73f809b00e209e437386e5050e09dc75480210062065472a816300f61d1438c8777033a06642428f5b1c663d4405a852d02a546c637686eb0dca0a8415291af83b609da8d6c8710fd546ae0a9809723531de48d3c8730ea5266e4cd8f16a34b1e040d64725816a014c392499ba32a3b840c78e7f13363bfc1de83ad063a0cd41998e331d9a014c0e882af048a094410f8ea91b5e1e4c01580a10242468e38c873900bd266e8ca8ee1133609ec754827d1bb6011473f824b1b5e468c0af8082a347014405382a700ea06740cc81951eb638cc72a88570242442605a80970e4b1d443a987550e321c7439087810ef21da40d681530a96041220dc0a700aa06ac3c087850f0e1c6439087250ea21e4c39e87b3012e0884033805f05a216f420d84b1005a3d147ab91091e6d46863b5919f90961e628cec10300be466e3b2916f90e21ce2549c78310e61d7a4cdd16f0dce1b943508697033a06640ca818f1eb638cc4cd8f5122622a4a8ccc03b22392a4e7a284ff09ca2a4a8cbc3bd1e2d46563728272a32700ec04351918e521e6a8c7c1c50b0d463629684811ea1462e89884fea31321ec421c8751085461e3cd80970e521d628c2c1911eb5460e0e8821ea3030b2c8bfc09722fb1eb48bdc8710ea1266e72a8e7f1c061bb4373852d133645e60c29177830645d602180869c07057c0b081631c06376c8b9c0430105215e37386e5095212947a291311ea11cc63988856a1f31ad487c517186663c5a8b7c19d032a3d6c2918e548f8b1b9432e47358e6a1f128a7d14f0f8d45b68aa916b8e6e21da8b4c113068d459e35b86d6a2cb1ad4382514ba2961f1a8b1c2e122c31b6c17f915f90ca457643a87b8a2b71ac48ad472f90ce1cbc3ef83b48e6f1cdc43186daa2b70bbc18a51598d6a1b6a0eec1dd0045455e39b87daa2ab1b0438251538e6e1f6c1db47c190f21f023ddc7bb076e1cbc3ef515190ee453e43c87b6a29b0b7c17f4a7d81fe0cb23baca9f0a8229f2399c7330ee9452e43c8862a2931cbc3e1832c902b21e440a514790d21eea335c66b0df5451600e801f0b4d450e07f84e8a2830b240d383b8a27f100c00a87e710e21c5a89ec7010cc644ee43b887910a144e63608397065544de00b801f081544d60ed828d04e144ce1f6847ca2630fb4242512f8d620d7c1bf8312a25b1e4c895c8710f5944a61c086faa24f10c4366842e827304e403751258fe2448e425876a83bf10c42e685d70d5507760ee81df0d554486371911f828a147288ec1432237119403744e1818a138288cc49b097d445e0a1911588c201ba095c12b222702fc07751118dca3052887c871100d15f62be86faa21b368c2968daaa2170f9c23e51098892441e1f28430a20b1174037421588a6132a102c4d909b61aa43498313042a0814011510387061bea880c1e104e143fe36c85ad21fb2194417c875105d43ee35a85e30c5643e636c870321ef218c87ac87910ed43ce35d86daa1e31b6c34182fca1df18c43198096a1db0b1433450eb85ce0e3c1ba50e983c208ba873c2c50505) (ReplayFast.packedGroup 6 0x9441258e4304f638e23aec2791c9236640c98e1d248e3744900924902e637dc734811d032638749248df700a6040c3b2876b10e2212c3ae879901b2460c01a8eb9046a3a4a923c27f04fa3a4c1238ee88ebf491c724875f031639a23afc1931c3a0284090924b00a209e402f87390e7621c443987930ebe460c75c80d91ba209fc13e8e9304623ba206cc6e7249237dc06c815f02ba005c04152498dce4922925c6e7004e00a46e88df7249303040ba815ca48f014403a8195033206740c78e051ca638d4050812102061dac4258757012e491625291f11c9d490e1aa835f15854906173839d06ed48fe372866f0cb121de43c887722c948f63af88730e751cde17083770e6e1f1a91dce3f0c06393a886d10d1b0148e615382a91d591f161d6822d0f8946c625484a5236136c691c923b1b6205846db523b82da058c6f052399bca38d40b38db8a46f48cc91ac6e50cba17b432c523385761702918c0550eae1e6404b8649044d48ae1349221812e469c3d04ab1a4422ac46e252298242017a913c6e70dca3b6c8988ed8a44721843cb5221850209f4743521f8f0a4876430873c947b015451e492d80e624b28e5c121035546e637386e5094e12ac8d8cec122623af269bc053012e4774084471d816a24b22e0c09313361b9c37291b103321c742e08ec11c2244c475e91cb0e323ab469b818f1cb934de03a84ab244517060cc8093239609342e0472190f21f1a38cc6e70dca487a2e0c0550b821c740cc899b23620ab437386e504ae34dc8988e271d3e368c0e680a30056487438c82cd0c5a46e238cc0550f5a1ec438c87210f261cf410f805f063a04841d683bf1ce5487613c827b2377465476d4d3784ae1c7469b91f11d3d34de4cd91b103321c7469b8055055a024c0e691f11b464874051802b237308843c987190e72017c090818f1ce534de02a82ad0dce389c7068d7f1c4a073405184ab0b860884394843d22163882496c1951c791706049869723621c7449683ad0d4606641a38d37031e170269bc99b0dca46ec8dc899b0dce1b9434f86971a6d46ee37386e5244124b638e81990dce1b9449691bb2443389c90f8e12a37724b438e81992362024c4cd86e70dca1a7c34b91bb1a6f44c42f18d371d5a487e13b8021090934de37286e722621a8434b819d090a13fc01082771db23b7c2e184e51a6d46ee37291b99db63b041398277031e09e40e58e73032a029c7278073033a46ec2568f4c925b024c0cc91cb077e170603a871d0332266c8d882ad01261b9c37285c11d82384472e9131244212ac75e45c1a362095c424824d00ea1c740cc899b055a1b9c37291b904f6383474f91311d3612ac2e04849814e028c6c2471da362487c91380a701461c741df92288e3b489c496922b03a2266c301921f00aa129c03b91b1055a1b941d6831d06ba460c3ca87970e3a1c843d0884904d209ec16182c718ee31e463a864d0d6a17cc2df90ff18c9489e4cd922b0c06489c90f892d094e01dc2e091b0a3bf1b9463691df0c6a31e28dcc1d100aa09a43cf87a10e321c743d6879523720b2a917c36b164b0d6c1d645c183a2015415686e52376025c13d87510eaa1c6439087ad0f2e47d48c185c1063a0c841d683af06da0d7c1688635164a35cc17e922da2be1b62915d227243e266c253807723620ab49159195031e397c91682571b1d48b68e6824d1d0d48ae90f86ed0dd648ac126829ca45709e490f892d1336129c03b91b10dca09dc0c781cb2376029c051922984ae3612913d21f125a266c2538077033246c437292271c2609cc13b818f04f2072c70480a72375489e03b82ad0dda1bac372825b0c06074412b824d1afe383414e80a304f6484c1348ab30c6a48963d091e50599487e04981992397063c8e54ab184f636f209cc03d027124b6049892d1d6928f6014805e925b266c04991b10332487c75686031c221bb437586e5244a39741df83ad06b60d741a78257049a363414e8e8304f62acc5588a5f125a28f435a811f22c548964cd80932362066470884a700ee488e156922184ae09346c691cd1d05487e70884a700ee0ab4372827304ee07fc741818f239639748e682571b19487676085c31e71486e4398746a2ff45fc16652198dce1b9471e8e4f0b8644c47265217a1ea20b290ac0450105484e03a805503a247d413492118f2a483e43987a0a3b7476c3cb520d838a0f52905c045010d482602a91f4a40f058c04b807d240b1d444388744a407027414082cca40300ec04151d78dda00ec01e81868e5b025c396875a8e531e4c3cd87190e521ce43f991d6a3ff1d5404b51d7a3ae018a8fec8610fdd47ee3cd88270fe547e611091f7839609da8fac1d1044147c637386e50901472e37686e90d461a5c1a383d5075947161ef84e5084d46c64cd833301263ac415b8199032a063c72180731dca093412b91f486671b9c37284a709563bcc8988eee8127266c8f891c5031e1bb4374809307aa0eb418e833d033a065477280751c36090c8e54093856601d48d8919504660ccc11f83ad075e06740cc809323ea470c6dc8db51b7a47346bb51f59cc63a2c6c991cd1c2d470e03a827d013a0022049c6e70dca024c25384ad0956470c8f9d1311e8147c68e291b1232a47228f7c769020547b625681911dbd47ae02f800302050b3e1678096a3d3)) (q (ReplayFast.packedGroup 6 0x40c8f08784a4cf212c3d2526582463822931c80f0fb21d3a930c7a724b7209c3a652598522485292bc8670fbd1cb6396880ea4ab2c2c4ba80d51411494e21e8e4aa4a31e9c00a924f904e1c9a923c1930dca065c32c8e2f0dfe38ca8cbc84b0ead454e3398658a2570ef41d6498f88a213223e3d1530f8d219e434886691bb1d6404b48819c92064c70e481b903620ac44047c5823a0bfa3aec2e105fd036637386e501b21d744c788dd03261f147748e1d00a6062c73481971e4a465c76a827722e200840ed8eb9090a3a4c1548f2100ee12948955197814e1b9403a82a7232e3ca432c865d0cbe16f48bf921309523ae42ef8f1ea32f12b41538075014e025c3a98f0310e61e84120826903a23ae28abc2411e0544ae8e68f03173b095c6cc4b899d262e0e1198f02929709dc76a47c583261bb437487c512964954536494b8dda1a8c34b86eb06960d148b8823306aa0a744ac47c58dda1a8c34b86eb075e256449d834b068a45c43e2493b875e1b944a5893b22211e7e3cf912b059529b63728b8892b31b9452f8ab3072629b246ec98f1c921d7406c86ed0dd2256471e88dd079a0f441aa8b8292b3392437686e90dca45c44ac8b9d14be2acc1c98a6d06aa0f325cec6ed0dd62e724acce490dda1bac4ac8b9d853a08cc7234b8992962ed24acc6e512b2297a5c1c6e70dca06340c881bf1c0a394c1918b9d1706153c5c44ac380aa1b948c1821f23ee38fa46ec98f158623740c68e34958738f472486a30d2e1b94702834b0646252c59c48dd9c7a01543ae8e43131e392415580d90dce1a8c34b86e50762029c5da88dd18ae31e44a591810696155c0cd8e52931f1d740ca92371c8523263cb821e8f8b08cc14e475d81b21d740ca80d90eba1f141d683bd1c8d1f1606c88c90eba1b943e282d305b246545578e3f047a1b9471e82af242616f431a8655232d1f1606c875d0d461a5c0cc87c504a60d1a3e2c19d1ca60664702818f1c6a08c411d87c522e238e46c0899b1c7e475425682b3239923263ae86a30d2e1b9455982d3075a0664129823d068d1d763ae86a30d2e2324724898f05a6252c1299260931f2324724875d0d461a5c3728ab307260e745368a4d06aa49824accab3073a29324a5c6e512960e3c1ce8c7892971b945ce839316a1232612988c891970ed48ab87c69193064c3ae86a30d2e1b941a288c905a62acc4658a4c91931a8c34b83450eba1b944648b5118f2232e1ce8f0291931a8c34b83450eba1b947818393071e2e723aec6a30d2e1b948888a5f05a62ed43ae92570326094c1a28ac28ebb06543ae40d99196065446588c901b21d76723818f1c6a1b94917825103321d744ac48cb91920364465925692770e5c59c48cba2221a8c34b86e50326094c1a28b3924b2263c5da48c981b2444435186970dca24ec4a58193248e2324774924f11962ed2927c6ed0dd24952464c6e50dda1ba446492551769490e8af82fc9193491c0c991110d461a5c37288c911970e5c9278b3891930b0c15e8279232a064c37288cb1192387476a924304f609f475c8e931ba20744125924904da36646fb87a32496047c430873d00bd491e0c991110dda1a8c34b86e90dca0f341a28bb515872ce44c7c3971e05252e7238e430dca09e41398e3f04f6093471c493b84f21b948ca81951c7e391c917818f0332491c4ac8e350ebb38140908d8081b31d740ca80d91c8d1a3e35f85510e0903663ae8279232a036434787c710f21edc37386e5245e063c0cc8195033a38d47028e3f23aa394c12e92471b0204844c7894b13060d3c2ab893b239a2b8a3aecac30eba3ba41298ac31e051d7606c8ac31c92064c70e8279232a3b5412e868f0f8e21e43db827b04fa37449248df7015e1d74571c2e105f90366561868f0f8e21e43db827905ce2b8c0ca91951daa097406c8eb9249b3c0c921c23304723a4c13d8ee881b3065413c91951daa01d40c98e1d1e06036413d8ee904a236640cb818b1e4a39a48e6923d894a2e6e8f88f2081b33c0c13c86e51d260bf412582451b323ba406c8dd104fa3b5451ec1db04e90366051924b032638749248df7015e047c51e923d01b12b8e173831d15861a3c3e388790f6e09e43728e49232a0eb471f8199031e381471a8e47245e0d7c1de92471c86360413d812105fa24ea561c2790dca494c561925f0dca09e40c982731c260c8c8e48eac9587494c34787c710f2218c13c86e515c60e4c56182731da52b8e929838d24a2064c9314ac38dca2b0c1aa835d18f2456463b4ac38dca2e745a8836d22b22e6a347c6a30d2e1b94926838d24a60dec17382e124c6064c92883930d1e496c119924306962d42347c6a30d2e1b943479243225e0d14561468f8dda1a3c35186e515c62d441a78312a4c709e4372925f84e638fa929d25324be09347235261847a0d0a92fce3904f6390c92bc2531c8d494e1c686ed0dd21b94929839d071e31e492b92598dda1ba492c525383260e34928839324a5497635a922ca4b7064c37686a30d2e1ba4372925aa4a7064c37686a30d2e1ba4372925324b70d145a8925983160f3a929c1930dda1ba4372925316a2495e129925583160f42929c6a30d2e493a928c6a30d2e1b945ce8345249f09041a5524d86ee0de417682e705c209743ae475f83260d123aec75f0eba06546c08e47248f) (q (ReplayFast.packedGroup 6 0x22f40c5819500a21b9c37281d9250e3ae472e8121236247149148ead232a09dc13c801d00420574242815f1d8201dc96188730e8e01ec6e0928f1d620ec41559180a5871d4c3c18097072a06aa914c8bd238a46c4923818b1cba04840ca8eb9250e014403a82b122f5471601380291b8249246f651b18dce1b948d841d98dce1b940ec8e9b894a12b425488570cba177c2408f3883b3491c0c5819500a207643f588710e723a6c01591c5245239a28e2ce9b005607643f588710e7245c4923818b00a2471472f9229814248a28e2c1d90fde21843aa818b00a2016403a82b1238a025c0508849258308e473152bf8c06454c73f4e9b83b21fbc43087550316065402892bf04664a847498e5900ea0ac474d52bf83b21fbc430875522e2062c0ca8ed3046e01d474991c580a20ac47338e9b8142025a74bc3b105a1076692381d9238a08dc02880590dce1b9474f9131090a3a6c1eb83e709ca3a5c21052a1a2e23b4c1198e86a38b491c0288195063a07648df9171238a47228dfc6e70dca3c8489884851e3e00841eb84e5237e08ba8e2c075248e062c15891cd0482399a0ecd171248e052c06c818b032a01dc0ec86031daa397c15c8ed30466473474341d9863a491c02892a103b216f48e292bd0bbe3a6c1198f08a57b3aa41198f1683b31b94117865d03b23aa2950c07722e2491c0c581950dca4af432e807722e201442de91c50bbe3c7c73892a11db14af67948e7f1dc24a8615891cca48f22f40a580d90316065c0ca819300a238447048e1d1c5e45c4050929d1c2601d415880970eaa21843f79247063a3884713860323b638ca710c0510dce1b9489884851c4a00841eb83e7045e38842de926d887a108a923c193032e38bc94e81951c3a22f470891711c260ac40c58e090142014403a80970eae212c3ea91db1c661bfc1d383b11c3608e470b51db8dca175432e48bd8316065c0ca819300a222f48ed8e091c3a38bc05082b5253a491c95080970eaa21843cb91f78dca460c10f91f71c25491e0c9819523b6387415a818b1c12028445e86a30d2e08641a5814b01b2014437686e907a2385c1d888b1248d476e0c5805923b649b4955c0a11092398a936c8bd0316065c0c9805125560ad48ce92650242379473d92491b7201c495d879b104e49b295dc6e52306087c95cd1f71cbd467602891eb104e1e6c10f800f000a46728edc8bd0316065c02886e525560ad495c91db1cf604848f588270f36460c10f91f71dbd47ae02887410eda47aa95cd2ab056a22f40c58051014202646dc9249251e379472f811f015e460c8d08102a3b74aac15a88bd00a21b948ed884b0eae1e6410f8225001a16f404b865d256b12b442b51dba5560ad445e8193032a1a8c34b82190696052c06c818b00a21b9495a92ad257222ec95d82d50cb22e8473f862d21de476c11252bb967e465452882611cbd4ae60c586e50dfe4ade9458e7ea56b1e1c3b592ab117a064c0ca86a30d2e08641a5818b0dce1b945c292b10dfe2d246ef82d90cb239fa955c8bd03260654351869704320d2c0c5819700a21b9c9258e691e4a0284090805f0e721cf439f887110c2212c3b28785255a040c0838b85015a154495552b38ce239fa958c6e7170a0e4c59852af9ce644c473852ad8f0e1dac02886e70242040c08380ad0a964aae0ae92a982be06b2952c097074e4a8e3ab929b90961f5294cce5f24fe39626efc0510dce048408181ab015a4a6a45ed299029603640c581950326014437686e91c12387405082b51bbe0f4494b83b1248e22f41ce88e0a48f064c0c58e09032a38741d881971c5e4a7404b91810ea209e443891950f5a384c16882610cbe491c5dd4ddf8326065c717929d032a387415a818b1c1202840a580d900a21b9c37292a1012e1d444388745254636d401392a524ca377c060815d02be01f403d8279090246547138e130916180c953ce2b22a638ca952c193254636d401381971c5e4a740ca8e1d056a062c70480a100a24a848bd51a3a3461d42951c193032e38bc94e81951c3a0ad40c58e090142014495080970ea221c439c92491bbe00a4091805ea54301d40388e13253f4a3c6da529d8dce1b9425284a91c4e44c471252998316065402886e70dca0c8c9258e690142048402f87390e7621c443987510eca1d1c94c808f05520abc7748ed5232a4a3c13b82791ba2007403d929b82be057294cc195031639a409080a1032e3c9402886e70dca4a646fb80af020a139478f91311e4201dc2528096a53306540c58e690142065c792805124923744038923d012d4a5e77483231c2d469e00a8097234e1c6a3d3c8270f4d46be0cc83429d171b9474591af1da14a5619a912aa527066c76f5291a522395293fc1db24fd4a461b88ee08fd321843f447f58fb21fd2947c6e5051609ca946c6e523723b34945c6710cb148169028096a5131d4c04b51a986e2025c8d48150a21f025c260910f0ea14a1e050818b1cb94a1605880af1c7a064c70852839da20dc47745281a4ae0ee26e6c15f02c649646e6527f8dca0a1c13a5265823e499293ed21f035549e6028809924f149ee05080991cc6396492c8db8a4f301ec0309277a43a1d2293ac0b5020549ce1b88266a4e301d4133526f87260ed2936c759012e12948f88e72a4d721ec3e4c8750f9149a602880a10356) (ReplayFast.packedGroup 6 0x6c41eb84e309ca15cc7848f0f089e10ba392c1011c8e01cc09080a100a249fc6e68ed30e4a0abc04b84a523e23c2a192c0511a6909160ec8121014204040288245064a2fac3a58e491dd202d493a92690eca057c0b188711e36374439c806124b200ac749474b848a0c9409080a1056a4672192c245034203e4080819f03b2048405080511c7a3ae405a92750e9649a43b48dc102be05844308ded0fa645cc8f58ead05620c7e1b883a2848b068407c8101033e15240ec8121014201441228e3d1d720c9418f8eb50e9637046ef815f02c237b48b991eb1d5a0dc492388bd0282254a923c1011c7a3ae47568371056209e46f68eb500e6014437686e90dd63ac41e8829d061e2b1417f87bf0fca220c5dd918123721c028f5c27900a24a3c1478eb11d060aac01582cb00be37de90e87b09bbf1d2c6e081011c7a076409080a100a21b940d584190f0e0e6c1b8884b1d5a1ecc139928f04f20b2c758474b820238f403981d90242028402886e502c606ac20c878706e2212c756874b04e609e4013807a917b01cc372928f24b23ab474182b106e2073c20c81611bda45cc13c82d704ce19643d08ecd10e646e49444419816a01cc6ef8150848b068408081210142014437686e906463924781894b00e602d445e815f030a47ac0d583d10f0a1e1c947886110963b5438f873d0ed21d5c1578105012e138c1228061002a10e420c83d7085e3c7a122c02b048a3a4a45ec3231bed07661d781d9063a0eb445e832323d637de78d81011c9202d40d080f9033e048405080510dce48a4030873910e21d9408284e30ad615b46fb5229804a009c0428dd09bef040472480a100a2018439e88610f0a37dc0d6494b8dca072c0e8894a9e37068407c8101033e10e478d92291e453c6e21f8f1b09e63c7a914c1011c9202d40d080f9033e04840508051245204143b288710f0237dc0d692398ada131a6fbc16102c637dc1c88dd0a4531b9c27185770ad547ae080831d075a0c8c72480b5034203e40cf812101420144373815f23d606b43c288610e7a1da48e2810509c615ac78d85771e453c6e21c843f08823c7c78d91ef87ca10ba8f5c1a102020c741d683231c9202d407c819f02420144373856d0ad6138c082876510e21ce48e2843909e63c7c21f84c71e45471609091a38142379602880669bbf1b9c3bd877910c221cc3b48783020a06b4271856d0ad522f61d781d9063a0eb409081a102021bb475c838f072e3ad44ae88bd0282060a45ec1011c7a27440b081631bda37041c8c0430109076609080a1020201440ec82231c7a01cc93a87650ed621c442587390eae0e4404b88bd1d0634d6015805e917b0284028805f004a009c6e0925901063ac41479238873f009c69a4391a3623b240ce8eb907624a347584223824202840808beb0722390c1118e3924fe0e7c71f42238242028408080510dca07348ce91eb056e209c72a879b04450e465f583910242028402892750eca21c439c88bd1b92009c02f4beb82420284154919c917b014409092750ed6212c3cc876510e21ce405086e5117a467402f82b7000a00ac5f58223844616f432e4d3582c601ea5f5cee124fe3aa245ec12101420e7e157919c83b3076437681a1020206141c8c05102420e4493a876510e21ce43b5884b0f32048405080510dca467402f82a9055e0adc002802b1d16088c94785bd0cba3b821c8c121014204048ce82a9055e390c9478e3e83b304040af8121014203e402886e70dca38f403980b524ea1dac3b4884b10c21d5c3bd815102a607642408ec083b301cc35186970a5a3b240ce834b1d7224ec1c88471012d040637386a30d2e1b940c98195032e062c45e9247020207641a592871d723b2472e91c524523ab48ca827704f20074010815d090a057c7608077073e0ec49588eb1255a4a3c4258dc10e9601ea1cfc121238a4a1c0d592690f0e4a144258ded0e96492403d8dc083b31b9c372917103b21fac74d839e8fd701d403b8425a3e23b6a1cfc1d922e20404923818b032e06540c98051084a3b5472f80a102420e7c04b87550fd6218400191ee873f45c472f86970dd21b9435082b905563b84768865d0cb219cc2ef85871dba13fc76c857309ca34d41cf8bea8fd7491c0c591711cbe04840508dde884b491c0c58195032601443738425234649940908e671cd21fac6f282b1004e030404b815d0ea2057c438874500f609f496051a3884a0404923819500a2468c001924b02060ac48f14425831601640508849084a398a8d1c18b00b2468c95581952346473495fc05122f5473615882a71dd1468e0ec9247029603640c58197032a064c02886970dd21b9435084251bbe025c15882b304c639a4794865d0cb219cc2ef85871e4613fc78f857309ca2faa6efc05123451fae6dc92491bc910960a580d903161b9405080a51cee47c495f8e7283b345c408092470316065c0ca80511e4a39ec76f80a100ea0ac40ec80970ea21d5443888610f021da46ef83b11e2608e477d41d9832e4b0c8f88f4c8203491c45e818b032e065402886e70dca0c740ec8ec91e4a39ec8b880a102423b7c7898075056208cc752802b039e473402f873910e21fac38b92c31e9a44c42428f4100420f5c1f3822f002a3ccc2de8101087a1092961c6e50946129c7a08f5b0e8f177c32e41d9a48e)))) (q (q (ReplayFast.packedGroup 6 0xc840ec81010dca063c71a876b07c20aa415782b71cc6397c73f919505ae19621f0c0510dca399c1de8e6301460f8473f865d0cb216f432f82d10f6221843cb822123ea4ae21f1c2771cbd0f8631585c08643019c080854d064e0c84724818f1c690c9e0c8819d1cd10c8607c80670a9a1c941d781d90d461a5c372876b069639a445d832105520abc15b8765252d0c864a580b500e6014437386e506423c8c052849f012e1d443a9875510e221cc43087390e361de43cb82210b7a197479485c31e3e44c4790852d02a6057c19383d7000e0ece218843900c50c9e028922900290c8673488bb1e060c9c190894b016a01441f082210f36209c3f983e31e42129429683b287c71b9c3729131090a3c7c1eb84e50952109a1f0c6e50b7a197479485c31e3e11442c19120876701cc02887590e4e1dfc04b81530146057c91483b3002a1f741f083e310bb21d442e868a9177252c05a807300a21b9c37288bb043e1e6c41387590eda04242728f1f22623c84252852d012e2e1405285511e46160c5bf48bb8dca0aa415782b71dd21d9676a8f290eca09ca3b5c1d900ce1b940c783ad063a016c15482af056e398c72f8e7f232a1d9616a865880b7014405a87651ce614b4252807300b24aec3cd88270eb21c9c3b6877f012e49d408481531092029402d84e309ca057c73b8e7124f6113c0e6842f07ae00523b2c6e70dca44c42428e710042139413b81091cbe1dac157919f23051c96792818f1cf515360ec806701f2040402886ed0d461a5c37586e5071a0ad4191834b256224ec2a6855700e618dc0cf87251df6028c8ce811f1bfe1d2c59f8371029a3b7c4df827704e605ec0ed82a48e971d2c112879b104e1d6404b8645246a3d6a3a5c6e50b7a18fc32e8f5a8e4b094c789471d80e60ad402886e506e2053476f827704e64a3c0e582791bb2087c04c802700f6496c3cd463786460ad40c880b500e60144373871d1ce218dc73b85770ad6138c084876b10961e6495d463783220144052849d0c6d1c760c8807300a21b9c372913109e639cc2b584710aee39dc0528637812e1d5443087972575155e72981911c69153649d832325620ad41c680f902021a5c37286a10a92067c2a685570dfe0e4c2aa8e55165e19742e984fe8aaf040402888bb0c6e13942a98e4d0aae025c3aa88610f2e2b0a31bc8bb0a9203e408080510dce1a5c37286a116fa13fc8988e4f094a155c04b8d370eaa003c43088c88aaf1b9437391310202028c04c80a51c8636dc728928f0b06113c91d84cb0ce639522a6c38d01f204042a4819f25621b9c34b86e50d4201cc05a852d037a0e4c0a689bf036a06e44a88b8d0a9615345be8d3709fe029402e913116be113c7a441bd816a01cc59f85570a9e155469b8b33165e06f4280893d00ba2ca20ecc06701f2040437386a30d2e1b943508e3d1cba063c0c8834b1d723b240ec82230a5a3b0489884851d7a13fc01084e504ee3ab41b88b2f072e2fba111c6e725620e3c1cb8bf883b3019c72e81911d9246c407c818f1d721a8c34b834b020238f403980510dce1b940ec8ecd0cb2197c1118ead04ee09cc0108279090a3b04296824505ae3ac405182ab059d09163738b4918b60e745d6422380ce39740c88ec901f2063c75c81011c7a1b9c34b86e50d420dc41118bbb175a14b42aa8ec123162eaa111c0671cba063c75c82b10dca076476686590cbe064476491b1036e088c75883c71d69088e0808e3d00e6014405182cf04f209f413d8dc1242a3a0a0ecc0671cba064476480f9031e3ae435186970696040471e86e70dca1a8437f81d91d5a0dc459f8bbb17f206ec296895d1d8203fc89884ff17dd07660338e5d03223b240c78eb90dfe0ae48d881011c7a01cc02886e70dca09dc139802104f21214760852d18b63ad41e38eb101464602033c1d9048a019c1118637063a44ac75a4637844607641228067033a3b248d8871d125a040471e812101420144372927524d21d943b5816310e2212c6e087810eae4a3c0d880971d5a15cc1598ec522a63b32111c245033a076403386e50b821974111865888370f9420542239d92068407c86970dd21a8491f85d30bd63b142c38ebd09fe15cc272843f193d019e0ce81210142014439288bd04461e143c3886110961cf43b487970eae1ecc02f812100a2000c08284e30242028402880670872106c7458efb055e47d427285bd086a3bba20dc027000a000401280a100a21b941548d3505a2025c110815f0cbe18dc32c841a84471c9409080a100a206ac0af82230eca1dac438884b0e721eb43ab879900be00940008005004e1d2c69ac6e505520b2c1688097044209e432f8637010619646ed474b810a3722111c0a1024206ac0af81b1117a1ba4111831d075a1bb40d0872507aa067408080511a6a02d40b181050e9637647528dcd808a021269ace391ca61d2c08280ad015e3784024830f028203b245ec6e904460c741d686ed03421c941ea81210142040402886e5064a1ce439e887110c21d943c287b1036206ac45e8e4305520b2c13c827b24bd22f60af819d016a05840b181050e963bec6ec8dff05520b2c13c91728e971b9c2a58551245e2612392c223063a067409080a1020201448958e471e2601cc05a87251d1e00ac0e683250e721cf443888610e2e1d943c28015020a) (ReplayFast.packedGroup 6 0x1c94739852d04451d662de84ad0dca3c8478f8ed51dd214b413b8273004209e421b82cd09c618d42b0474b8dfe1c941d8863704451c9603984ad0dce316c3f986378a5a3bca1d9c6e90dda07640cc818d07a212b408086e51c7a392471a8e431c7e1bfc1d8827711c2072c3f941bd8dd21bb40ec8199031a06941e884ad020201d40de8e3d1c9238d472181d107621fca0d2c4ad074e040402886e70dca069406c8e3d0766475471f923b012e180c89884850eaa486472683d707ce218472587ef24d90ece08080510dca09dc9478021039636dc0388027012e0c843a885bd0b8621c4726839f8e720eca0d2c4ad074e07640c6819900a21b9403980970ea21d543ab887110c2212c39c87ef0f2e20940de854d034a39747348e731cbe4a6437f852d04ee0c942b0801d2576046c271831d0231069625683a700a201cc04b875510c21fbc0de854d0eae212c412875110e21ce43a281d903321b9431b87250dfe06942968edb04e64a3c13c839f1ba91c9603986e51daa09cc9478279073e37420d2c3a703b206342ae856d0ae6069476c8edd089e19ec26541a582021bb4373928f24fe061450d81a502c60c946de4637895a0e9c0288073012e1d5443087ef037a15343ab884b104a07640cc869f0d2e10542f186371d723b0437f852d0ae2157231bc4ad00a201cc04b875510c21e5c37285c323f21b9c76a8edb0dfe14b46a0454d80a21b9c372846b090a00841eb83e704ee3b5c756854d244d06f625683a700a201cc04b875310e61ffc3bc81d9031a066437386e5090206f22a6c5c324d906f603984ad044a1534790852d0c0606f22a6c6e70dfe0dc42918bf8844b1b9c37282251cd10f863018bf4874f07640c6819900ce040437386e50142028c04c8e351cd239ec73f8e631b724a3c8f88e5f044b39cc1b886030a5a2fd20ecc06700b6040402886e51c0a3844717807303b24a741128e1304ee00841d38e33056e0f8419080a301324a7c70b43e18b7a170c712845508610e9e02d81011c0a019c71786e5044a384c7088273253a076403980510cba19642de831f06420aa416a8e168643461c110422580b6019c717929d1c2207640808e0500e6014437282af044a38cc32e86590b7a08843cd88270eb2025c18fc0a3014a385c3398e2a844b016c70882af00ce38bc94e81011c0a01cc02886e70dca47c4713852d0c06351437f8e1d031e382405080970ea621cc3bc87ff037b11e4008816502a5019e02d819b033a38740c88e0900ce386c1d882531c2d019e02d819b1c2207640808e0500e6067470e82b50322382405086a30d2e0d2c02886e70dca019c11085bd044a197470b8e330b8638948988e27094e025c3a8875310e221cc3a287a1037a384c1b8860304d908960ec81011c0a01cc70480a11c3a014437686e905760f4453687651c6619043f941d98dca072c0e882771c25019e028805b0336067470e81011c0a38440c88e090142019c03982b50d461a5c1a586ed0dd21b943cd8793104e21c43ac87ad03b24a5c1e882d114da197c87786591c6507660cd805b0322382405081011c0a01cc708819d1c3a0ad4028879b104e1d6404b879710c21f4c3d1874d0dca06f470981d106e20e941368645251638ca0dec1010336381403981911c1202843728273251e09e41cf8db480cf01cc15a86e70dca47dc3cd87930f2e209c43888610eb21eb43e9809707460dc4709827704e6008413c84850596389c70b84a709364a9a02dc0510d461a5c07c806703b20c841f0838d056a0c8c1a5876b00b61c9404c81bd032218dc95d8db90f2e4a3c4308e5f0fa60c7a0dec323071a03e4080819f0a9a02d419182b500a21b940de8371074e089410f85bd0396073432e82771d163a1c7708dc50dfe49640db8b56874f1b9c3cd8797104e21843b687d302120e9c2a88555048a06fc5bf472586461dac05a8073056a0e3407c810100a21d2c0cf854d0e4a073410f879b0f2e209c43087590eda1f4c04b81090ab20e9a3a5c323056a1dac03980510dca064431b92bb0f36209c3ac8097256e1c7637386e5094e12ac957454d871a04040cf8f131df60f1c122871d164d016e03381d906420f8419180f90d461a5c1c6834b0ed60ad402882bb0146153402d86370e963d6a31bc3230ed60e3437686e90dca06441e882450c6e2d423a5c073056a1b9445e8edf06e22cfc3a58b38917b1b9c372827704e6008413c84852302129c7a6405b80a20ad419180a30a9a1dac039810100b606f445e86ff095a4a92496d2a3012d22f63729185252222ee13c82728a9b1b9432e86590b7a197c2a682248ed70ad408086e50aae2b0c3c9879710e221843d687d3074e1bfc72a86590cbe232472180a305a11c960de83711d161c941e3824516ae05342a789b503722d2a392ced324fe3a3a0dec6e7037a2cc21f0c10107c239240338e6903b2252c07c86a30d2e0d2c19387250642014445d8f030ed622f479488c9252e028c3b248c98dca4a2a45ecf0302023924039894b01f212b43f98253252d1fce15b80510146025c3a8875510e221843d6879705a2088432f862d0b7a477a3b5c1011c9201cc4a580510dca06dc1e3929701460aa43b28f29095a460413c82731daa470c13d8dd1242a3a4a3b2c2a90dca197432c85bd0cbe08842a6d12d05a10f8603383270e4a)) (q (ReplayFast.packedGroup 6 0x12147028e4d07ae0f9c272925308410e7e13580510dce1b9437f863f073e06447399131090a39c41eb83e7084610f4736439f80a21b9c3728f4d226212147a083d707ce0e7a135c6e70dca1c74256826a87670dc43738bf900ce040402d917123aa014404b87530eaa1d5c439886110961de43f787d507520c7420c818d076602d429f8150883345c437686eb1cce08cc72c829d04f6298a1d9c05b1c42389a1d3d1d50dce1a5c37286a11cbe38fc8f6818d0322025c7098edf0ea61d543ab80b50dfe21cc430884b0ef21da441283a71db6489c89884e509fe04241c78bee874f1bfc05a852d02a6150c2ae41d7a3aa1b9c37280d912760c740eb8e5f23da06340c88e131dbe02d469b86ff09ca3514296922683af1b9c372837122221bf437f83a703ae1e844398753012e1c74135c4ab032215320ebc6e504da09ac0eb81cf058a30442fc85f3182643fc60143a78dce1b94193c52917e9099e8b891d5034b0c9c7348e491e523b54792818d247a387404b80b50ea621cc3bc87ff034a180c29681530a8a11da0d2d23d012e1d5443087ef0dce1b9479091bf22620c7478f84e51a6d019e02d86e500ce196404981a50762455a0d2c06700b61b9432c80930dd21bb40d083d1034a099c8b881d90202475402886e707660e9c9488bad176a460423891f11ea10e9e080805b22e2475402883a68767040402d917123aa014479483a7a3021b94318863b18f1099e02d917104ce3b5413d8b8884cf0b14372865900b645c40808267176a29b4948822d23bd099e16286e50cb2016c8b88267177618bc770827b2579099e02d917104c247220d2c6e90dda068402d86e500ce196404983d122e2040437381a504ce31f462c8bb718ea09847708e3f1daa1bfc0a7814d073a3b7c0cd8e13024249a2133d1710762493476a41a580b645c437280670cb2024c0ec86e90dda06841e8810100a206948ea86e5059e31f45db8c750c8a4a4479441a587623ca40d284a717350696080805b22e24754028917e80cf068402d91710dda1ba437581a500ce024c1e881d904ce08dc14e42678cbe040402d917123aa01441d9812108321cf4133827b074d1cf69498e1288333c940cd8e1c8767197c0d0810100b645c48ea80510dda1cf41d9874b033601e40138185083209f41338e491c3a3c6c0b1927884cf0ec41338959059e29c43228e5488331bb40d0810100f206140cd805b22e2014471f8ed51c26058c1d880b5083249a41ce89e08e7b0144015805f0e7a21843d882cd1d2e09ec76a474b80b645c408080510766066c3a58e0d1d2638e46de8de91d0e0dc420c474b846e016a392c751012d0e9e02d83a703360ece75282331e250e9e0908e0d0466386a133c3b106e2294a0d2c05b0dce1b9474d865f0202016c8b891d500a2019c04981d9012e06943a888710f5a3a5c5c141d9a39a0aac76a41a5812e45fc3a888710f5a3a5c76a827b1d25019e8ed805b82020144372806703b206640c681a50cb2197c133805b1c7a397475c8ec9236201cc05080970ea221c43d683a71d2e3ac21d3c8c90349016e37281a503b20634033805100b60e9c73d80a111923bec1d887650396074413b8ede874f099c37281a50cba16f40ec818d0202014437383a71c6a028492283b304ee00840e58485064201dc72743b3a3aa38fc0e88320874f099c37281a50cba16f432c81d9031a01443738073074e0ecc1f18321094a12a495743e38146029473186731ced0ece37281cb03a20f8a1d3c0a100e6016c13386e5034a196432f805111920ecc1d38097076245f416843b38dca197425284a907660ec43b281cb03a209dc91343b38ba63bba1d3c101034a1c9403981d9031a18ac37286590766099c028872d074d1c964648e4287674acc73143a78dca069432c865f0cba23242e9866f1dde3bdc2b9843f0981016e13386e5034a19742de81d9031a0664033805b00a22204734894b1e4a01cc050923d0641099e37281a50cb207640cc83a7056a0aa41578ed504ce3ba21d3c6e5034a19640ec81991d720ac41558ead1d62099e16a8272834b07640cc81a5037b06f415b82b91d7106f676682b51e5106961d381d9031a0664033810100a21bb437386e90dca06947668e551cfe3ca47ad885700e6025c3a8875510e2218439c878b0f2e06f4770827704e600840e581db04f212147548f51005614b4190821f00c607ec2de831d087216a478b82230dc609142ff82d907a106f60808e5500e6014442b80970ea621cc3d087790dce1b941b881d104ce09e4701918d02a906961d381d90332019c08086e70dca06947648f251ca606f476f83710766129c255854da3e63d321d9c1bd1dbe07440808e5300e6014437386e5012e1d4c3aa887310c21e843f7826d0c063d3489884851e820f5c1f385c3073f49b479941bd8202394c03980510dce1b9413b80210396076c2428ea51e9a00ac2538321012e16f42e187511e8221c41cf41a5874e07640c6819900a21bb437386e9095a06941e881bd076601cc04b875510c21fbc2a687251cba3ae47608eb10dfe1d2a392c7250dd21bb40cc818d07a21b9c37281cb039a252c13b8e8b0dfe397c76d874b876214b462d4725895a014403980970eae212c412875510c21e5c3a888710f5a1ba43768199031a0f44190821f0b860c743ac86ff0e96) (q (ReplayFast.packedGroup 6 0x69c2ae8097232e20923f7cda304ae3c2a3eac37107622ed45d6846f174d1d5e3ab809688bb14b412b83b38dda1a8c34b86e906860f3411142678a0a140403741bd80121b940de8e491c9e360471e807700aa0ad446482671caa49fc947827304ee129c71c8db704f2006401883b30ef2027c04d8e51223a38d21d9c0091b02123c2458e4b1ca2117416a84c8837b1f540de80091b46094478541bd919206f437686a30d2e1fbc1a587f303220ecc93f928f030a095403980090dce1b946c68d7f1b5e36146c48d7700aa0c8c253803102c6026c4de920708de26ea1d9c6a30d2e1fbc1a588c907651fce35186970fde0d2c46482550ecb00243738d8d1afe36bc8868dab06461d923f7c8c9031a066c12a80090dda36bc8868dab1b0a1a846c7928f030a15862b08d768ec71b9c3728b390ec62cc23eac0090eb10ece12a80091b1e0dc41d94779a40a01fa3b5c9b3072e27021d9c0090dca36346bf83b31b5d1d9637f8b848ec711bc595475b801236140548da68eb309546cc475390961d8a3a5c66109791d1e3a38e3283b347340ec8ed08e8f180c709473da35a1ce2122c5ed0991088e11182448e3b0ec4122433386663bfa37ec4c10a8212f2350c6e706e21bfc5fc4655855e460a31bc6e522a515860b1823288331b9420c45578fda153643987fe88db014404b875110e21ce40318005064110662de86710ca90f8e04b91dd02090f8637386e509090ece191860316710e7e22084ba83af01cc0eb426b86464672112c2ab056a3ac20ebc0b5064634da0abc99b1e51040690e87a2811b201c25e405b84ee0084373848480131b9408080090146029402d8e431ca247c48a9826a80b7002405280a300b61b9c3728225031e06440eb91f107c6106404681571e4a3d347ad837107c1055e04683e323e208940c786e70dca0e7c5fa8bf902ae1bfc1d9415787c61b9c1cf8bf900b6002405180a503ae10641128f5702ae2fa42a8858317e1055e080805b22e247541f18225031a063c0468009014602940eb841902ae1dec43087691c6602d47ab8f4500a21b9c2718105089e01745e0439f844a063c00480a503ae02341b88f23073e3c7a046c05b001202940eb91711db23b740468425889e176c21a408d80b6002405180a503ae10648b88ee1044a063c76a81911dbe1bfc0c68e13016a3b7476c83e3011a014437384e30ac2113c4118ca710c201743b4810488331b9432c80671dde19cc79e43e383ae089400480a523e20f8c7a4839f1e710f8e0eb8225032214b47a08009014a06447aa839f889e0c7e2c184c683af08940c8818f031a016c8b886e70d2e1b94350841509fe075c18f83e308320dc45fa8be9084a180c8f8839e884b3d6c2728e3288331a8434b841509fe1b9c3728f251c3a3ca427291f1076634c21f1c6a10d2e105427f86e71daa384c76f8ee109ca1bfc699431f83ae08940c8818d031e0024051805b22e20c7c20c837123e20e7c29683e31df50e7e7a88f4d0dfe0e7a1f1c05b22e200241128191063e063c20c8371031a0f8c05a81d7011604048ea83df0a5a3d6c301854d04623a9220ccf250a5a2e6a1f1d1f108310c7e76f852d0849075e350822503221a5c0c6841509fe063c00480a50146016c8b886e70dca196418f83e303ae155c339928308da3bea2abc6e71e463d541b8846d89ca2fa20ebc00901461b9432c82250322075c3398efb23e218da0ebc22500121b940c880a50dce3d5429681d687c73b443398edc844b002405180a100b6398c11291bd1ccd089600480a123e239cc02d91711cbe0f8c73f86030dce1b94734822506e22fd42368bd0844b002405091f11ce6016c8b88e5f07c639fc30180a31cc6022c08091d51cd208941b88e7b0336382405a854d046239622a6c0510056073c928826c87c7002405086e507c619620abce331e5202d41b8815688ef1d6c04b44199c5e14b471343b38c063c821d3c0970ea221c439c8062874b014409081048013016c11e8008873f1a842a48697082a13fc3738bf917de14b42728e2684d7016c8b8810104cf036491d8e5484671b9c37f852d1435075e2408f48834b15cc8874093a43a202a033c6e50e8d0026004805b04823b92004c05b23b6019c080805b22e24754028809303b206940eb805b22e2024c0ec80670202475402886ed0dd21b941d38233012e00243aa8e351cbe0f44430837117762ed43f78603073d08ce253826a80130644033805b012645c40ec81d7074e04048ea8051012e1d4443887ad00121bfc76f8f130466099c75240098202016c8b891d50126076402880970eae212c3ea818d03ae0e940048e1306e23812004c10100b645c48ea809303b2014404b875710961f540eb83a50ea221c43d68739031a019c1d386ed0dd6002476992a1046600ac14e82cb00be2ac408f91d31bdd0026080805b22e247541b880d904c200221d3c10100b645c48ea80511cfe3b840c88f5b10ae025c3a888710f5a4af4133c27b0595075e02d917101260764033810123aa014437386e504ce075c72a8e7f252206340c88e331eb602d442b80970ea61d5443988610ef21fbc0ab852d1ea244c42428f4507ae0f9c2728421087a3cda0ebc0510202016c033809322e2076413391d50dce1b940eb83a70c0609ac04b875510c21fbc1cf83b31c6a155c727818d2262) (ReplayFast.packedGroup 6 0x21cc3c6468b90be1a2a3adc85b0d15151e40e85468eb3207c2a344d590261352395c81109a9005639580148e4f1c9c00a47238e46005238fc71f00291c6e38d80148e2f1c5c00a4561814201442b0465580aa19523aac0b50207014c08143178d620c5a18cc6b10631185637286148a671b9c29946198dca186229ac6e70a6914de37385368a631b9c29845bb8d5e16ea30bc6e50c2d186e372861a8c271b9430943158d620c5218dc6b106350c4e35883128a731b9c29c409788d6025a3a8c3ed085d1d1e02091168e3b00246d146e980123672350c0091b251a5e0048d8e8c6f00246cc460382f602122f5c79f04d1158693e805e8aa701cc058816102a111c62d1802288df0e0414e43d38556029c1d882ca879747943d043c7807602121b9c5550aa624b41d442a18cde092e2c184ca847f499c3be4239904e1f5a119c3a904471e5c43087d283970f4c37983ca812f019c0ca8067012e44ac1e340d98fb2200a04bc2550832019c0c78077033a025c1118251063a072c06c809700ce0ef40ce818f05760e3400486e70dca36148868d8f18ae2fd41b983b50fba21d43dc922f069e260c3e28b1a8397025c033819d031e01dc0e58223a4fe4a3c8ca827904a200246c08d85221a36246bb80b50062058c04d807b02a61d140ecc8710eed072e033818f04a200246c68d8f055e180c0e58dae812f019c94a800904a235fa033c09700ce3c2a099d18304c246ca033c067031604ca033c0971e0604cc11c8097083201dc0a586a30d2e064c1a280d90dd21bb41e6822308e208cc8b8823503b2019c0ec8ee51cce014c05383b123a24602033c0770326382470b82a10762019a119c13302961a8c34b8193012e0d1406c86e904721bb41e68232812f04cc0c58096844b01c404e8281006201ea04bc1330472025c0048da3047e3b041258e9f039a3c8411281931c4e014c191821f0f2621c43d686a30d2e0d2c779814b01b21bb437483d11ce6029c1d88b270596098413c91ba812f095c04b445d802a493c3cd42a18326382470b8e0d014e0ec48c0827904f64654709409780ee052c06c819300121bb435186970dd236646c98d7f03160aac02983d11092361404b83b1232a45c413c834b230211c438e4067a2e21b9402b88db1c4a019c3a3409780ee064c0048d93109235fc6c2805307620a846bd80af023a065c6d584a5012e1d443aa887110c21e043b481b10206041418e854b04450a860048d8f1b261bb437386eb249235dc150827d14d2065c2908daa859f02bc08e81028473002416782390476365a193c01f08210b3e099819300121a8c34b834b059e1d640c9814b01b20c9c1e3c25508310c9e1e38251064d10660048d96864f088c0048d8d1b4635fc1918418859f00241678758846708cc11142cf8266064c351869706960b3c12886ed0dd20f3c09981930d461a5c1a58f0b0446064c0a580d9046711bc70d8327046510662378232864f0c8c75a423384662d0a167c14b01b2064c00486e71b1a368c6c28d7f00aa0ad403b8323039636bc25386031b1e465493f928f04f236246bb809b00621de42378197170a1bfc6d541cb80ee015400486e50c6e369c3ad849b012e1d5443087970832089c0e581d104ee363a099c00902660b3c6c0823f1c8d0b3e099800908ba04cc1218327026645c48ed80091b5e0644167455d80421042193c32722ae04ca22ecd99047e3c0a193c6e90dda0c9c1e8813322e21b9422e8ef31ce63b6c1d8837117762ed48ed8f510c5e18fc5db85ed1765117609983270dd21bb41e8824322e2002437386e51b1e364c3ea8d84864f04cc004855d0266002422e88c9026608ec8b880090dce1b946d78d8f0c060dc4193455d8476366222ec23b1b450ece910826c826704cc723800904ae3602199c041220904ce0998f03037b00245ce4133826606440de42338ec60e4c5b441bd80121fbc0de8133001208cc6d582571e2508ce351869704650b3e0048d8f221a1a846d542338a5a088c0c6834a837b1ba40de86ed079a04cc91a825706aa06343b2413d850202748c04133a46a06f411280730dda1a8c34b86e90dca0f440998ec11de63d4473980550762029c1198f4d03360d2c7138a6d06462c9c5ab83710c8a18bc76d88bb059d04ce0de813303361a8c34b834b0dd21bb41e8813c82671ba437681bd07a248d400481331b263ac473183331dfe3bec02a855c846700246d18e731ea201cc37392b50dfe025c62d8bbb0ea2053443889e10f02475c0d781ab0ae6046c88d8f48827b14a411141338dd21bb40de83d1246a1b9c09e823307660ec40998ecd23723b2429688d70ab90ece22e8e7a826700ec37486ed07a21b9c35186970dca0ec42b0852907661c7462b8c5b069618bc31f813318b231542f5806e8ac3029c02a822500e63d6c95a852d012e0ecc38e8755063a21843cb824b043e0734754423380121b9c6d78d85221a36ac1d886ff18b504f637486ed07a206142b0813d07621ffc3f9805511be1bfc764413d8dda06142b086e907a21a8c34b8e7f1cf614b411983b3044636c41a5803d027a02fc1a780ec8fff1b9c1d887f3094e15746ec81630a52276a3f9c6e71eb6376c296816313b515860048daf1b0a15846d5422180aa08822aec22500e61b9c35186970a5a1bfc1d9822318b60d2c09989850352))))) (q (q (q (ReplayFast.packedGroup 6 0x20d66db88349dc3081c18d4edf86fe0c4a76ec2811fb93b6e25a86629db30f7c8d34ed7838e0f5276ad0f50e053b4e0f88ae29da318ac3814ecd9ffe3fdc0b18fb69d9316b4762c7970f793b0616f80d505fd3af6253864f0ef2237275cc39d21f13ac613f827b1fc13ab6432915d15c53aa67ec827d20d93a963638a7c8b97172c3554e9f8e62198a3e6c7a10f993a3e2c685ac9d173a2c7474e978d763a5a745ce8b2002059c7e84e9ba29221f2747ce8f20813a4e749832c9d2f0cb436d8e938e6a21ba6c9c6b11b25376e1c08dda9d1f3fe40b68fc89d1705840b18fb883cf07940f386aa9d0f01d415388dc9d07021c1c480849cff01540e6871691b70f9446d4e7b816a0f8a73bc0f7090939ce03b84a50e4939c615a91fe9cdb07340fb4e6981d20c6a733c0431cc70a2c0434e5f8d7a1c0a72ed01b0882405a72cc67b09910a1e14381db83b609c272ac86721e1394e01f806e90ef21dc4314e518b1a43fa726c5b11c9743f436c4e498a7a331a723c6651c871cc44354e3d98b643ca5cecb9d084138e623e861a866317bc218432986521a0c1984e35804e122c03e4e338a5a11ca717c04901e538ae41287489c4f49dc03d4e25815e02d47d64e218e361cea1f1c05307c538760a1806e9c37167c36786aa87970a9c16583cb24e1385e15381cf04f609a2709d1e70599384633082d09c1b13cc21a4e09a3c6041a702c2ef070e0c52701d1470fbd37fe130862f214937be1ce916c9bdb161c28784c89bd3162c2d64de18b8e377e3c8882c8d171a2c3324ddb85a60f521b4c3691bb3039c18a4dd5840e0c4a6e8c70d0df503de26b853281e303dc00b80f09b9318bc3814dc58c3a1bea6e0c3ed08611c262d587d7108916be38486fa88271a1c2d744098812006c2094dbd808e36e61f3840a9b6f1efc17e4db58d4e16ea6d8c39306f136be10983189b570d8418d4da78da213fa6d1c6d1068936761bf820f0635366638786fa9b2f0b7c1cb832c9b270dfc37d4d8f85de0c5a6c6c37f062936263e591470eb936163688113068936062a485328c1318bc3044d7f8b2e184a6bdc1c5079d35de38882d907a9351643286da9a831c4437d4d358b3616640114d3380ee01d43044d318372161a63ac6db18b7495c1db4c5585c20dea609c07700ea182a608c86710892fe616983cc8c1716343054be987ca112c2174bd1808e02121d4c37107512f06211873d00c52ede2ce861284730aac1d888dd04720e8a5dac02d087a108c5cec73d00c12e6e26b853090c301ec43081ac97130ec42b04b858646040a5c1c4d70ac614c240fc2af03a2207a42fc61f10bd20ae13d81cf10552dfe0238086969300ac0314b1b88c6132a238c5a508e12b0e234806e95630fc41f786aa876701d415883b308ee004c3fa842094db01d415891a893770e1c18943b380ea0ac41b883b293370fac205498587920f1437d498388ca132a4acc44f08690a5614a80869297152c0d6493b89f60462496c1cd064a45bc10f48e185de0c4a46fc45700dd236e226843091af127c39248c989f610ba45ec0270882125403088bba4ee01f2440d1cf234919f68c886548cef19f433b86fa90f30264013805e90eb0114407c291010d05461b8815083f7073c134880f03f521ce07780f701860c4a438c3d908411a2e398868a90d306b403e8861a4361e0a19fc33f06761aaa42fc5970c31216e3b0874890b3487c0d648298b7220a242bc2e106e9213e24a807c8837012c20d484d85fa45743ee83b49097041489187228cf319e433a86fa852f0a6414b86fa9093008420648478e4a4692046c7250119210600e8216907b036c3a9872290770f9421b4837a43a018a419c6b10d5a0dba418c3dd0b550a7e310829c85370a7c37c829a90570a9c912826890530f94226840e900f201c25d4827a43a3792412d21d00bd208e1f2840e903f01ec93082688bd701d413d81cf0bd520768cd805e8203040403148198f9e0eda1f5c3eb07d21aaa409c05f23361d52408c7c10f6d203e3c787a2869301241a447fb813a00c414087fa900b13ec401c45508691ffe09087548c07010c3014349861e03ca1a0c3410d3a0d223fed1fb084504ce02a81328bd70a9c2f547fb80e247a209ec07102790c8602a83208e6f1aec39b47f9856e48c2394c0570e511fde03a9272873f02941cf47f385563a5a0ebc2b503ad1fbe157921280130024886406380a2018a02fc05100bd0196028806480c30144030415180e6054210fc055043d01fe038807e84d301d4134415380e6054a211c057084501ee038807a88eb01dc23a442180ae1082213c057084d05560398154844f0154113410980a60422082c0530209041e029810688e701dc239407d80e201f2136c07504d911e603b84788fcb21a441d47e390d220623ecc8690fed1f0e43487c28ee721a43b947d790d220c23eac87510091ea643a87a88e3f218438f478f90c21e3a3b0c8610ec11c9643887248e2f21c438b47d390e21ff23e7c7e50fc51f163f287ce8f7f1f943df47b990561fea3d0c859108d1e7e42c883c8f3721643fc479790b220ca3adc8790eb51e4e43c88408f2321e441b44d58fb213523c6c7d9109d1e1e3ec88288efb1f644074779904e21323bbc8270f211cae425872a8ed3212c412476590961e1a3acc8730eb11c6e439871a8ec7) (ReplayFast.packedGroup 6 0x18fc35e8700a25b0b7c89652d18a8a29e2967caf70a8a26aa966c5510e014b2e365835906851e463c88862a59307c4963c58b0d6e43fa962c5910c7e48fa961c2d907994b06836927aa57b1b3c1a352bb83e2490e92190f2a573151466152b783e24ad616f82fc9e9b0fcc7a652b38b2218fc30252b183424922957d2ad13e2150450152ad8a86151466052ab941a151466552a7985a15144eb52a5895a45fa951c2d505394a8615d829ca53f006c04247bb872e1eea94ec6b9189d0fd61fa85a6a5330fb423f52978c7e397a40cc81911054a56105829ca4870b7c92152938d9a178a659c38119654a468af86dc90cf219c3e54dd186aa0d02422c3811ba11f5e42287d71e3d4a3e1c78e3ca51b0e5c71e528b829a3152943c01f003603ca942c2df06014a0e356870b0df54a0626c8022a4ff4a0436d527d85aa0a9293dc6c1072e1c0a93cc5910d6e44b293bc4af0b0d453e8a78856a4eb0e4c8ac914b10ad49ce92e875ca3f31adc8fc8406a4db219c43e526b8c6a43e2934d2430db91eee3dd914ca4cf219436e52659086214c331522585a6489292fc6bd0c6a1c02929d2531a49496e80f86612035397672e8f66a4a718d468e4caf8c5e18fc6574d4b8c5e18fc6a552518c5e18fc68f524f89b61aaa926c4db022a369a925c63f21f116be35685aea4931c3c2c34dd18d5a3742923cc55229e2b8a922c62d1a4548fe20e85c4a47b18bc8b54cb385a60a92656ccad196548ee31790f8a46b182431792318f4221fc38150f7a1ee43ca917d015203e1bfc80e486790ce4562916c1c70a3548a631a8e5ea44f30448b3522584160a92910c62f1d71477e1ce9241230f49ac3814fd9814a3f627adc0711eb537be3608dee90c3026c4304869813621a2758c6bd230d001e05280068fd30f6c3f44ea99d623aa2708c0ab1c2139c602a8e7087530ac41d4407f806201fa736c02b1cd9213e04f884e917b027c45e47f785621fda3f9c0a70fe5443e24d91de9bb30e1c6ec4f83805e3e0a727c711221d0da61c383689c7f0e5c8aa4d9d86be3672167c053059d1c6603980771c9e01d438c8e3e9aff187c6bf4f1b81ce3c6a90cc5ed0bf610c290ac5c30e51484e039807518a948262798be8a40f0aec1e851fb83e20a128fccc110db547de090826aa3eb19a472186dca3e71aa41a351eda33601825c4c12300522e225e0c6110cad1ca65e08728a3d71b0c35c86bf1add47a64b7853f123d47966568cb10c5a32da656c6350c5e32b28edc02723b5478e0e682b5043d04b601e80bf025a03ba2d0c5a1004545ae35a916aa3bf0f6c2438472a3bb174c21851db8132389c02f4db5870a36d28b6c3890e1e45b28ebc6350e0621f43e187e506561a1c2e34de18b1637a431a8de0a3ab1d8c3ca511580824452792c6b70b163c9436c4fe18b863f828e8c6930d1a13fa8e6c533090945ae8b5870090d300bc43451c98f2a087a8e1c16f035946fe27f8514a37b029c1f14e87a4e21e9c74351bb89ca04128dcd2570db946ce29181528f1f0a040e682a90ff646cc1d787490f1e488c736821f05f60c741b751b3850201ea8d8c2c50771469605091a4904b20943c251a98b021bea7c1c16d013601f27c0c7610ef521a60b6886890b700bc04d885a9eff3dfc7c1843b1f013dde21d8f7697d70c8c5f551a58242216402f407f850201fa8d0c86b0db9467e7f98121200546762ad87870edd1cb639684bea32f073410f518d82e602128c5c26121d5461e31a85c4a30b18d41cb8e5ea3073d9c80c843f203545f605182a90e4a0f8c39c800300bd45e679d84411e5545ce0e88320a2e33b142d8516f855e482243bc87722b11ebe3b187aea2db189437d51578d76454e916914c812f025c38e514989c6146a898c61104ed44b636b875b10c51ee63dc886c84d70ad4135512ba2ba0c0a82bc02722f54116816812120ad3f5621e90c290b705b442d4fcd9f9a41140b38fd49f9b05b40b08fcca2531ad43804e0986460ad47045121839a40027bcc39322c93d961ef84729ec7457417e4f618b1616aa7afcf5f1eca3d740b18f629ebf3d7c7b081671ef13d7e0b681611ebd446e0f885b090b701f442d80daa22f187423f5111a21a3e625e0c013000a2f02887c38105ae0f527b6cf6d08763daa886c43f088242fa882c6270df5213616f884c976b0f645da50fd906a37a26fbcdf7059943c635e8635227943be08e8f70a04b409409081231fe140967ff811f2049429611391a102114176090905ca0db0ed4820c7cf110536d631382131b6a0c4a003c73f0fe210fc210800700c1400615483208e531ca41104ff9839a3f8615b82209fb312ec41bc83710153f4601d806e8fd3126c243847308061fa44004fc98162059c0a94f5b80620acc0e7827f0e3e1e8c1344f57816a04227aac05311b93d4626c8f4d87ea1aaa7a4c04b08213d160d48f4198b61b7279ec3f508fd3ce6680853d19913cde0a583769e672c1c5028f2981aa25c2792c865105e16aa791c6d10d553c8638991289e3f16342d54f1b86a23812789c4d70a62370427f4f0b87fe16aa784c6f922f11c262c687090c093bfe2c6882d0f261812203c62d0b221812202c405080e008a193c017064d3bee1cb83b69def0f34779c2bb0cc93bbe8638fa1087a433a774cf89210a10f48434ee58fae21526dbc58d0b5a)) (q (ReplayFast.packedGroup 6 0x4ce13181329fc301cc88447fd8b861ff47f053f3888200b40304b9d8f321cfc02f80050441000e0908007087e448c1d2801100062e7273dc0731cf50da69d48368a7e3012c89b80eea7df00f40374dd5870a37529f6c3850df54fae025840aa7d30b845b1c0d522c126f64de854516c54cfe99f93bca7cf09dc15153af87264bea383c707275d04360868346a7cb0e0c0e28d76a7c70e4c56353e18d4e1a641a253df845207a29eed1b50e754f6e1c181c503114f661c9893ca77f14c40cb85369c5f06240c280c11c5d4e0e02580f2a6a74efc63f532d89b20fda8f5c6d1265943be8f593829c370bbc70d50258ac603da7bed0251efa43bc7b35237a46e1a82927c48100cd2fc613d83b4979b2f345f8853d179d2f3629d85411799426e366924ea0d31bcc0c44edda1363b748344d11a6a634429ebc3970726290a9eac39306ed4f4e2a08c2ca70f056c9c34f2389ae3c8a9e8c26106e941be8538fe3050241ba427c033109d4f3e0ca83cea79b0f9c0114483890616641f385baa79702bc08253c985ae0a929e3c2d704ee0a729e2cad5147d4f0e010819507c30f8403353c187e611f2338c5970ce114ae3e4885d0a560dda9d8d3b11571365e3608d96a77f306c1c78ba2a77b0e4c1db53bb85de3c8a9dcc4df02b611fc29b4811a56a20446cb53b782b214ca749c6b51d2645629d3c6cf0e0e1aaa9c9d393274d4ed61c98b28982b0e3c60a53b380520182591cc4b07262f9256acad504c22c8a9d8cd7304c2306a9d7c6d1249d4eb61388618a757038c01153a985e20bcc011470785ea1c1a338c6710c291c1e17b80228e031c0438386bd181a0e4c638517d80aa45f29d3cbb9073a2d528d7d1af068d4e9686a86ff217106d60ac81b503054e8e36884db05ee1aaa8b4c6d122d14e865f38ae316214e7e073831aa73b1aa41a14b2f87260e5c597539b87260dd29ccc38f12b94e5e7ca9015024641529cacba9073a2d129c9c39707262cf29c8c19b06814e3e08b8da6a71b1f0c43e40c381860314355514f95c60e4c8a7538b85c20b7c5995381873a42ea756cead22b119c6310838904160a743389380a7130e4c914538789be14ca9c2c567022e13fa9c1c6b71a714e062f3865a99bf07c466f537f8c5e45c61cb90f8a07720bc78f5039a2e20bf27b9d03b1ee610fc81c4aed95da14f4574537d8b1a3c2a9bdc6b50d762e829bcc19303054dde330872ca6eb18a4941537387ca10ca9b8c58d0c09133e2aa84cea6df4c4436b5207a4764cac1c69206a6db490c5b0536b83e249a6934868723412a0e541853d14f14da69aa8312a2870e5c1da4f5189b23d441fb44cf899e450a91fc62d247d39267248cfea6cf08dc1a35365858a4bea9b1c363079d4d868208702a6bf206493d535d8a9a202296cd2d91a054ac62a492b0a6b715045b053598d9a1aac2d0c59f0b41206e40d84e8a34346842d65357855602ac8c052c38e224b0a347d26d0d1d4d56100820d004543de87b8e3ea6a71504666535186d635da931d26309754c963e98744a3431e5c8d04e87854e3a1a896c6bb22594b0625384729dab3b54428506d872e18bc96047698eae1da42ad4d4f858a41b26a5cd4b264a353a99dc1f126754d3e0a5818290830124420534da42e3a3a9a5c01d266d4d263ee91b0a68f06a44c45231a4624d162c68606a6870b7c6dbc1f11b6d43b616290ed26834ccc1da533f9c060bfa99ec019003a03ca661c54119854cee16f90fca67318a437d53378306061499ac04301e54cce39887e08193032408c533186ca3762997c3611bb14cb626c86aaa65718bc97b53298c5e49ea650c6bd19414c9e1628664a64b18b46a653238a822bda687cd0f0a82332a990c541198d4be631792f8a63f4bd47219166a63b21ac3cf85c6a63718bc3315319803200842055317990215046475315858a1cba8ebc6c123ad4c4e16f86bb06554c4635a86bb0d6e2e62987c59b040616ea985c5910c5a181a57dd30b15f54c360c78182a617150429d8af8a613166c0f453078d761ae45a35305858a0ed2549c0db152606b2981c3e708fd4c0635a9160a5ff18bc89452fd849216ea97dd06d0e053a7e43584b51d3d4be616292f79c8e456297ac6350cc54bce93d839720d94bc613d8664a27b12dc35e86350aa244f2977c1f10d6a4bba426c2c503e22132948d29106054bbe8ac90ff10ca1a1c7b1483583e2393488d868310694bb62a0853b19a54bae1cb868e962b03540d187ba95f72bec29e8b14a5d315045b44c51a5d230cc29e8c50a5d314ec2a08c30a5cf336c29e8d3aa5cb012c2064ec98d9a1aaa66fcec90605288666f89fb0a82288266fc5450a86337a670c0a7224128761cb90f3251a218c2b890f522a9277650e85410a8627d24eac9d5186615144ee49d58a82150c4ea4a1d99b6151450e4a23a5ca33842a28a22a5cb15042a189fc95fb35242a08ce2935326a44d6cafb0a8a26b24d4c5410a8626a24d7cafd0a8a26ba8c4c63f2566462472f52e38a7a27c2970cb610a7a2db267cccf90a7614fc5014cf999f2150c500472f8e5e1b6261fcc3f0a7a30b296fc62b057619fa67eccfd0a7a331296ecd050a7a333267dccfb0a7a330a96dce4b1e3d4b6629e8ccaa5af4b5c29e853b1981342666285411a114b5e65f854119f1489e91392b2a5ab2c0c29e8af6a5a7) (q (ReplayFast.packedGroup 6 0x3f0c7e08fbf089e5212125c65f04a63ed43308fc108c6092aa81c0a31f691ffe3ff8facaa03126c1ed8474a14b08ec0e542279f6a094c7db400d80a60c8c00691ff1a6e488c0078226801b002c00690a4834b127c0d254ff8cc20b32a7ec2ab0e4953ee03a82b123fd53e61ec8fbaa9ef029403142519f6a09447db54f584f60b32a79c135066545ce03a9172a9e3051c7db54ef84f61fbaa76c2411f6d53ae12b8fb69b13362490f546587625192148c29116fd17462bd84fe8b9717442e554e9889a47728adc31322b601240774cd38a7e334a7e3c62505aa52ea766cfc71d994856621839317b9303e90a8c0f071e2e62a73cb9318d60e3c60354e5a9ca2d341ce8bb0a9cb0e5c1c98b34a7af48541cb8393166d29c627c84ef0d55294e9eb8a4514a60e7453853d7a7ae29441c78a62a9c703dc8995399927e4e644b2493f927e25429a9d39326a553868798b92a39702848e545df8bbe0fb490c50459252266406a8a368cbb41147cb45df8bbe538430e865c906f029441b894aa9c3177c32e861907e24862083c121020d537e053882aa9bb12b43924411809a1042a1cc04b01e9252e24394388abb1abc00c855c820b448c8e38765020a252c0a954db82823652a6cc5830a39208e0238822a7b30044210493fa7b224fa9dac3972769535e5bd8be7071e31325f7cbef16fa0e3c6274ca18d7e32826c9cd93070603c2a6ac5451989534e16288caa9a343cc8a590eaa44b189c91254cfa036402c8099011299b02ac1e54fd39fa638fa804c27f04fa402239ec0270e7a4102a65d055024240aa99fc11f20293ff6170933e9db3128c76c4fcd9f9a3ff2a64c2611db9531e0b181ac97f30e045fc54c5840e4e7a2d7c6250b5d530e4e3854317b553065ec853f138d52fe3738bf4939315042a289c8a97b021415154bb870a081c14e536187264d849de40d385ca034c17f54038726500c9de54b9847a178aa5bc28b240152d63568d2aa96710fc74c4f638bc617fa209c82f08263d8aa58c0a501463bd20e9c1cd03a60bf23f3c68705f91c5e39e941288070f7438b80150fce135429e8402a95f135400a54ad8a8a25aaa55c2b705523bf2a54c1cd294f0aa4110401380260882a52c49d0975528e35794a188123c12a4fc24d1b29527639e8064a93708bc12c53f3814a4fca9a8c1c726a152663578408a92f1f2492048238d5e208aa4ac4091b35524e6618d06a9230b84130837aa69b4d346e4548f8c4252362ce8614a9170db45fc5489871e43ac1da92a184b64a82a43c457085d52162798750a907030c011484980322122a40c0a3064951fe36a851c8e0f1c1c01153c189ae4f023d7c0a3054e073c015827b05961ebc0fb547d80a2028c15387568ff70ec415587faa8f71be40c2481b8dce1bea382c6bf10361c12a3cc53d13e52a4e0578a92a8ef0e741738374a8d318bc303503f87964d127e3d469207e3f1aa3ac54500fd51ce06080c50a6551c61a788e0a8df19445db546d9d06060aa35c6f7030551a60b68fc6a8cf1ac418a86ed0d554e7634d939ca42b31cc5d9839d169d410e2559214a083026403148cba1d60e3c46547e38f861f8c196868909d53f4e8208efa9f973f2c0b381611fa53f2e7e5816d20853ff67de900502c63ff27e3cfcf02c23f1a81fc167207d390e7218668a8cb06bc3d9c7650f65518e05a8104a8c302d40a94825870606120d9c825036506ae09081aaa8bf009c8d2545d83ce09c2a2dc44923dd51661ef84a30845515e0138060881b11ac2984377802e103219ec2e706ed0cde19e8337039551568da87828797073c13d83ca881b007c20654538042007c17c83eaa8a301d4153827b2301513e2de81cd044151361c486212505512e2fe8fd0a89300f407954478232005c037443787da10daa03c61f280d51160298055065d510e331910f26e151067e8825888df1894237543fa3c21c7c26893caa87b02fc08c4df7814637dc031543b83820e0c9a85439893612f2a1bc04d042d3cf69d4802301c20c5270dc6a51e7a14da410c6b11c35156e2ad8153236a2082a1ac6351d713bde31a8de9242e20bc1c688531ded50ce25a83ff1dcb198c77285aaa7ef43e49fb92f6a8634fdc6e4542f8c5e4b6c9b884870cc54fde1c693f6a85b15643ab5357893e4d5aa15c3ab039550a61c682190685509e3cf887ea83b0dfca0e542588f614c2a11c3a12835485e91492171bd150861ab81c10395507e1a6915aa83b0d34470541b8156127c8c053fb8b1a1e5c3d093fb0b5949969328604a83301349e648118d822042a0bc52d208d3a6e3608e9b22a91d2e055874a874f01441d35415805202c40b080a102a64f74030541389460f7c21054118162054aa07c465281b15dc263540b8c221962a04c085003611f2a03c5970c29500ea0187dca80b028c0314f3785ce3cda82ec21d0b8d40ce819905d1f3d1ff625581cd0ff9500e3e4921e96c70b7c5b1521f85c20dda0d5c0a10356487c0304e439c861b62a00c4e521194ffe170875a9c43388403153fd85ce0e3c19553fba68a07ac12d829ca7f3021415253f785760f3222ec1cd08ba478a912c3812449378635e8de0800f12740034e11855a38429fac11d27954e7e1c3939ea31f1c4c8c7407f813a01fa8ecc4511cb11e3e04c878e9c1301547044ebd80ee3af2884c05323b1) (ReplayFast.packedGroup 6 0x1f3630387cd06e953ae3108844a9d334d41098e24a9bb2ac421954978e1e3712a43c6b127520f843554b47965e2d1aa0fd10b0c314fb630e862105b54e662b293b6a6f304fc9f7534186ca4e7a93ec625041249f28fdc38f23db068c71e4dc58dca37128a8d2b522a249ea8f1c38527520c626d5c37f1b55466e1bf941d0092507a1a8c2ef06a203a418b4d8585de0d446c2517383463d028b4c3890305442635a8d049f8b1b74092873310d93f0e177835122d13f069a086649f7f0e1410394709f7b007c00d80ec9f77282c06a8b0c9f73280406a8b029f6f1bc437c83cc9f6b40c480d811f1f393ece34d86a9068935ee38983831af53ec616b83cc9f5f1bac2dd4fad8c4a1322772c58b1dc93eae15791729ebb052c1b8853708d64622180c2e103e2524413091fb02ce0c026d7c38505e6038c6d74ef38d624fb273dc62d0cc5389631385ba9b0318aca034d41a2b2525c4324beb814e45fa11fd477248209a411f8152973b0e7417380ff1d252e16920839d0296360443b4b1b84c251da4a9c621291e0a743158ef2927f4de40a443438d4e1a641a1492d823603c47be48df87063502150c0a7054120de49f9399072e0e744a9480582da1fea3ffc38307a11e3601e88de8eef0dfca0f476d808e4f323aac02d088253da394c5d30869178615394f48bbb00b4220883688db10fca7b44518eee1d02150c2ad23fd09461ad81ca8497165c2dd42278ba6236c8ee86570bfe0fc430f85ba835f118c264410587ca53a2032c52f08f9004e891873f00c90036191821e801717742f086aa8007174c70640018eaa000421c81af1f82092c0018fbd29da3ecc2208fbb11b62fa490485bd0ba6138c27d8fc31f8a3eac1508013056e003473d8fb9032a3eb2000c1af1f82092c000849f1f86002c3ff8f5c801706bc7e0800109363efc24f8fc300063ef422b9484800300047ae94f100023d740018fbd08ae06bc7e0824b044e002ca768fb31ca63ec48908250811f006c037400b835e3f0412580031f7a53b47d9807700e6023c7df8fad07da064c0ca8fab1f7200342719486800311447d781af1f82092ca768fb3020a01cc000800b1f5a064c0ca8fab1f7204848f68b84820b11447d781af1f82092c11394ed1f661ffc2368fc3056a3ee40cc81952a063eac7d68e251bca1cfc0b281048c9f1df425d4451835e3f04125822729da3ecca75818b031e3d747d68fb900e60ad4236424b814a1d52113c7550b7a000c7de824b08a210c46e083e51f7e3eec03b8226849753b47d982b5043a3ee4a81919b0495114600184551f79089e01683a6800753b47d980031f5606647dc82b5035e3f040c68faf0152089c7ae843f093a1ca42e18fc5035e3f040018fab031a3ebc05481931f5a01cca768fb300aa06647dc82b503363f0c1138f5d087e069432f85bd0cb5089ea768fb300aa06bc7e080031f5606347d780a9093a064c7d6807303323ee415a91ff244647f42348135044e01bc18e8041288e3eec27181d7887621c2001c1af1f821274a768fb300aa075c7d780a9000613947e1819d032e3ee47d68e25056a0c8c03991ff2212488c08d81211eba11a4113d4ed1f66394c1134003835e3f040eb8faf093a02a4001875483af06bc7e0849d29da3ecca75818b0322063c7ae8fad1f863ee405284e503ad0e9619191e2854312a41508fbc844f478c7d841af8eaa53b47d98055035e3ee40c78199032a0674a818faf1f563eb47128fc3014201cc11384511f7a0a843279123074a3edc271825323de3ed47dd82a9005a45ea327c1af1f7206747e1950303323eac0ca8e25031e3ebc050822708a23ef41508fad00e653b47d980550e7e0c947d8864f0ead0a8625684a51f8a0a847df464fa9da3ecc154950488a306bc7dc81951f5a01cc0c78faf014206747e181991f563894a8194ed1f6612a427291bb22fa448c7da873f064a5422113c43908b611447dd8fbd005a47b48dd41af835e089a150c3ed23b906be0d782a11f5606347d780a103263eb4039819b1f860ec432781b10ada2c6ca768fb3056a015432f866f0fe63f14a6e87ac8c9f06bc1508fab031a3ebc05081931f5a01cc0cd8fc329da3ecc15a80550f021d943928b9d095216f43c68fbc835f0a847d5818d1f5e02840c98fad00e6066c7e194ed1f660ad402a811b00263f142318fb70cde132c371856d100a3ef425487570eca094c7da83b1035d0a86327801302423f1423182a11f5d193ea768fb306460ad43b6864f1f5e02845f5892d2a0d54261248fb08edb1db48c894ed1f660c8c13591e30146541e7d8950584923ed2339c6730995466e8cd8de4aa07063c0cc8faf02423eaaa7cc1e704ed1ffea768fb3033606740c88fab0ffe3ee28fbc44f0ea11ffe8fb8fae8f1b12947df844f1b811d56a758f5c8c9f06340c58fab0eaa3eb2125c18f033206547d787ff1f5506be0b281ae8027541402880131f5e06340c58191031e3eac7d68fc31f7253b47db8fb30496094ca81864e80273edc00982411f65004e08d950502423eac7db86e3100a3ef4050805103323ee415c81931f5a01cc8ff922323fa1e3400984e30a3610e422f94f90845004e0098426900b1154401c4fb0a351e362de85c3100a3ef2327c2b90dfe01cc23b81d70f1a138c272864f1f7a16f44015505895612b425084a71f7a)))) (q (q (ReplayFast.packedGroup 6 0x287c4fc854319b91dae039872486971dac1a589d08a97153c2a58ca2a4af121c3024c11a2ce304498551e7807a520a804c5a308f6186a7dcc5451999381680480009b4f17f428c405f80520284091805e979f12a421e8bce9a07063482d4cf980ea0a9c8ff4c5baa6e54d25e7c871005a52722abcf650aae504a4f0c34f1c09277e1af93e49033206491449c9841638924e0c1eb15c526c62c58f0a935b09bc2d293de8f8f0e3c3e39572935701fc8f39202829b4ed45e4400b829a002c1c48cf8934b495c1db49a39346283a4b7c97b141e0354588493584b6523a07ac01f003603d2414c9d70a7e1514618414d8a0a0532026c04d10511dae1a5876a911707fc10480228f67029c16587b303610d2eab8834b13c11eee89b943886970e744da4245848a55ac49a424581aa2b2a0a6c00b07120e142818245111605344d58a0d123e530435a86db10ca45743ae834b2ac2148c7dc414d91160914281838500160e240a6893703461eec587414d829a068c06a8ffd298105364d28a232ad60d2c0a6896e934b25e493989569117002c44589a38a7e341248ec53f1a0524660d18c5a91170e240058889a5c62802122c503070231341c08385071222244eb400b87120e141c0956f0016091444589e113be27044d2891d05c2544c980488b989a22264af8add17524fa462542458a0a26b2005c9ad0a0a40940a5856d0712147c2718385048a002c444888b126e25ec1a5956a911703544e4488992322224ab5834b141d002e12289ad0a0a14041c28389204a064c0a5856d0a3e138c0058919179e22264d889a3111622248ac83932ac2554443790f9095a069c3e78769055a49ba5e7c385071226b4812814b0a0a09140c985010016283c1a589c69233248448c834b1235002e812814b001624dc4bd834b12ad002e00589c99622068c3ddd5511595002e0d1856309ae151466691592aa21eec980886f165a0b743e786d11b4e0edc789838d001509161c4956f135a14141c29025070234bc12289c8944725e450680d5161d09164d690250326158c28086d11e261bcc122955e939303c41d6836f272625e40c9818b2ad126b65119575135a0e041c489d4935b26b41c48385135126b61c489ad0a86500a4d6c4d7135a14cc2a49561071227245e754038a82500c4e249ad871255bc5108389070a0e040a58a2329862754a8c834b135955d6ab783891441288e1c48a22943f15042a28a1eaae70e3c19e557187260e3c4df556f8a060e24957556da1ea397a853d0b9214e198485e434b90ce5572005c6f70dda002c1a5556b938e03544ab5569a02a415408e902a83c308f40f0829a85630ad4158907caacf0734a3a800ca7d31ad49f45565854e07eaab1c161277955861c98876aabf40942b1818b0b0d539e27b819301ed5396a7294e6aabb0e4c90f555b8d3a1a5435186a929f1032e065815caab3148c43b5557873a45525bec6bb0d6a2df2a98c6bd2a6154060d49550801b0ad400652cd8d7e4b32a45c381291551f603a947c8e9712843a54f6589463d92a7bc4872a0153ae37294ea83af12740eb478d827e1e32a62c36529895136372944ca8af0264a2b446f85ae11ba820c027208150460b09410a1df1b548774ca58c4a3292a63c46526f152fe37294bea8df1874a3753c78c4a4f1a380d1290e010ece02b83b2a793135c9df53bb87024f9a9d6c61d275908e60538238899f1afc26753858d624eea791c6e71e4543be35a90ee994b0e049e44c9d8da24e122a8cc9d194e1544652519da33a4f2a0eec04903b945ee04d94c6843b0154aab94f7043a45eaaabc7f50e86017a9aec4a5090e15cc887935d073d55561c4827087870eec1e186faaaa7113c89983ed085e40942634e13813a384c03d51f38d3647ca888d111219547061f291c0aaa34ef492bd25722b10b0616086390cc9553e2578668aa9b0e3caa2554b81fe3f12aa4c45523b9551e1c485aeaa8b0b9c7524e479c8e1b629a7c0cf269d54ee21d953aaa8708b46e84e2f9c5e0a92aa0c6350d7a3b528d3c6351da903f607e91a6a20b1abc882553f8c4a3c82a9ed3fd0fde43aaa9dc58b0b89519605394649f630e043888fb0aa7307c487e5537aa6e35ac31f8d70aa6f18bc31a8d66aa6b35bc6ba862d1ae5532ea658f94aa67417c81a81211f41415e03880510132415aa3ac795243651d411255318b2218fc2e3552f8ad24edaa96c5190986146aa95c58b24be509c75855298cb6184a76aced50cc53b9631a8ee4a45701d491555278c6a48a4a1385c6aa4b012c89b80f291c3413c81381211f110d4e1a988e0aa4718d497b424b8c3e092aa90c2e710b9547e43b85711e8112f624e84bc8fcf07c4417915d0fce16b2a8ec5890d023b4430a551b80a6014409455198726456443b886f0ae25462a01c393280621daa8cc7cf2779500e2a4857101ee052ca015465a8ca1fcaa8bc4610811545664b83ff199115860908560a82b048ca0a551381aa275a81cc2e120714d8e386837f26c554461c39282aa1f012c943840eaa1b01e413e8edcaa172ac421755098032007407745a181d6038c2d05507940e25cc06a8b08aa0b18bc9a2550386c23b7aa7bc4a909ca109a615c38f073a30aa719c4a51c6553d60c2804303053b6603b8ed8a9e30144154917aa9db09849855281818a4a02852d0a51ba1) (q (ReplayFast.packedGroup 6 0x574469253d7855237da82bc52d20ad49f61c4808124f9303e9eb8c0eabc754bc96b532397ba2dc468a8a872316310a46fc6230d5e237a582d3231609313e5ab8c4f177655144b2535ba6b62dba9d5d5e1041a08049d555e1870e26ec18d80eb27514eae1c393ab27520c52aefcfb9141d2286aef8a66913f228444f917eabbf2ea458d8c46ab5b0bc4ad655dd96c215144dc55c38c7e45c2a80c7c90f9e2fc28a5d1630db6033c43281830f92570a5c3c20f26812d3636d914b28ed2cd65a68b871726251ca808b34abb71ad438153dda7ba282aaecd39f0a39575e3db87c1227157461cb91712ba221daaeac3972461323e3589331070e039c9a086a3191d574e13094d0aba3191cae7d0f310de1f3c8b884ad251a2fac8a155cda29a365c08e928cab970e2488255c9a3260622ae3c0c301dd57160228049031142968528148ab87052ca4855c1a1f24b72881c713220556fe26f8530ab7b083ca3855bb85a64832108c6271e41080e1088203004510362a4840caaff189cabf55b9833a161a6ccc3871b3156de29f854519a956d657495b38a8a269aad2d3ab13c14e8e35786e50b2e4e8aad0c10f06814ae695c8a04a9ab53545035599836e0e0c0ac9597a9ea021c412552f89ae54baac6c02104e156260db83ce869b0bbc1a68344aa9f011c0c454ada06204847ce45718ae221da997c6d50a354b7ea56891e9a1b150461d4a178daa14524facd0d0a82332217bca170a7a27d2086c2f70219380e5718e0324dd4a8e1c990f8a51f08341a85281a4f64b7c8a14ec9a5023b228a8c6b5241a35ec15d838d0dae21dc43585490e62553c8c744d989b24d6279bd4cd0cc53c0e1b587369bdf45345854a93823a2a4a6a0c1eb22a1308e11f8c989843071cac649df8f92059419e423fab4e4c5c610823f16b6326c5df943b073a0b9c2b6815f1bde456487c8e930a922194256918f0f9254b427189df12ce320457580fb1846487a64fc46b1705323e0e1818922da482a612c5510a9e155464f4c238a7a156a610cb5b0d76053464d8bbf1a82323c6128def0db61a3c2a4854f10ca308461187c91e6e03da647c15f1e06323a7f0c25b0c4a0e249514f03aa023f826a0cbbf047e0eb40a68b5b1936324460f8d4102be4a3c575836f1e023c0c8b692bb14e54a3e08d8fe185ce43cc6f791712aa23a5c432886f095a1f243e7947727aa49bc1538fe09a831c3cad08d41183e15b447288e3192a259c2c68b9d05ce1aec8798def22e2554443284ad0c8e069c29587689a830e1c0e180e70306052c6a04fe1814e3f8276bd32b04f654123ffc713038a1ffa49ac35f194508fe64c823f2b4d1cde3898ed6847f2efc49a815f193632445ad8c9715d60e748ac873724d24bbc9398eb910ee219429181ef016218f431787c9047d3eae3f79312926b326449a95a696830e7417386b522e243cc947886510c621bc6f787c90f821f3c2569477065649bc0538faa926b2efcacb89351936456443288630f9243d45ad839d248245540a5854901ee14cc64586a9173a4cbc4b34935977e053464b8c9b22b248ec87c926b10ca21bc31587c90f9e2d6c5a08c95192624d4a3b4c2b90f637225a0cc9b192e307c53982c5228505360a68c2b16814ed601591a4985705346158ba4829b05341c793b516bd2ac6ad28bb683cf079c13a41df9562077a4f1d59913c546c6130934493cf068c8d849e393ce14f44f1549d8b124f7a643c2610c1527a64f485450a86321a4f4c9e90a82278a860c4c90b0d3fa61708db68aaf14b42ab4fe5a93a3fa424584871fc93fa686084951fd152767f590d1091e430a0c3d589030d2f0ea4e8bc2983b30742a08c2495df2bbc2a08ae8ab63093c49f55afa58e2bc2986c195261956b6a848318ab5707ac6f455a9908620e2ad3c9e50a8a3202ad2c7510bc5568e26b9398ab431ac41c38dc4ab3f07ac747559d84c21f32698c4c91a61151e1739573071e3a5c1db80b502ca054c0ec8546ab37096c30a55998a8a14fc6425597990214f4646559590a64c9aa12c4df284a008aac9c4710d55564610093550b464f7a999d1b126664c9aac7c5a308f9360612d8d809b271be46c9558d86d6072aac5c6210df556260c58188a4c300c413f81cf00f649843fb53ab81d64eaa74fce9f0dad425e21e9096a47f164491f47fd87b21ff2ac3c36106fe561638981c7079d560e2b192dcab031c4c2c183d4aaff084c152520d8e260e0c906557d829655caabdc62d264d50168db8739280955e624e84209e27158c789557789121c22a57c527295d2fc61c78bf121d555d61c4829caae31adc3168e46aadf189ca4452838712189c941556b8142028c93f553788c6161aa9ac70f2a331894779531d8b164c72a89c2371ec5530ea2e8618a93b15045de44b18c6212c433154838c5a495e92b8662a87345a48c950aba1563fac0558fdea157027404f90aaa8071bbc37b83d4a3d704d4a234fd784f63f5a5bec62f19d51f4635c8b7c8e0f47ac38343a987520dc43e891b502a94f7e37386ab09bf137c9ef53e9838645a29efc4dd004520861f98820a7bb1514664539386c2072a260c4a10cc2130299fc82f10863c7c24684069393165c4e45301883a3f32971c1d1055e09a282bd41127ba017a770c6210b4a09bc30a4cdda67e3e52651c3851dc1287e08f905693f3) (ReplayFast.packedGroup 6 0x146a06ecd8d15d5005600a8b6b0d7200542fd8b7701ba17dc5b840dd8dba219442192db16c212349b880d78c5e2dea00ac0dd12da36648798865105e210c435873101ba00541e585fb19e633bc2c8957b182255c4540825b057652ec65e862729063c7c676401581ba43cc432915d16024ad48a680d701a200542fb8cec802b23dc47a86bb0b1a4b6c0f7912d07ba005465e853d09a903766cc90f310d61cc44328843105e101c1e580dd0bf6049e4b989770b2255ec60895711252096c15d94bb12d6189ca418f1f12e103766cc8407079610e42fd85f721e621ac39888630f82553419780dd024d0cbe1c28a5717c655ec5ef4127a1e6218c3e0954d17be1aec07f90f310c6205427484eb095221b4399886b0f3e190c9b49279120a345c16e8e5125b607ac01c8319019e049a06ec2fb21e6218c3e086bb0d12134ca2280dd11fe344c728859325b5037635d80ff21e6218c3e08689065e1344269886d0e664da410d80dd120a345c93b8e51005655ac71040dda6d2345c35d80ff21e6218c3e08689065e086c435879f083e3a941ca944509a2134c436873310ca210c72892db182600e409387230ea60372203d32f1b3243cc435879f10ca210c8ae86bb0bf624fc4b98977126e1644321862d080e55c495a914d225a171c2e282c9039a00d42698ed8927f43cc43187c10d764c1c9b488ff127e2c229b4d0f310c61f04aa6886b0e621e7c35d8591083e55ec608862d2ae2171c164805504363a1a983d54d17c5366636a8d990a3541766228c491d92307a6ccd32f187a17ec98385f7188a312462186d710d61e7c2c8862d0b8e01543988e7b2ae202ac608841f28a23942692c6b11b31190631684070912198a1d3cd251545049e07f954b024e069c1d3441f8b22190420f85c48c871644321905c927f21948ae8863256a24fc8a65359853a0a948749440a66315145a14ebd834645cc1dc928d2a360e54161827b0c163af49a25277834645cc1918128a47f1644608862d2ae2096c2e382bb05360864a2051e38c5a54ec73d423f8daa08fa260c0ab0981364e3768d92a3ab1c34a455195803e4ee210ec4a9043903f602980fc817302e4a1f445d80aa1172710c0511c411e3e013878e9db3015c76c515b814653c23f1c2ef22b506ce05081b28d8f1b1c3f1515187024f1a5b1c6bb16c5410e15d950c9e6f029ca7e4d938de6364a781d19528b93b5e15b90428ce318843384ec98d8648fa6c6d37d15ed34965f88c02927f00d43e082df288a24fa1fdc3fb0b1e16aa60ac249241926f602588728a5350f408c82f31b190f2e2f683cb0a5253144de95e9255d26f61e58fbf0a52531460a491387fe331a294c3cb0daa14a4103835f126a0b4c0f085f1070a21cc906851c83c3010c01e81e104b1240e36686a7137a4ea2294d32f0796179c2f884090a5237547df86a70d5217b460a93ab085a0fdc2d0d52f090114a61e585e70bda3efc2f8820704824cbc60a83ad070a09e435886dd10ca210c489831901d6038c29492dd187e240c2d0924f0d9a3b2453881e921f6096ca7283972a0a2dd2489cc1508121a9c182952f070a12040c3808123c610b499649039226240caf28b7698f306e40c14221a3aa088262ec3ff12d50f2e2f383ca982b31749ee43eb87d64faa1e5c5ed07952bf61ff8bca87972bf41e54a0b96ee2ce45054b518be214721e5c3cb16a12ce659c83971a592d469bd86d910ca1f246928b768b2700e42c94b39a2e625da1e5c3cb15fb0bbc367834f149b08b48d749bd885a178a294c6e709ae4d621e5c5f10b7a14a44de83cb06fe1f4436b886b0e622bf450b43cb949a0f2ca348b74949b1f4460a837f0dae2194435882f0e62293457ec7131e06071cac382bb0cd2067493b4a4d95fa4abc6948a09ab3e4d024dec529265d13b637f84ec8797456443288430d6a48ec317932b29ca294c9a282c71ca20b1413083ca8a534cc42de8a4d06fe0d7c294915922a221944178843141226f45248b711dae3a3a504d15910ca1f248a88713075e2ce479b8be11412490429f814b204a33fa59cd3f70c5e3452294cb7b0d761b5c43287c91086346c6948be715220b9c130860b06f611ac2948b831a09293660a915910de1f3c63c92f916722d445264c79982a4564432936928d130565bd86bb0dae219443793690f9e2acc60a8c78a5f34be452453698f924da2998c6b12be64abc1c3933101ce4d04351820d2be207040438188abe31b54af855f38be251fa5b6cb6d0a7e26e2997c5f1265d57c638a933896a32d44af7c2c524dd305616283b522863052a34cd2917c22d046235369a6d24dfc4505431872648ea97ccb4525f22dea79bc6bb0dae21ac3988865108639442c6923b0c5e4caca34839d1e6d4c86317885310f650c433249e7941e279c5484f3d8c5e4c9a62ed5dd2bd64a9c9bf95de97f70d949d48f3c930f261c62e954d17f54b9e97692e6927f03442c9475b87060dac0e0893e8b271f0407f8ea5065e073415a82210f2a1c6c2c984d10eb5342e9908d0aa6d334a45f38c4d23162a4279ecf3d003a4da2692cd251a5a2a3458d8be2922f12b43b44913922e304c489480fab8a203a669c20d01d236aa17bc2f70a8a334a450c8a11899222644485452bdb14fc65f55eb9412151466355e987020b4c78155e79312251c1cb8962abcb))) (q (ReplayFast.packedGroup 6 0x17cc35d86d90a1e21ac39885e7122a289a395c6d50e561452391c5e713ea342439192a118211cae2fb80d28e473424ab889f48a8f27fc503841d13c90e562a08bca81a71c9c00a872b107a4b3c08d856d25721aec36c886522ba4534921803510c61f0416f944510de1f3c42187c90b1a4b6c60984d3268607bc896854501a614fc0b7872309a2151c7a0871f072a1e8c4009271268a4b04305483d907a2c1c41e872b002a143c35d86d910ca20bc06e483d802a1cac35d87270db221948ae914d019e046c0af84d3002a1aec39386d910ca1f2441e93e92afa2f7241ec6bb0db221943e493228e571cac4d4872b0e4e005408d89dd255a134a395d49302be1c9c00a811b160a134e35d8e5125b600e436c88651086304c2c688630f821f248ae82df229a07bc89694450e561344269883c8eeb2f74ae9877490db18bc76d4733870a1894651820705aa03a49fc4727927e00543938c3d0d76143c2f986d710d61e7c2f3905c8e4f005449f86bb0a1e392c5178c428c8f2e1c00a44038d761b5c432882f1411049e3739534802b049c00a8b74865f4cc44da4015824e5774093801507960cbc323936f10ca21ac43188430e6243d4399886d08062284a7682c50e4d22865288a53247521b64368b3a8e6729145a98b4f0e662c9a323c32f002a0f2c093864690db2e545d08393252d191e13c936f10d61cc443190f50c8e2ddc5b98b2d27122dea323c8af11622d4c26a8b56865f17cc09380150c8e0cbc1e58a4916e62dc459686dd04c2219442193450c7e2dea197c6b122da1b9c1d6924e802b049c00a832f25f22dda201ca431e7a2cfa197c5f3065d005636a836f024e005400586dd10d61e7c201832f0416189c2f385f726b20aec5bb9311247e1c9e9958b98865f191c00a812716e21b74432882f0a020cbc11f4647824e4d6a201c6dd10ca20bc00586d50be6100c0f58e8f16e11356317932b24764bfc9ab8662824f135409395ea89ab049c00a952f1c91100e2f68402824f1aec3238975079621b436b886b0e62049c4508c410e4d049e43689750796191c093862711aa1c9c9bf8d2318221354ab8472796721c9a46ac2790d7621b436b886321ea21ac398879f12ea0f2c46a4c9f993e47e2505cfbb12ed191e09386bb10da1b5c4358731114225d41e586471882049c43688a112ea0f2c3238a0b1832574c55b4647841e0e1c35d86d710de1f3c435873110ca1f2431385f72912191c48ad37f1985191e13c8c1922e2570c94691430c8a191c47f891517d5330e6918c9b0c5a3b6c6664975914221b409389750bce1aec36b886b0e62289c620d37f152255ec6914a279a5a282eae18d1e92eb1b541b788a10d7621b436b886f0f9e21ac3cf8127002a082c31385e7001617dc9ac82bb0d76450c691923f1a59228635d886d0dae219445083cb12ea210c4f3ca6718923114a768ba892eb1aec36b886321ea21ac398879f04f2235635d8c4d1892234c46a8c4526564bfc321941b1cf523f625b8e7a914323f4450493fa7a6310247ec6d506de1aec43686d710d61e7c093820b0bce17dc624923f188921b62f981268e670984608440386de09962fd88f4824f23f487988650f924c8c00a8403079623f445090f310de1f3c435873110ca210c4178265024e1aec72890f310de1f3c436873310ca210c32f95df2b862a245038ebd12e5049e0938a0b26fe279a132c6bb1ca24b6c01c90f310ca210c609858d105e138c49f8a2707f6099457e493f8a02578a450c6bb0dae21943e488a091fb100c1e586bb127e25d4879886b0f3e1cc495c92db1986289c47e8a0b26fe478c69148fda1e621944218c1310d60e1413c865f05aa18949fd95df0c7e23f4ae84cc3802a275e28092ae92eb24fc20183cb0d76310c4eb86d710ca20bc4ba8a2f983e4df4616497590ca20bc7478f1f007221ac3988c45087217ec62491f91cf614fc3f4493f88060f2c00a893f12ea289c6618971145e341cad18cfa998743cc43787cf10d61cc43cf88650f9220bc10383850d764b6c9be8cc523c63324312948915f9289e64995c3193525d620183cb127e0054513897112ea28be7a2838f17b9289e21c90f310d61cc41e586bb002a394496d80390bf6140496b8d0913ea147c8fc87e91cf524fe35d8c43188a163436b886510d620bc42187311e3e30b49be8c1f0bf6520c6244265a1e6218c3e088650f921aec173957329a20994a909445017a52ba393ca2f2b86289a201c6bb002a1b5c432915d0f92100c39393230d761b5c43187c110ca210c3e4915d105e138c78f8e8f0e5628dc8c58aca8e574adc39147279886299c95b8adc88071aec36b886522ba005449f84030e4e2c1c8a68f332a5e33ea393c4e30d761b5c432882f1d1e3c7c13c88630f82210c3e4915d01ba1c8e01c8c130b1a1aec16f914d03de44b4a2283dd01661c9c39187a70e56149429393710c1655cc15992708807100c66189758a02341a201c4390d761b5c43187c110ca210c8ae882f09c616346098f1f1d1e100c2808b04880700e435d82df229a07bc89694450166100a49fc6bb0dae21944178c43185a4df460f85010a82310247ac2d50c4a4d623a9c5f70a35005600a8b75002a1b7443187c1188e25d4678954d17c1164e36a84e98bf6146a26ac2bb080f096ca5d432fa6fa2d8200ac6d5002a) (q (ReplayFast.packedGroup 6 0x203e7e68f5f087a3f2c000880f02c63fea517d09b09b2008a4ded10b2a5119d608f8675101d24767b68f6e901f400c21e90048ceb048c0908ff3087a3fd21b0c675235106ee1bf836106be06ec48e880f04aa27f2407ce53137906ee1af8361037614549068247273e146a1b1c19d1a610d860dd8a2f06c60d84522920d038a0dfc18d880f27b529160dd80eb145e0d841b18c1506c635ec90681c513761a8ca888295032a51ea1b0c1bb145e1c341b08516945f06ec28a871306c2146a50dc6b1060a542a1b0c1c101ce0d8249acfa508763e9a306c3f70c1a178a1d3c3a70dad235650d8f888fc73dcc49a8f771ee9154646a87e283770dfc35881bb0dca0d7c2a88a2f1dbe0c6c34e86a7007a04fcae34a2f849e15460dd837f0d62289c593855106be06ec1bf8a45167e5074ad6883d145e092c2ff4b3f841e1024ad38a45167e10d41af87a2967f2cfc1bf8b2706be560259fc5510a2d29162a88a44967318846594b2786be15441bf82d9049220f418d8873003610bc528c4c90f46569a522c5ef0a3528865ac8c89177a4e04501cc89190a1554641455186be2884a0e950305e2154416c85ed29351546510941d2a060bc41af8551140628be2f7949a8aa328842a88dab0276145451795869487092c9e6885e945f1c4c4bac4c92b7115465108dab02760b4c669808306be540c1788271275206ec4ba85ef0bea14449b184350cb64024204819d0f4629cc2a88fed20ee09fc84f4a278e223712510c35f06fe092439b92ae88a311447364a1ba10e10fc8454a198c42502ca5e4a178cb61852508c4710c2927f61bf83630e1a0f524dec139063506ee4fe81bb0bf2146a1b0c36106fe26f41e74a0d9dbe0bc4a4d49fd83760dfc2fc93510a29277604c80a11f9d24761b0891c936b26d44ee41bbabd606ec36a89fd0a35282600f801b01dd281e439831a874f21ac3cf83a694070d841bf87370a2927f64fe81c7255d27f60dd8a172b0e1c4c0ce8dec93f318a48d449f785de22ba4eec9dd1f1d154661285510a9632a24f9ceff1d1d27767c5843b1f1926f60cc8148936b26d4220843f212926d684b9098935300a4013800091ab479446a49758a2213120d8c0a1036124d6220843d20790f3691b83cc923b0dfc127813f063524563178ed4916312041fb47a3a22222c47ea8f9c8a530734a3a94a683c31a9c1fb41bb8376146c2f781e1122a0d8c3d185290ca6479481a896716b623f607f8c8a83c324541b181e10bde1e8c294893511fa25d45b58cf717ae0e74173891c92eb03fc4ba48fd8ca623f49229034926b25ec4a18957073a0b9c49a491d86c617bc0f08cef123a2a024bacb73165a292476495a929d924d61b185ef03c225cc494891d8b2218b4ace49158f4633cc696897706c614a45bb80ff0bde23f63299251206923566578cb8837706ec28892aa9147247450641bb944206ec4fc8a0313d212dc507862f0cc6214487a92cd13fd06ee2f785430ca60d846a58435219e27a41b081bb1146132c09f90d5087e3e82458d10d08763e5a451c70d06fe4d8c45183d4915f0c4c18a80492225228e18d819524b23b32450c04b25ca007c07742139b6a084c41ec9bd063507861bf82d3126a081c0f088728fc732b465b47a386c60dfca0e877705de1b2c3f180bf26cd1e4637391048e471e4436c43a793c60e9c41e87a311421c8c962853f13f92286667853f13e520f629e8545143628449628a188f4756dc4fb472791fa3b24668472399b232149628cd489a757b44f84403a5a226621d3c6b9221214fca3c40d7a566103496940d3aaba558c3ae4015802a034c5ba4015874e005428280d32bba134c2f9801501a60e9c2698b4508062dac5bb8a490d720b1406b8e4688074b8437386af22da1f445bd86d910d61cc45b08b7710da100a269c4d301a62dc2269c015074e14141d380d3002a2d845b586b925b60ffc201c50f16b50f2e0f59268874f4d6c069c3a709a6034c35d8015188e1b6443287c92bd6070c073838717c255f40c143a781a62c2c1d385a9188e2f8435d86d910ca457495a886f0f9e1f245f88726874f034caf584d3074e1aec20186d910ca1f2406980150386039c1c38183029655cc60184030d761b6443287c9074e005407384d303860e1c0c1814b2ae620bc06983cb268256ac60443a7802a046c069872308062c2c92186bb0db221bc3e788650f920e9c35d86d910ca1f2443187c105be45849218035288a4dac0f788a314be0e3c87593fd0e5e0cb415382690fde1e8c2c580b927fd1cce1ce92288e4f1aec36c886f0f9e21943e4924305be458401a838f21d655941da47238e46034caf5472388061aec36c8865002a134c069915d0e464fa435d86d910ca1f240a5957301a62f82391c0cf01ce37ba269c0d31a15100e62380d38806134c069464787fe307a269c5050029100e9578647127e00542698b870805134e00a815f127e046c26985f313ea4dfc6884647a55e0054a628b0501a6002c32385f3248607ac31387228c8f00540af893f0236134e58284d32925034e32380d30e4e0f2ca6a95c32bbd1cae1b287328c8f034c1c38647002a070c073818303260624395919306ca05223bac387255d191e95787750c8e034a3bac0d30e4e005441e92af0807100c3ba483da55e1cae00a94c501a71cac00a80d30e4e) (ReplayFast.packedGroup 6 0x77caef95dd16822bf485a480f841a39a2307c47b09ba0fda2e6c01518b635bc638927b172d0a8e23d84df277d03be1ff8cca8107092c30f93cd298501ae04192af0a1a01b42fd806b255620dc4a193dd2bbe4a9c9358b4112ad01ae04192af0a1a03bc103883d1946281c021806b14123754354806d075a0a8c9a98501287a532c2c1857b031614cc23e85cc8547020c957850d01de328c6ea8207140e01ac03680150c421404a1e86a3075a0a8c2c0c5851de50dfea4b801481df01b45eb92af01de1ac4a4b40ef80da020c1bf820f01de20dc0f585f1169d159e492892f1266249c4918429a86a2d02077c37f00da0eb421481df255601b43e886db10de1f3c12780ef03420edc95344f98ca6300a242c98d12b626444988dff132910a64eb808286ff01b404195ad140e01ac10242a383be532a102c2db085103bea6588af06164e5a041c9fd00da0eb495786b1010637541038ca30d521a8c34e8873107a006c02180ef0b0615ec2c2818b0cee1bec29993ed090a005495585030bde10cc10283ad177a1f8a077cca3040e21cc00d883d11ea4abc07785030bde10cc528421389921e8a077cca3040e20f46ea86a3042601b495786b101de1bec3108bd681df21cc02183ad0de21604151825b01de077ca6592ab254e250ca68895683bf4a9ca6b83972bb903be611851b09f61e8a041c06d255e020c2bd80ef062a1aa40c58533031a0eb45de8a0d23d103be04181df0bea228403692af0b0a17bc28186b10b060eb451786fb0af617e403685f5086a1e8ca84822f075a474c51786b105b618a412c820d0dbe03bcae394730c1e08167f28a2083bf020c957851b03be083c102831310e61a7400d85e70862159a0efd2af0106062c28d90250d6216142c1806d23a610240ef8dc516b1077e204806d1846146c1d68a2f0d620b6c5de8b530fc60c2c27784f903bd020e03692af06fe0c6c18a820f05e6020c28185f9023217bc7be883716ad020e1bf831505e60c6c100820d00461a9c354820f255e01b4358851b1846203c2048082901f0c5434e86a91efa47a42b18b8307da13fa041c19309f640941fb8083101e16042648dc509010dfe1bf85f511420dfc2fc95a706fe4abc38585ef255e132459f4c418b1616ac4d88afd16c20e3c616437f80da0eb41bf820f107a17cc2f3824b184b194c00a8c15a6a6300e62d90bc86ff2284036837f17af0054955437f98460dfc28d92af0d62525c036950917ae40942b180c1284a0b6c264820d16a52f5e1d68bbd299647a25decb6d29ae0e74a60437f8a36542403683ad255e1ac40c988af09f602fc81286a30d4e0c2c077801b08fa0dfc00a93530fc62dce33c84c886ff4eb41bf4b59802a12042e64b53984609642ff85db0f4522c621a88b0967f1e8c706858693f7090c48148f5840e17b447a44f589ea1b4a407c3ad101e0d2c3f1475b85b6526a1bfc27105b638e412c85d50cb5031682990650cc2418a036c0c500da143c04b435f9ac618bc6ad406d818a025c03692af01ce1d6a0dbc271142d031604b85fb06fe0d7c0db86b1018a367465183150d4627ec389933893f70d7c062837f036e0c6c10686b1062a1a8c59f93a90d52222423d93be8b9b3f944fd853f19ad03165a9820706be06dc35880c5241a091c20c85cc96af07ac5a7d2b927ba535490b95de818b2d4c10681b701de0314060837f06be2d3c389857b033a0f3a5a9cb53032a06741af86b1036e44bc3518b3f0d522d3a5a9c35f06fe06dc358912f0d521a8c59f8713079e062c2bd8b4f8a66222259fd20d05a617366bd81c50b9a440a0dbc1b7040e4abcacc92d68c37168c30d4b279ada37a46b045cd832a3c221e4c3c9104906de04b8469012e17ec04b835f1dbe507417881b7085309642f8822e836f025c2fe851906be0dfc04b831b1dbe0bc41698271255e578407585f10d4e1aa4214845f07ee168450b86f1010e06dc9e788248377115427f40978b9a025c0dd837f06be14144fece5300de00f418d45cd86be173233bc29b054a1884a7c45cda55e025c1bf85cd0382039ca6295c88b9b4eac00d806f012d0f361d58d7a846317e428e4097879a0d7c1bf85cd241a19dc3518313046247c404b4677879a06ec2e6835f1af64834389837f0d6219dc1b144d98d6217fc26c93aa8b9b0f341af81bb0b9a07040738111029117362e683cd0a3a06dc4fe45cd84921732506ccdd205527de1ff8a788b9b0d7c1e681bb2bc217341f693c925ad17461ff8cc08b9b0d7c1e689bb0d3a06ec9cf851d0d5206dc9b18199033a13fa2b3c18d0ba10f361bf835f255e1c4c2b383cd0ace0dfc1af86a304920c4a2b3c567283a06ec368835f05de4abc2e6936706fe1cdc4fb45cd8ace4abc1af81bb0a0a1b44177941d06fe22bc11883468acf0dfc1af92af0ace1c4c2e6456785b24abc389835f06fe159c2e6c1bf07a9159e12492af06be06ec2b38edf0d3a1aa41bf831b0e260f54506818d0b9a17422b3d2af164e06ec1e087130992159c2c34b2786be0dfc9578a718e2606fc1e74a2f8dce1b9492745cd8d6229c4024830b040217345174a718bb60962350c6e50ffe1a8432c92328cef19dc2b3918e948b46a426249358b9a29c23f1c7e3126a10f422090de8fc743647d1843f21ad19d633a87e2923b1b942ce8a2e8ceb19d47bf811d1239)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc269460d80d60e141c385ef0612167437686f90d625424504851b0d9a1834355910127821862306c59d00da1ac436691e705b6096227cc0ef257231741ff8afd09f230b48fd89f08b4316740ed861889f326dc5b3894122e62d0a274c4e9073a0e5c5d344e996560e4c5a144dd980a098455244d98eea01aa240c46b0e110d2e1a5814d0d924c046074213886a1f8a0fbc5e7036d039e07790b480d701ac0fb80e7191e17e4274806b03ee039c2fc806d0d62525c00a952f25b1039e03593ab00da039c00a81f7090214349a983ad042613e2240c1f7090201ac26e9398890312040fb851103ee12042fa80e700da0eb44fe84d91baa21cc31b937489b307dc24086a70d52140c2fa80e70426102445844818426039c18ac65300da00541d68c1481cf01ac9d5806b01ce07dc240850d1376083c20485030426168c21a860f00da0eb403580e7062a07dc240850d1376083c2818213086a376443986b101c6046428684090a06093c26c85a112ce171626487e28b43532c0bd857b0b0642ec3f18fe51405136637286df1e99120603580e7062a084c24080e31bb21b4c4dd806d041a1ac4ac8851b0492118c43984d90c560eb48538f3889b3171496c448183ee140403580e71376083418a80e30dca083c26c42658ac65092073c1f700d6039c03593ab00361204035821305e207dc03682650a1a27f4a26875a8b3f428c83c827f1fdd09962cf875300d6084c35393ab0b421884132847b2a51099610985ff08d201ac10993ab0b4207dc179859f00da4b64310811900360eb42b6815f10e617143158a1121d209640dc828b04c9171643995c08b43084c2ff82f100da11a43ad459f80d64eac00d848100d607dca97850304261a9c28085ff0496187c4de44818616081c043818684cb3e5482a902b28be3f8a109c21300d607dc2f785f10a36039e073939f038656c2109c06b04260c5407189bb041a08042f381f70a0601b42f8824f075a1ac448e84d9002a4d4c31b421380d64eac13281f70bce17c400d842d13f6140c6118409042509962f885e703ee01ac2e985d5275654bc28286b10812140c61186a70d461aa436681e1090218340dc91a90df615e427f8193030a3f443d141fd9892312c9358c4483ef01ac9d5806b03fa099403681f70b3e17e4493459f8036007c010861d04e22842132c5ed04c910ae2c585c51bbe16b21f8d0bd06d319dc928925283fb07f422a836887df344c68d86351a2d0da603581f703fa0da4215806d07e2167c2fa83ef082a168468889f51a12342c2c88eb1284e48a22d0d4e5029a303c620882d21ea1e4c2d08d108c37408c7b4844120410fc61f880210c3510ae215842d0cd717bc28a45a19a16035c96b43f38d361a641fb41fd80da19ac00a81f7075a07f42fe85f1182907f60fb806b07e6167c2fa840903fa07846ea85a083c31aa40f045a180d607dc33583f30b3e1b842fa86b10c521caa2cfc5ff170e14721f9c5ef0b3e0fca0fec66d0bfa16820fcc1f9000a07f22d0c06b0cd6203ca6285a10a2d203e33685f50cd618a435886e10e57206c96b466d8cda19ae01081f70b461cac30dc6130c36188413843f38bce0fcca8995d887e71b3428a41f780d64eac03581f706d200841f883f30cd617e4336c06d124d19aea3793ad04cb081ca6282648a27083c12543f383ee174c32d436987da4eaa0fbc66b0bf219ac2fa83f300d607dc4078dd90d521a9c289840907ee0da20fbc66b0bfa19ac2fa84090cd617bc03683ad07e6019c03586b10a2e19b44dd8315041a038c49281f72755249623886528cdb1aa4353892e8cd701b4035866b1bb21a9ca6283f305e219b4492495ba326050c0c4492580d619ac6ec86a70d520fcc492845f125f0fdc9d5492580d619ac9cf8b87081224ba41ec5a3275919ae03593ab0d6201b41d683f300ce19ac41e466da75a249a335c66d0cd520f61f98b510ca6168c28e851908be4cb21f9c3f300d617e49d585ef12490fce03593ab07e614542f885fb12490fce036806b107a376434e80e7298a2e1c9d583e707e60eb42848c2310e6256c26387e292b7464c0a181350302065c27f4957849e1f8a497c4c51846093c3d146c98d922fba493c0151a1d24963958652907b20f42fd89238be2196a41ec51d046217bc32d472b88f64b5a364cb47073a2cbc5d546779a5a491469441f78d923d42041c47b07ed01ae035880f0106375435381f70be6179c3138db517f60f9ca94880f040e189ca5e8dd505e209da0fbc06b03ee0dfe28892ae86373ea486e844121c50c4e695862f1a5d07de041806b0e564abc035850f010601ac03683ad0812308c0ef8313002a03bc2ff8dd505e21a7435186a91946081c407811b0d620bec2de831b03ee41e218dc3910ced07de13c808504ee3fbc8518031039e07dc3c58763236e1cec8b78879212208ec7d1431380d6020c1038ca31baa203c5fd85ff0c420c4c1c882a486271884353869d0d520c4c5db83ed29710c4e2048a19044e0fda077c0ef1a31020e03592af0a22020c957806d0d620dfc955408380d601b440786b1107a17d4107831b0626038435486a30d3a1a9c178808317ad20f695c806b255e01b4288883d255623d69ee81df2bbe49aca6a4873a9ae4e541c98397165920f62de92af00da0eb4035850f0a22308c20492ab254e) (ReplayFast.packedGroup 6 0x1b64432886f0f921f3c15142f387260e5c59d42a38c420e14103827906ca43e4324864b0546522493793bd116e22e44a681a722fd0a8e87c864b10ee09e459d88cf119a573a132cc0b172a2d04637421380d60d9c0b7806d042634bc9a98d211a5608ae914863510fe1cc43328c4b04430b14547421380d60d9c0b7806d2622084c36c886510de20bc3e487cf04420994a6b822a84cb2c9c55b8c1918fa2fc45d0422b8f9208ac9638be715222dec5f88c4c845731ac9828aa6844331cc5568d6d181e4c12109c87326221b6443190f521f2084c91483ef258e21bc3e788650f922f8c6248b7717e22a32109cd1f0db221bc3e781fd076a0b145258b4114b90816035836725b107a613286d283cf4c4436c886321ea53549ee92a7230a57720f1c01518ee2d545378b1b1771078600a8ab9183635d463f8ba32762534a085c01503d2042c6af8aa51722358c6348d4f24f5067e9df888882df17c4062c06b06ce03142ff40e98c4252ea062c06b04ae0312073cb7d19c90316204806d00d60d9c073820701d2308c1d680c5070e0c6413c85bd05f6094c120819f002a05ba0cfc20700d6094c120838706ca0d9c31082a52976020428d93a9120610b4a0581e081d30314036806b01ce03a400a820704f216f41b382fb04a609041d68c2302df4d4c0778fa320f242448578e6d039a0aa411040e98c4203ac182836506ce1ac412994bb04de247428d40e7818a0e1c073819f00da05bc035836506ce1ac412683190d4627e4358838706321aa4351869d03ce00549a98c23075a1f8c2e9848526a6308c1d6862901de1bec2c280e8833f0314035806d02de00541b380e7070e1ac40cf83ad26a618dc4fc419f860a005435883ad18464d4c31b87e30bae24d450d416f82de0314073806b06ca0d9c036824d0992146c1d683871846067c3f18837037231e40c98674833f0e1c18c859d0ba610b4178952f04e238e20b7c4c900d60c14036836706ca1ac4611851b075a05bc43987e282df1b9449a410b98d22e441cb8d62818b132406240e9a0423e8c0919060818b01b403583671846077c1d680c508121f8a062c06b00da0d9c1b280e7049a09040858253033e03a428d85d303c6102461181df075a0c6c30d8d2b075a0c1c812818b018a08140b78a30840b0314317816f145507a61af8d5e83c7146c21682f305e2308c011840909f613cc1d681df0c6e138c2b6831b0c36013c04486210b022edc077913321b63e8c83090370a3e12b4090919c81d30eb40ef86370a361ac418c89350de6078c2bb81e901d2172a0f4c6cd25261a9411541e3aabe228a0cfcc2303be0eb40cf84090b89067e611851b03be078c36e886b0f3610542e984f309f610b49d4819f095e0a8c221419f802a0b7436e88650f920eb461181df0c6e1024027861b01121884a47858104b6067c0a5837d17c603140ef83ad054605bc7d181231235078e00a859d075a18dc36686b1126a43ecaef410b80d601b41b38365060a1ac4450851b075a308c0ef8637126a1712074c4d71145039e035836706ca1472035c06b040a0c22035c1e90be601ac1c3806d0612136428881df18460eb420480e7081203a412a824f061201ac1c2838703d21364288806d03be308c37986f9021619bc09f83170d4e0bc41388614821748041d6813f0286161c0cb8e8b0aca42d41d689991d52078a074c06d00d60e1c18484d90a222f5c035838700da0eb41c281e90612136428881df0df2308c1098409062a1f8c2c185770cde19ec0748311041a042c0a441e389a603ba085c6f9021644d450840e984b243a430a86170d4e168c0f1831708fa0384074942489f3267c29f8a9c862b3704218802110790c260f485fb061207a42f98408861307a42fd81e90be617e418440e7802a039a184c06d00d60e1c18442138bda07a2102c50f09b107a603581e9040a0e1c28692ae840b13e418a806d00d60e1c0f485f709f208140f581df169d081627c821303d211a403584d903d20e141c3806d0a1e542410244f98be207a2109c06b070a1be42cf41e983d201ac1c395a683d301b4035821303d20e1c0ef820f16ad084e27c821307e317d4204421383d201b403583870426077c1d6865307e1084e0f4806b070a1be4109859f862e1a9c17881b68427136427c81e900da01ac1c38213007a14440374213875a140c0ef84c9042513e60f4806d075a13e4612806b070a1be420485970b3e0c5c17881f68b3f10242cb81e900d61be4a94804b1b7113e6036806b070e2f5c0f485130bfd07a603681e90bde01ac1c38bd6860f0054451422b89fe539c45141e98bde01b40358385070e1be435885e703d2080410683070b42247411544d390522db4a6894c08457308c0ef8751075a1024264895683d301ac37c838503d20c5c17885e700da13642f786010b7a0eb41c3840909a6077c2cf822b070e308c0ef84f901dd167e2ce91010baa185227cc6f90b3a1a742de850515621f4431584f91a2e3a7c87c8ce289f30ffc57e8b61185a2d0466644d388120c2661183ad0546077c85a422ba12209c4044822a854721cc27c41e980da01ac1c385e703be0eb4204860d03d242d2115c59f0fde428a0f4c38700da0e142f785e7184603a407083090b3a0a8c11581e904b64ae41ff951515fa27dc5b094d318590a8e01182a32572)) (q (ReplayFast.packedGroup 6 0x30fa0b5c0bb01d201b400a86e50c3a3494197806d00d602ec0748365002a1b9430e8d251752257c4338b9d067a052c0b589d9204a55644ed416b80da01ac05d80e9002a1b9430e8ba91a4a219c19e86b102d205aca4b830d0353022400040e980da01ac1b3892700da21cc05d80e91f8e096c13c806b06ce01b432f81a903c235445fe8b8b121e317c48886c121d6232c3e587c50f921f0c44187dd27fa455493d83b7056e078e2568bea83c306a405d80e91f8e096c03681e103c62ffca688b8c83c701b405d80e91f8e096c0d481e104f2197c43b90f922b212b4432886f0f921f3c1db83b5014e0ab416687ad03c653441bc88b30ed5078e59988c5118e573a0f0cc61175e2d2c35a8b4c835301ac1b38d0f01d202ec7e3826f04b601ac036836503c2547c9748e3d29a206a44ae41e19a1a21dc2a489d518a249f40d3d387284903a6036887300d60d9c68792af02be01ac036836501d24c4436d886510c621bc3e487c10f9e078c0f081f9040e35345ff8aa1034e2e32103c06b06ca01b40af93110db6219443187c103c207e443787cf076e0ed405380bb0f92197c43b90f9095a0ab444f8d0917b64b1c5f8935a83f34c4436d886f0f9e0edc43287c9035215c4499895d12a2069c4c541e18f9207846198c61175e25845a5853d10ee43e45ce82e7067a12b474981e7816a156a0f0c7c903c23434628854109ae2d0c5c28ba683c74c4436d886f0f9e218c3e08b3518860edc1da80a703c6261c54f890b121a352466d82bd10ee43e429e891683c728749a341e1989e1a3c2a08c2e834f2fc4963410b86ce4aaa074c5ed017701ac1b2836700da02ec10780e9002a042c6b8899118f62e7c6ba86c1182e179c62d927b26c221ec44181a30f921f3c5168b1b070e55bc55a410b817617dc036806b06ce03a400a93530176042c62d81a7183635cc0f08ba31ade0b9c2c886270f9a094c20341a780da0eb405d820f00d60d9c074801526a6042c62d865320f6079c1c385a905f6069c13c8daf03f2094c12082570f161d8cabf90b321263ea48db873b01020aa48cb802b29d21b042058ed507ca11b487041a7802a4d4c0f181a72452220c3e782210769079e074806b06ce01b45eb41e3802a31dc5aa81e30c5e1b048c341a7802a2e5c2e68aab072e353a0b2c06b06ce34ba085c5e7017503a6035836701d234ac074806d075a01ac05d820f04ae179c300836526221b64432886f0f921f3c0858993183231f45d0838f1c7a43ac17383b5034e3a5c41581211f0d03a603683ad017617dc2f38513220e01ac12b824104a60fe41b3836502ca4d4c0f38cbb183635bc4ca8c7f17460b9c362822b157203a412d83750f961f243e187d90fba0cb41db8121088e12d467541e780da01ac1b38165017617dc2f3851304ae0904129836503ce4d4c1d685970c3e441c1098387040e2a3c115c2c521da0ed48408f9321621f84052843f0e623b5c993421383ce4d4c1d685970c3e441c1158213058a43b48408f932162029421f89ed1dae0a8a109caab133e18d413241e7a6a630a46388635245221fc3988edb1871059603680bb0bee179c28985970c3e01ac12981e7042605941c3820726221b6443787cf15220b14a6b83b482cb084c0f3806d00d602ec2f393110db221bc3e782530b2e187c2fb851306ca0594115c385040d05960ef81648427079c036806b0176179c98886d910de1f3c43190f510d61cc443287c904a617dc289836504260e1c11582f12afe36f46bf862b21f2053476d84e885e3294c1788d8121f10bc6529922914ba43ac525422b858a4c9c93791430c6a2cda109c213070a2f44abf4213a6221b6443787cf10c643d410982c503be0ed2109ca530ace48a48b9899c83cf042c0368c4c821701b403580bb0bce083c2fb85130b2e187c129810b03ce0e1c18c82f102de081eabf81fd9b7a54a20b7c5970c3e06da085c06b0176179c28985f706ca012c9f880e32632165c30f80c5a79a54a205dc06d00d60d9c0b780bb002a316c9a980c51ae235ac6af8c7b173e35d460b859123121af472f923110f61f24a909573099a14947ae8d46818b01b40358367017600549a983ad02de316c32980c508720bec0858279040e41ec0fe821318fd07f60b7806d01760054035836718b60eb49a98653018a042c103907b04f210e417d81fd0427094c12082572166424c7d482c90056114403141fd86ce01b417d8c7718e231a435e923104a6095c85987af1f51042e00a935318b6042c0f081fd0456084c5558d6704c22e5c6b386c12ba90bcea66866484cb0bcc4a78265149d0bce1cb9185103221fc0d18731264e24c2151ca8f12f209960d19332842730345308635245244ec99341fd98e231a45aa8a6f177218d4914921705ce21ec43f87c90e624bc41ba4165876a0edc16289330346268205dc16f00da01ac1b38213040e02ec6908d2f26a618841c28d2b245221ec44187c90f9e312c5f2948916f102ee1098621070a081c0b7806d262202ec36c886510de1f243e78c4d17ce52245bd40bb82de4c44109806d00d6099405d863510e643e205dc06d00d60d9c0b78213040e0e14310931104ca23fc60786d910ee43e4432886f0c7618f43e487cf03fa26941da80a7057603a412d8bdf291236c49cd88b50a46059405d91aa84cb01b41328c4905e6) (q (ReplayFast.packedGroup 6 0x67c28192ae80db04b407d806b033e01b41bf86cb0bea0bbc3589509141213842d386ab0dda0d441a9406d81f601ac0368d8f03d6083c0cf85f905450d960778c98825b04b419ec5fd033d04b61af80fb00d60cf4188819f06a208dc36582ef02590d4636582ef115e4d9a19ec0fb00d63efca3886f906ca006400d835104e2146c2fc865b06790d9607d806b28e21bcc37c835f05de3efc0cf85f90d960c6c1a7847101c202fc28b834506c3063c4ba435f81f601ac6c780cd05de4aac184c6cb06110d3e11481b6865f13746ad43178106008a184c237235d0c1e37995368457066c0c690c0840b1854ac78616833f4aac066c0cd1f7e02ea06bd4e703750336066820f01760d3c06b95bd0df2067c2dd86990d4a0bbc4dd88891c360c143af419f819a083c05d834f1b1e56f437682ef13761ac410280e10bee012c4cd93190d364f340cf4205819a083c05d834f1b1e0bbc10240d7819a02ec107834f1b1e144c02585f70456038498c80d684570bbc107834f1b1e144c102c5f713764fc2093ce05200d035e1388a42819b049c2f686b101760bbc066830703d6080410680d70da20814109822b19f5084e79183f51705081696b94931a221ad410240d7860e083410081eb019a43bc1098cfb21de1b5c4328863108643d41098d131a36035c68a4307817603ec17789bb019a01b435883070da20c6c1148309298220a44d18393134657ac9258cfc86133c8c1fa93c8860f049c2fd80cd017603ec17789bb0daa0c24183851a861343bc1d395ea860f02ec07d8d8f251e0bbc4dd80cd025e0c1c23593bf23e63ecc114813a860f57aca6a92272bbd04ee26f8304825b04bc1a340cd81f602ec0968309019a083410086e505de1ac43688707068e168c08a9354819b049c2c980bb02760bbc6c28113060e038426d81950199020e26f8082827702ec78d812701f604ec18485fb0c5619bc36a85152bbe45ac87c8549071a49240988340861308dc096413b817603ec096820d024e187411b813b1422185434c810c827704b41008270825b02ec18486d102760bbc07d89bb1b1e049ca848a0904e20c6c18c832f06be19bc3528a092a1209c41b08da3025a17ec90c8a091e920c5a1b0c19d0bbe4e3a1afc61d067b11f430b432f8dca4e149e093ac86370bbc8d7431989ae0c14a738da2862f1e8c4f143158d4a0c149f0830d8326066c29943098276164c0934307a51e1b9417786b11f8608a4132c4710e0d04ee07d86b1024e02ec1778d8f13764a3c07082650c3a0c1c01082290b4a04ec23e866f0c2504ee184813a860f03ec09380bb05de363c4dd928f01c218741388307142104ee09d92ae86130674ad043078c5619bc957813b0a920c1a09dc13b24910c1e8b595de84cb11c4132869b277e11ec01182292b420c160ca819d0a650bde2fd823085e3485ca148de08547530441489a307262d3a132d3df044308a48d7420787ea4efa093c0bb05de03ec0fc80bb05de03ec09389bb03d6081c03680bb024e278417780fb13760804075822104ca0a8c8ac91671aad0a8e432886b10c6210c39890f505460bc46338bb114d6318ca768c6485e30bc46a98c0128623552178c2f11ab2035e26f80d685e34e2431a932714b50a8e6ab8d61180e2a9ca768d5c84cb049c05d82ef01f626ec10089e101d6038c03694250a92346c9368d1b0daa0fbc380422180da07ac13282210dae3944432886f105e1f3c6f48d691aca302455495ef18d9099610081eb13c203ac07182ef0d620994359959084cb278407580e305de01b435886d710ca218c41788150b5a16c46f485890d0a0fe479195a5284a137c23d854907ee10542738d39187a55845f6422b8426088634091a084271b5c7288865105e37a468e420799fa4b1c67d42058dae2194417949d0b59049e05d82ef01f6049c0fcc6cf149907862c585c683bf18d4993412780da049a0decd2d06d24a8c5f1416b93ce311a0b2c369264e295c54493891521049e36e810b90c643d443587312bbe4a9c9ee94d50c6a4e249938a5681f70d3c05d40e9938e15145e540bb817617cc03680fb017603a4035836726a6005430e86e51a4a077a07dc16b02ca01ac0b580fb06ce2de207dc0bb00d601b41d680e9021606f4375836702d61ac41c3815f03c2049c2b681f905ce03ec0d08205040e15242b18e9b01fe33d2103c361249103ee17386c1076e1f1c7e993610fbe148c25687c32a8a0cb407d855a83f301ac0b5836717c906f60de8d24821701ac0b5810a83c301ac1b2836712f205ae05d80e90e1e01b400a86e52a3202ec074806d002a18743728d25024e01ac1b285ed02d607844a88b99137e24648b341e183f2078410391ed134228a48b392c710ca54044374207a3da28920f0c92103c2262a0fcc95d23da27420b5c0bb01d201b400a861d0dca3494aee806d00d60d9c1b280bb01d2049c00a861d0dca34942f6816b262215b417381f910ce2e7419e91ed040e2d048b3858b10ca3ae443b95210a5612b405e855a840f052c509902505ed07e648f897303c3459c43289df1c7905ae0b5893d1366068c4d2416b802a1874387816b03c238f40d189cd22ce2194431886f105e43d43e79281098627144d88c2283c347b44e5416b923615144aa4127824e01b403583671895049e0368c4d00da02ec074816b024e) (ReplayFast.packedGroup 6 0x92c2cb941f04b601ac02786dd10ca21bc8ae87c90f9e4a9c96794c12bbe099429e80d31401035e36885631706135c06b8dc11939042e36894e71e250386027810b02b60382085c10b02b607e695795eb27ba535464f888882b74abc31186af00d6013c444838b01f50456098858682174abc2fb804f00d6092c98c838b04e2042c089c65b280d042e357949681c343bc08586d681bf07041ea404f8bee013c2f9815b01be0aec06680e106aa0f3207ac1c50706565a070c9f51a164cac688404f81be0b4c95780cd01be0c4402783c1031a08f41a0404f82261c4c03580cd01be07e418880e101e2022436a829d0a36081c8f482550d5e013c7be84f1022a34d47d7833e81c34abc06f823d02b601ac44480df0622033412a822b01ea04bc8f980e08457056c06f81f90622033438981c7053a0eec13980890d5e0524027833b261208ac37585b3067e137c444422b8d5e08aa14ec3cf0df216ec11e834283f307e4957420d831a0d020fcc20d01be0f140fc420d8e261b5408982f901be0c4403587bb019a07e41dd90a50326037c0fc83bb019a0c440ad8889041a08f49ce420da60614da0fcc6af0b6e08aa089c2d901bf179c06f40678906019a06fc15b06120e0c06f8627041a0a7206fc1f902b617cc06f86dd10ca21ac421879f0e6227d468593171a12190439340df8daa07e4066815b06120c442f9851d0da20e0c35794210382044c32985c107aa1bc418a814904b2039406f8339133634d42dd4315827e256a188c35501990c2695781f9819a07e41aa920c83f31c4c06686d503f21be4311825105f32224103851a83f322240fc815b0b76166435280e083f30334035913703f20e0c0e287ff04a2065499b425186ae1cda0fcc88903f201ac3dd80cd0daa0be4020851b038e094217cd1372632102c9e683e9277d09461aa8259066e05220fcc5f30e26081c44441f7838e09420adc24b0bee187c2f385f30b2e07dc0fe8b38819b03349ad80cd03f2056c00a83830e2607142f98b7716f6481c5ba415b819a4d6c06692e10dca07e4357824b00d61b540fb95cb033e17dc2f3913702b64e0c18d420d84ee17dc0f4d319261d033618892d70bee08340fc81e9232a00541848e250d5e189c035931927761db417c8081019a137c29886d50bce13d20f4c1e9041a0c4418a86d503f20e242f987150f210c5636a81f9041a092c372806b0d5e54bc2fb8b390bce4c6489b8318841b07a4035831103ee07e42f380150dce237c35d86d910ca21ac8ae88430e622c1495a89f51a163424ab88c11041a09ec036420daae23044320820c83d30c4496b415b85f21b940e1815b01ca07a41f543118be61abc18a862706220cbc00a84831e42019c32c833d85a61702197c311062a189c2f9824b0b2e179c4de4311862a07e42f983890c4e1abc07580150ce2096c188824b0f22067c35d86d710ca457403586d5229a033c2f3831b8b0a056e373838922d20624a97815b06330204369945300450c4631386bb0dae21bc3e7886321ea21943e4806b0632179c188948915ce50d4570431995ca5344569431583f207dc00a831506320c6c0e283830d762a0c8a58bd90a7a2f2a18dc1f7062a392218cc06b25aa0c560fb81f92b320052188cad715a2461456243098c4e166c69a808127750a8e9038af484cb32fc5e5928b13e1083e6669477179507e6957820f03f2189c3578381045703ac444420f8be64abc9ee82130ada083c21c81f703f201acaef95dd2bd61ad48ac932b247a48ec31782df2486455c432886b10c60aec1c683a110861cc43e08c211a66198ca2290450156127c23b827b0efa182424484ba842701ac967420fa55e4f740fc856d03ee01ac36a88890a3e4b3caef95dd2bd6569c35a9159265648f491d862f05be2194435886305760e341d088430e621f046108d330962198ca2284b922921da2106c27b14f5081e264955e836f4c640db41f78be6187c2cb85f704964c640fb420185560ec43d941f98be6179c47a41bd9a3e33cc20e8c96833f09bc338416b8ba644cc6bf4165826e46fa09dc463231d04b636e886321ea21ac3988865108605ac0b281bc81f71c3c40d40eb8e26206a071c6e52b25033669a93de8177195490892e281071674558406d8a8229e2035c0fb00d602ec17781f880d703ec03582ef00da0e1ca388309019a343c03686b1019a020c07d806b05de0e1cade8f1b28e2080407185fb00da03ec03589e1019a0e1ca3881eb010656f43588fbf040228f4075865318b64b64314881b0af2137c298846b21420cbc4f98d2681c7146c96c82131a1d020e036838701f61ac4372808300d60bbc4f0947101d6038c1008264810701b41c380fb019a1ac403582ef2b7a2784a3880eb01c608049d5847106124b64ac8847b025a117c22a8082825b102421a83f280db0cf403640e188fe4efa036c06d01f601ac177831901f601ac0cf86cb0bea01b417786b101c204b4100820d09be081c9ef412d8d6201b437380fb00d6067c36582ef01c204b42fc85f528e20c6c3798229041e4a3c097813b0689083e50485170b4e1aac1b0822b1f6504b603586cb05de363c100820d046e137c1a394670326386a070c0fb00d6067c365806d05de1ac41af812d041a0c441a880e12b2104b603586cb0bf23efca38831b0df20c541a7406d80da)))) (q (q (ReplayFast.packedGroup 6 0x114450583e912dd11461aa922f1345111e1aa823d06fd0abe28b83ab055d110e505896f0c6a541a1f4cee52a0d0abe1aa85f9079a4754204808907d2090c15743e98e1a08349c890c0855f4754300835501e217e42f783af046e08f488081cb1f6e10d42bd8583142e0fa43d190ab27c2110c0c98533055e25bc64685551915110e856909f0bd641da157d01520223fdc1b894ce83a30744157922a883f0e24717440f91160a6a206c6bd2a4d101e386835284bf1b9430f9102844754c4985825f0446195212fd4ed2616097c1d144058d9e46ba201c6bd0d7e33ba1fbc0011c0a0a0480743f5933e035449843f385b20dfa1e0c2f507810fa62fc86a5069e0fa21f7c383075656221f5c58b21e2103493243e98d961aa48d7430da73a0c341a043d587fe1744666913d19790c261848cc487971be430a43c183fe26b2114c229021e47ca1ddc22d25790e9e024821687171ad494e426f84de069a1c2c6e52b150dfe0df942a836b0e240da437d87fe30b2110c2f504410d9e020840e86c745743e4820e86c301ac0fc435b88aa178a1a9c2d301bd0d4605f933681bf0e0c1b580de841f1d749a7921e83f307e4688835b06a60d440fc915910c61f0443287c904f20ebc1b089f526b615041078bcb073a4884a1a8faa86c3456443187c121ea21ac39888650f921ad45b7938b288a27d447c8bdb09aa0e74a1a8fab28ed0d6e0fc8b0486a707e4582936b00db01b454241f983f209a416987ff033a0d4c09d826886a709a40fc82d30ffe57a41a8838d04d21b541a9854910ee560c28d41f986c20d4413481c50e2607e41ad436184d21c4c1a8835701e90d7e6bd82530ffd07e615d80f52b32065c8c78ded095e47d40fc81b686b709a43ff838d036e21dc2a4813a86af065c69843538e2634c21a8c5fb06a60d441a1826927ca50ec12682d70ffe07141c19151032a4d2a1a8c26906861b541a885fb06a709a4a1d947e86a317b4a1d86e505ae0e0c2fd87ff22da1a4c3468199261a0674943843109fe146a1a2d36b14ad0d0e2fd8342836f06dc588434384d250ec36a82d90a3a1ffc0ca80f4867f23bc476847684d301ac13443399bd255b441643379f62063c727431b879602ca134c0b304c707ac93492ce83c72194437915d0f921f3c06940eb84b60cba059c0b301d503a62f88082816701ac07480b3259e4a9caef915910de1f3c43287c922ba27c40698bca81d301ac96780e901664a9c9b585452bd6577c4e3889111261ad493a83932aa2098c43b90f90e5e18bc0f140e9a59e0c6c93481ef01d209e4300854504d10cbe315948e84d3577c4e3889111261ad493a83932aa21cbc153826910ee43e4053920f095a4a2218dc0b3254d0c6656e936b14cd0c5612d939a8623029c54940b381664aba184c3ff1925092e62e896681d7013c95c40e981d24b3a059c04f257202cc12580e901d5092e1aa871307562fe2075c0b3283a4b3a059c04f016657a410992b901d34dac20140b3809e03ac07492b900d64b3c93481ef03ea5774af586bb05be163436c915311124b6c432886b10c6147c421885d0e621f0460980b307ba511438f8801288618bcaef40e9809e4ae4075821326d601ac12595dd0d761b648a9886510d641143e487310702254c12d80e928ee577a075c0eb27b9092e12595e900d603ac98886d710ca45741888309009e4ae49ee8f252bbe4c7c249896a8623013c95c80eb00d64f74aef92cf29aa577498f8f2516c6124c4f84309aa0e24e48a689488497092c075850f009e1b542ff40eb81d62222132cb07229a2dc2075c5ed01d5092e035804f2bbe4ae435a824b04c90a76361841e848b1b1432140b980a602e20d2c0a9034908ae3788362840f057c12240eba6221b5c432915d040e11bc87482d9194a0f1c2fd825906d618941c0806b009e03ac0788409053a08ac4b78df905f304b4666429d840e11bc12d93110dae21943e495dd28ee03a2132d0451492454c967424ba5de4b3a115c989144a2c7c7608b92840f17ec027823f00d64ae496794d526d627dc79241fd8d762dea0fcd15910c62054280897716ee34042678cf283cf18bc92b41b7a6d62a420cfc6351db5061e25681e682b73b1488d412d87fe326a072c2ad26ed03862e88d0681af0e0c40d40cd87121e42027c5e7009d03169e695be809f17dc36a80c5009e035c2f980cd0e2a04b41c4879125ad033636a80d70be61b9402780c50e2a572c2f9824b0b2e187c0db40c58bee1b540ad851b01ae070c08d86d5019a03142f9815b030e038413c86530ada3ce41ad8cfd25ba18d40cf905e81c3465407080e50a3503861c4862701c103960e183890f22465498c80e5279a137c2bc8530833f43e410092f6830f013c2f980c502590396072954e82b703342f980c501ae013c035812d0c4e0e240ad8e250d3e166c2cc93e72b9602040118579086249320adc389226e14149c181870102102c1f483e519390386712859b1a6a02049f340c581ae06e403580cd01ae092c06286d50be61d4c2cb861f27464e0c0708501036d03860cf840502b5031606b824b0be6038422f861f0b2e070c0cf913702b60394062415b8712165c30f81fd031103862cb824b0c3e17dc0db40d7809e035c87785f30db2218c87a95df254e4f74a6a938901d1035e2f981f9255e033406b80e10c4e) (ReplayFast.packedGroup 6 0x52c8418027211a0144185835b20fa0ac40aa435b80e209c48988279211e01ec15c920483bb02fc7598eb509f6064c823816307e642241f684370ea207741ad90672262498483e4395817e4e0c842802700b210e477484fb0ea210bc0c990891f7a411c0af83f283ff07947ed805903420784091900d11c202fc050811b0332064ca1e893b208e138c84382af02c607fc185d047210642341b89085009603cc18593a920ce0f5c1f392610842422483e87ed0a5a556c2a6860108f10dc61ec873d0841079602c81a103c2048c80688e1017e0284028811b008606640c9904706e250f449d8085055e421c27180732106010c0af837303ca008c1eb8395084247f48ff82ab1cce41fa1caceb31d6a10e446a8ee907922dfa1b9d08700e641f41588a6d29f62374008800f23fa1e9c3fb842104f22dfc7744371808602fc1ca415586e201cc1b9837100e605541d491c728590e5617780f286eb1254931884e867f5054823433d82c6411a19cc16d11024fd218bc65f22310c1609a9026848b36e484441ff9dd201ac9c141e183362382070c6c5072e18d497d406d80da078436a806b160a07fc070936b10ca524c8ae82299382013a10cc2610411078625c81e10bea343a0f0c1e12925082631783750f9a1f1434088831b910786687806d03e207843de87971bd217bc68441e181c23b4c03641b58d8a18b42c6839d264246243818915105e21f443f85ab0fca1cc48f187e881b317bc2fc91d50ca60cf2036c0d900da344495792d70dce06d4aa389f529d6342c31781e126b61b041c1870d220a524c2c683af0bde47541b682d3080e34241c68339081a0bcc2c981eb0432096c12c944b0535078695781b50e1a0d641f741b580d6343c0f081ff10ca45740708b050eba033c96b92af2a5e06d406541e186c2078206cc0d900da07fc432893f1a1e4abc1c480e11a220e4caa881a106c612e2096c5f1025907fe36e8d0e83c314fca4940d981b201b2086c87b03420d8a06cd2d70b120362070c39517b503664fa81e11a1617bc684859101c24d6c68883690a3e07fc98b85f72926043410487970f3e1e843988f611d620914a218e7b0cca190424e80d90ade02ac19f42098d8221fc6e4839d072e2ea20ffc4390bde0784329836901c2342c6888d09098a16440ff84d70bea524c08683eb0a9212dc5cd85d1090107fe68485f50872524c20483d52866439425b8cc083c303842fa85ef255e0784114826f041207fc0d3426f8c420e24152829f010209ba114c06b255e0aec9db84cd292627d49ad8b051a22342436082df0c6a162c34541e18a920436a4989f526b6344468490f124be21ec441882f0f9e3d842498cc1185a15d477d40e180d61b2c1ae85f501c207ac2f7949313ea2c146888d0905e20b7487e40e18bde4abc0708d1113ea17d4a4983c106ba342431a858b0d7a05641148eb103c2105410c810d0576199442890f52452497c1c68549273a4eda086c3c10c420d743658389054a0964040944b021a11c418b42298c6a18841c4879f0fca21fc42a925f0cca152415d9387284a0204152415988be1022070c9f501c217d4a4940e19a164abc8ca81591a2218bc11485ef1a2216a41ae86530bfa102498b84c5218e4e9425b80e084530d742f785fd262e16a42048d111a12194c878952b0876431a0acc35d00d64abc1c48159031e0c14a7a93370452137a2c9c58d24621a0c3e6458980da4abcaa386e725ad16164b389e501aa2baa2c0c8d7100d0bce6e4887f0e6248c49a682f31229097e357825e8afb0d546ed45798142211a2b8c5b908110fde0358b0a87e70f6c2478e33264a01f21e4c4c722da13221a7c6252ae907e60358aea83ef1adc98e9166824f0fdc09341c183820dac1c182d3033a065c1e79177079107a65cf81f9171d05be0b789c90b2e187c2f392250be60f040f4876d2a5107a60b789c90bee44da0b7c5f702de187c0f4416f8be6179c0b7410f87561c4c1aa8bf907e6159cac281f70df20b64087834e8acf01ac06543f3837e0d543898bf907e60f3c37c8117069f0d546e893e12a860d3a004d1f10011156e1c691d4867318fc19c45418a4a490a29fc20b009d14de1c9955124ea4dac87c88770e5e029c1598635254914ae3f395948913199c24486048a4b07ac0274513957607c452340d38f9e1efc3e280d289ff1b648ac86b7196113d69f18ad889cf26a403044dd8b8612ac80044db80ae01dc25191fe89b30aa48cb44d3831206140609448899f0d8400a44bd9f363e7c2968f7a897301ac58243158d0e0c54a8e44b183424ef214cc1db10bd01160228e8324160a642be44858936121c1cf4483887612f223fd1cf235a139425493d9237511be655812d1911111e92d9012860f0aa418343e992d2262c20e8980878b00bc40f437f854a4112065c0cb0bee032c2fa851a860f51d48cb40cb888e0fa406583ab06fe0d541a08a7103360f141834447888e0fa2236d3b51c31114611b80b286ff0d541bf43e99b4e032a186c01d002e085a157d08709524232065c0cb0a3504f6154813c81970eac28b8355019609541bf40cb86aa0abc28b85f90bde194c1e68447061a08349659391019610d41f4835501e217e42f7845108863bbc4f143e98e1a161c25791d506aa03c41fc8b7f1d9a0fa4799922f14490fa607885f90bde)) (q (ReplayFast.packedGroup 6 0x14eca0a4071a08e00fc232940f098e423403881fe84bb147c88541b18ada06c42c1904e836300fc806803d013605b40d6878523c2064c0d84071807e403401780710952015c2b6803d0162059c2c1904f013645ec43088470f0609e48da81530aa6147c12e847d2b1a41f2147c4e50403064c81341e5833a423401f900d007a063c8278195014e411c0b0852d035a5154a0841b1a04e02bc8dd417f8a5a054a0bbc03f201a00f4402820102c73f6c13c8b7e82bb139418240c58082102a03fcbe900fd0266245840b008e3f6a049c03f201a00f40c88197209e411c0b081ac80ff15b4845803d210a024c03f8f88812742142b6908b007e403401e84570ea210bc844801b00ee126c2438e1d00de413c09a80a910d2409c7ed8053078e057c0d688470f061e242a6877d29ee12fc30086330cbe1964847407f808a4224025c4550ea101169f98093090900fe0258177007e106c842403f80da00fc0228f89018a3f6c0138099007a01fc84585830aee413c846817f211212941ed848f02c6411c0ae81b1100105760609089007e11cc28f815c8363487443c416382c60fca0bfc06d009605dc01f87510a0a079203fc177009600fc0228f8900fe127c24d908d290a4222062c03f0721012e01f80451f12421c0bb804b2116235424e807f210a029401f806d0ada00f45e893eb1fb60f9ca2b90890e86122c327404b82ee421c036803f0b0615dc827908d02fe42140258bd11fb606c409785050a22409c2729137263203142b880b302ba0cf450a41b1807e4fc20bfc06d0b06413c2bb908d007e01147c480a1055e05dc84380570ada00f421e802d00c21ce439f921d08fe1d9481381b1025e0664442908323fe0e644b4417780da00fc28781e480ff00fc036856d007a0e549f98093073d011609f81e4807f01b42b6803d02be00fc7ed817b209e0114842807f211602a40d68785243a4fcc7c4846926f101fe0229085007e3f6c0bd904f02fe01b40af856d007a3acc75a94c71f1200b405081ad0f0a4874030843916e5011601f8fdb02f6413c0bf804302be01b403f83eb02ee15b401e8eb31d6a02840d687850eca48740229067290241fc0edc295235101165bf8eb31d6a0a44147804520fe41f4157947c80ff00fc7ed817b209e057c036856d007a422c05481ad0f0a487403f81db1f1223548d1407f80fe05de0ed8f8880ff00fc7ed817b209e01b42b6803d02be422c05481ad0eca013403f403f80da057c2b6803f210a0f047c483d5209e05dc1c38439083623521c3c099007a2164a2b4177870e411c0bb803f210a01b47598eb508b246a42db840887d711248e085f309910e1e1ea904f07823e2401f908500f201b42b6803d029645ec0c287850de60e1c90e91e128ae10e41f5806d007a15dca9293eb211a04bc1f29027210e02d48dd43eb8b0e482446a43d5837201b21e4c44d0ea10f0601f81db21090dd684782ad20fd00fe01f809f0132422ca638f88807f057c036856d007e531c3c693792116421c21c849d06e900fe01983f902be15b401e8f89117a422c2c1904f035a21843c2921d28ae3ba48ec803f20fd0ecea2b809911750ea67c4803d104d0e5624a83911fb50dce16f95d722990dc61ef84db28b211d431c86010cae423a0edc13f222901fe39f80a1007a0c94833403f84f209f4140907d03b6419a01ec03d209e00fc845811b08c601fa0aac46500ff160c11884ca807f01fc01f83c702a901fe01f803d209e05ec806837100fe3e221b8c03f02360cee2348fd082ab00fc01e904f02aa180c80641559f1200f403f904e807f00f4827811b1d663ad401f90850676409c0c783731f12047c806804b02aa0f942258be925ca449c21884ef0b2a521c061938282ab00fc842833b06e6409c01e904f0316411c0c79083032242340aa8fdb013e12bc84388d509ca0dc484483e708be322c07b8e770c020ecc83e8611211e1bfc2918ca686e700f4827803f0e8e42121b8c48b0aad0cee01e818d209d0bd605f938280ff047c1ad403f9fb6027c08d8495007e10e421d8441210e3e24127806f04aa419c00d907f050201fc8ee874d211e1ed415694fe807f3f6c01f8f89092a00cc01e904f02aa1d547ec873b2436150c427403f9fb60bd400d803f0676419a1adc18d204d0cee24a809f023611a412a907f00fe1d243a791fd0efa1d2c84791dd210e12740eb84bb09c615b428b42f582362b0a0aac49f01c70644846403d82aa409c08d811d201a038c7c4803d158505560c980e31f12046c0aa81e083ff3f6ca1c83c683c311a4806904702c2394c7e890671fb6095483f87fb03bb0664841415581c63e2408d80bf00d65122071c1a10236016409188e1201a02fc0f0908d02aa038c27d893b03261014823883b086e10d48429089089e14b49ae908a81c7055402c81a103c2048c80688e10236077407181e580d603c2071c06b0332057c823908d017e02849c19085005a038c08c939d276e4a1c99a8fdb07e611f484440e380b23ba48429083208e0abc84380bf00a23acc75a84e309e213f41b88fdb00860dcc07194f883bb01640d0819311c1055602c81a103c24234091900d11c202fc050811b0d521a7435381e51fb6009c0ff831d06760bd41779083270642141ca81dd210e0abc0aa830b8326411a0aac027211a02840b183f32112) (q (ReplayFast.packedGroup 6 0x421a0bbc091204e0e5415581dc812302440039089008242141ed803f201a00dc03b803d015e4fd442581771f1206c47ed81cf20fe024c0f241cf8076091c83381cf03ad079600390890556420c0f2856d130505de891873f03fd024e33d866f06e901061229027007e4034025817727ea47843c28093007a099c04581ad0ada010421c84c684cf012c122902702ee00fc80680af008210e40039089094a01dc01e8eb31d6a0f8c8de809b014241fc7ed8f8900762dfc741829505aa29120bbc4e309ca05da122d4f306163e2401f900d000e422482b804a82ef516c8434041848a411c0c9804b007e403401e902700823e2401480a100c21ce48e7847f02ed010622c8041055e322c13395170be61312122c04b000e422401f900d007a02c4296941528223e243bd833323c204d481391bb02ef4fd484384e328b5024e01f900d02be05b45e88fda80ff123c42d404ba11a001c844804b210e015c251809300fe422c46a843b210a0954127907f20ce05dc0ce908282ef001c844807702ee12dc3f98f370f5901fe03f908c812700f401f900d211a024c7c480290142018439c81d9239e001c844804b210e128c02b8077048a409c05781030e4a065c0ce904721060e6c2a94245833642320ebce6320f9024e03f81671fb6024c0d081d7032e411a0ebc041007e052ca368bd082cf00fc806816d048901fe03f940c8127024c03f833b098d024e00390890096421c25183df00fe024c842833b02ce20240eb842300ae01dc84580a912964a2432f85bd0c72196c847433ba10a001c844804b210e128c01f900d007a15b42bb908b0152121c02284bb1f122024406921b0eca3e0c7ed8339a5520f1a0ebc09300fe001c844804b210e128c3f691fd1016059c2b68577211602a424384ba82cf001c8448155098e422a0aac54d221e147c2b540938096421c0039089007e024c806407f88be01fa049c4e309ee504c049902680ff118c8428439000e42240259087094600f484580a9090e11a47c493f3176a1ce43a1921d0b7a46b43e9877d0906197c1b8404b88aa012c279807f1c1a17bc038c4f30a29012e2bb844f099617b4706400782aa001c7ed804b209e00fc806816d00e209120aac04b209e001c7ed803f201a05b4122809b007a113c8fb84e309f6409c91c8338812744949fa4007800e3e248c983c702ce012c01f819722d1001e0aa908b0096413c2ba803d02aa422c003908527e61cfc3b281670096413c054809282cf012c8278155211602a401f900d007a42342b991c3000e421401e87850f0248740b393f31f12075c84384570ea1075e3c08167067600f400390850f0a48749f98f8923fa4234025904f007e075c147815d08fe07860f090268677001c842843908761d4484341558096413c0039085007e403401e8eb300e20fb4227955322661d446e084c9098e179488b850501f6092c03581791e65012e19e908b06760554025908682ab0d6c1c3803d000e42140aa8f8927e61ce48e7839fa376038a1c3c03f201a02bc1ad433b800e421401e81670e724fcc7c48155828605520b3c4e3000e42148d691cf03ae0314843415582aa0cec7ed4155807e001c806818b208e059c1228387028605521cac25520fd00468dd84e50ede1fd44384007807e403401e83951fb6001c1e490870022422c122809f02da413c3a38f8911aa139c39c818d204e11fc0714011872a3f6c00383c908b200421cac45f1b790e460af8bd0867f00fc806818d03260cfc82742cd8e2e01820b1cf890722419c01e865f0cf619bc83f908f01460ab4a4087410f6a480c0b182cc872316e422d8408848b422c04f803f201a00bc01e82451f120e448448e2b1c690e461228f89072a422c01f900d005e00f400383c911aa0e42122c395211600fc806803d008211843a3904f048a122c2ba8868872b422c01f900d005e00f4842884f0e921d8406d803f201a02bc058830b204d0e4624b83b284bb17a428a40c5807e403401e84e309f64f2c81340658b060a44827400788be0f9c271803f201a00f4003839109f6409c9e591230e7e515c0628f88800f001c845801180e20c7c8274007800e0e7c7c44007a10e00fc80684e3007a001c8e38011208e09747e4401189c60f9c8438395013e00f401f900d005e018424e8739235a10840088201007a001c89194632376411c032908c873f0f9c062439587ce12bc21c80c511a90e4621c9485087242341c884391b821d44899851f072a422c26485e508110e56271803f201a00f424f84fb204e46742b984b3072a413c7ed817317a10e5601f900d007a4f2c3b3818b24363e0c8274391a9c61d421c3c03f201a411c0b38f89007a421445e908b067b118c18f4305a04e06c401f900d007a0abc842848f10d215b423284c6855f138c813945b210e503ca0041b1807e40349fa8767243612447c14071a10e3acc75a8071055e3e24232940f0992131c84681b11fb600ec043916d078d0abe0389087007e403401e8059014207fc39c873f0eca0abc0af816d1fb650245e8852f1dd2423423f8200855f0a4423184c6852300f42b681ac83ff00fc02f900c80e3421c0d0803f201a00f482380b102c201c47c48029014207fc3c28783243a46d4030815304ba3ba20ffc1a1210e01c47c480a1007e40348238161007a06b42b684c70872) (ReplayFast.packedGroup 6 0x93c2fd811b1fa23294037801904ea445409c85f90be6083461182d9042e02cc10c8227147e29fc55283f507fe405a113cedd024e035456a42199456267ca6489ce842f4f9428e420d85b2090c1d5820d03950856280806c842337cc6fa86fa82b7056c95b404b9286012c4dc42018b3a174c899861283ff0ad419182330019020e367808283cb01ac58641e1805a4f5a0eece8f1615076e0358b0883af0e241c241d180d60dba0e7c56d00d906d631685910b8e20e43f2884310aa19020d8c0d910890616a908527036905568ac862f265621ac2a190f922d60aac2a2873102aa198a0bccf3308720ffc12589f101aa2bda06cc6e501b1027e04f8e3482cb059428e417780564afa0bac39306290576648815d16b5059e015940509b105762fa8c9902ea05740b7804f0416059a0aec5f30a7e05720bacc99009e07ac0b5cead177d059e2f385f3192e13fc432915d04522f245d28a55058a548c2f38bc482c71494756415d992e2f2453b8cb70bce09846088cb082ab02ac24f8580825f0e341b68d7a8203029c0e840ed8d8a18d41cb936481cf1b64432886b0f521cc4072d0e71b024c9a071c39d04310316371901a81833d844178853105a43d431a92291dca497c8c294230cc902a651182691e65026677081a68127140c0364091812e2c2a045c5852a0e10744b64087a0a23f740b6901080ff013c96c4065825e0bd2030c59d2b35016631782f28097035455e404589ca24aa021c18529ea01fa020cfd109a500fe3578210807b010c060817501d900ee286806c806f0d8c43240218d6e1c8c2e340138042006c10b40118146385c0158100800f001c22a8010800f00ec7c48011006e413c003908900ee00fc806803d0082421402284e30096423425280130882422c27d8583204e132c05780930cf60f8c051907e8027011401f900d00763e240148011007a004c062404b808a13cc0084045808a422c0088435006e413c2c1825d0995011600390890082421401d8f89007a11049f980450e721cec2b687d302aa443c2a5908c808300fc806803b1f1200a4008803d0082422c052804b103a0312025c04b002219ac9b9404b8082422c0088105211e0f940039089085e236c5c1850301320134204804f02d617940738ce6808300ec0b184c8807700ec0088037209e001c01e845702861d1c7e88fe512d500ee0088037209e114c2c1814304620852008c037209e06348438037209e409c01d8011000e422484380410ece15347b2804b211a14b482380370316413a025c0370322413a020d027007e403401e93ca807713940714011807e403481380af000e422484384a3006e413c01e803b21160104842848f1fb6012c774801101c5012e01b9199209d0106813803b0082422a023c57f098d010601b904f08b20c7a01dc007211200dc827848b090e3f6c842804717a246340af9047007e40340578037209e001c844803b0ece46d40a9852d01c500ee01f900d015e421c01b904f007a0e7a01bc041210a00ec02c90270096018401d803702ce3f6c843806511aa04d47e84065800e42241ef921d23fa00dc84580a9007e403401e957900ca4ecc7c4406187ca2322025c0370096422c2b980a9007e403401e8785035a05841854059806e012c8458573015200fc806803d00b247843c291c280b300fc80680af0082421401d804b007a4fd48dd84e323de421a020c03b006e059c7ed804b211615cc05480072112129403b803d090e01147c48fd1008210ec843813504aa093c813907f00a603948478729018a142c3b7877d062e089a020c0a9097620343b283388077012c01b908b0ae6001c844803d0082421c01d9085008a115c7c440418872010401d90848083001c84483df009600dc84585730152129401e8487008a12ec7c4880b00ca47f4abc403b887200dc0b38fdb0096422c2b980a9007a11841d48785072206b201bc007211200fc806803d0082421401b8059007610e4232844f1f12421c0508061243a136a03fcfad010d00ee01f900d0082421401b804b000e422401e803b208e02c40b0852d0116036a01dc041210a001c844803f201a00f47598eb5012215b40bb8fdb00fe02840538f8920fe00ec14a91a90526057203fc07f040105de247886880ff02442b68059007e40340209085006e001c844804b094a01dc01e80af152601fc1f1815f1fb6138c2729087253e10ba048c091098905760bc92008123024402c803f201a01048428037000e422402584a500ee00f47c480a1257d02460209085000e422401e80911fb6123c182813512d502467598eb500763a0c33c408b9f02504202cc0591f12024423284e300ca421c217801b00de008400390891d663ad409a808b208e0c140ca8fdb21060aac15882b920fe52dcaaa908f03b619ca045c0591f12012c232808b000e422401f900d02c214b4a0881d90f020a442634065809600fc14784e502ba078202cc46300b201040328ee90126263a032c04100b2022c01f900d210a00dc02581a1007a018439f876502ee0524263806502be01ac2c24177800e42240c99417067d0246045803f201a01048428037000e422401e8091204e05dc7c481b1039e421c77482cc839f13ec21a81992106174c15c908e836300fc8068041210a00dc00390890096129401e843900c21ce48d68871089e))))) (q (q (q (ReplayFast.packedGroup 6 0x3124616837d096a3b946264345860617d4625430383c2307c1638c45168a1b1436c8865105e30b44d8830318850b1e0f08c1f0bde312c1a28c4306fa0b1c5338835034d0b1e15f8c49068a310c0f08c1f0bde312c5a286bb185a12d472182bb06fa39340f58269189a1b6443190f5002a0b1c2a4826f187d0d160d385ef189615045a24319a86630b20f0c1e10076312a0f0c1e1168a0c0e02781eb00d6490c56e42c790e645920f0c03b1896310c62681e10be231120f0c2bf18922d1435d86d910c643d4435873111a64bd492f92292a46127c05583a100d607849648adc857f17ec60f85f9189617cc62185ed188a0df4792429980d60c64621407d80fa013a142c28317b909b61368a5485070d14565426d80d62f1c6488bc925de2b1a101d2b5165901f60f583a90f562154072936b04f209b412d8283050a0afc16383ab095e01f410183a3053101f60b781eb27460e2c36c886522ba0bf4181868705c605c4017807c875705bc0f583a910aa197c331862b0bce35fc1d585f7040613241d143ab875221549d1838b0db221948ae8ae317664bd45dd407d82de4e8c1c586d910d61e7c18e8661092e01f43a487452446087c2e385e718e623641a4916a84db07ac1d487ab10aa03940b7936b063a501c42f862b0cca198c15f82c7095e0e8c10193a307161b64432915d05fa0c0c171826d050a125c0b8802f00fa1d24911821f0b720eaa136c1eb07521eac42a80e526d6217ca03862b0cc612bc1d18665057e09b21d5c5f702ba4774127823713690e8e18e83ed07ce17dc126824f0f460572136c16f0c0207ac1d4887d063a080c9d1838b0db221948ae8ae305fa0b8c13687a525362eec1d195da8753451c72a439f95ea0e74563439b860247220aac6910d5e3d8a02dc05b02a90e5602d85788723016c29b438780b613721bac05b227d05de02d817686e3016c26a436f80b6573a1adc05b108d0d5e02d8ce081fb016c07e421d80b608721a7c05b22b50a8602d82a08693016c46b433f80b64afa0d2c05b034902e602d80b8867b016c22e433b80b6506a19cc05b22410cce02d91bc8643016c704431f80b645f218bc05b0e590c3e02d8f548617016c73f430580b639c211cc05b0471023602d808c8603016c38d42f780b611da17ac05b0ead0bce02d9288859b016c8ff42b980b62372158c05b06410abe02d87f8852b016c69b429180b645fa0f0c05b230105ae0b581e10bda13fc432915d0f9207e40f880b314e60b541c4834f04b62efc3ae8c55019e0a3e0a58c7882d701ac575816b193507860f585ed03c20a3c43284fe83c317b40f585a900d60a440f08a7326d656ba0f0c6e50cbe09e48b682d50812093411b824f1b2a3b8c78281e1000d0a462f6811b00d616140f5806b09fe219489595b4851f20bc7478c9484ff3f4420c95470a3909f6a468d2080cf189c372806684eb2bac139c3ff15ed099e2bb806c84bb009c9eb42458be633ea119c06b15f508c658e8a9b26d634fa114c06b25a9089e288806c819313c40644219843209fc1408ece84333a1413e8e88842f3b74821827f20d5083637786f707a220ca102d33701e104be1a4830f108104363448704811f023c21840c18d82477a03bc1c50e260d5c412407580b60302039c10d26c1016e02d86dd10ca01ac3e488c3242622a2011c6cf0d62030c410802280b7016c039854511e501ce02d80771129016e03b805b025e01dc0398205111901ce106807300ea36c43e28883271223fc2f78906841b24142fc8906840b151445f412f911e15144684077920e01b403b944d025e1434106412f8e324f0c13b87ea80ef01ac454807300ea226c461924703e217d447d405b80da241c2868511012e04bc1028383038a010444d807700ea5134106869700b61c72106d44d2506239448088fb11d2304c1ff87d6825f04bc102c8930a8a23a2097c50d012e140c47b88a900ee01d448486bf040a23ec12f85f3120224140979234840b01cc03a81f1248e230a0d3c06b15b905e60358af6827318ac2a481a105763b84093c38904de57140d3412594121382085cdfd1be21984700408981e202a4108408785b201b404485f9066e021a044c711037e56e40e540878bf617cc08d821905b2021c127806f003202cc9f7808904e202a40938a8e810f0b64043861d0bda01b42fd866f0216086412c831f0aee35dc89a8615040a1a9429981931259042e08790e90c2a16941174087823617e42fd8217023617e42fd85ed010e04e41068227045217cc16c8179202608cc7b380a300a2046c28e831d034210642c1857b0a3654fc80d901d09c6042c0c584f91fee08c47f8812509f61dc48c187a922ba1f2464889ed178e32d41808af284673d9c05180510236147418e81a10832160c2bd851b2a7e406c80e84e303163fdc7e28231893e3d5c8f08cf904e640420bcc5ed0bf617cc2fc811b1446541c2c292551e661adc36b8865105e05e478f42298dee37cc28e92c327ca0e34511950724aa492c4b74227843217e42f985fb1846046c0438139041a089c2c180a908123972113c11b05ed086608d85f90bf6085a106c5fb042e03c209cc08705b2046c6bb81cb1b2606647be40878bf617e416c811b049e3f4465281391aee072c1c1838d04e602cc10c93ef010e3b3411393c5029629841fa8d888273) (ReplayFast.packedGroup 6 0x1af403940918b1618d472f88191f82550443d887d10fe029c1828575105e1f943ce8f611d621df424994a480fb01f411f8c970122016c0ae953903e20b741708b290d960d74178407d80d608fc64b863501221af402d8abb158e032c56c835900fa48a41c6806d1af656d203ecad910f6210ca76820f00f9032e16293ae812302440b58c910b1601ac35e805b0196325c31a933b114a0e7c56380931cbe485caa082e70182322c43d81f303da217405e84d1105e3d84066c49306e9032e035831d04f2016c1138967051e032c56c409180b603b4066407d8122309a02cc1f900b601f402c8c9a80e70e4c039938880b3016c02c80cc8197016c539806d068a2d6c0f8850311fa204202cc0590196016c2f78a731926037631a852a80b3016460f40cb80da326c3108c9519021be402d86eb0b5e325c06586cb063a18842d480590d5a18bc06e82dd0d060b8c172835d0bde140c32994dd0812431c867864708020ff41848057267e06d442982c10735037637c805b0dd616bc64b862f1902032c2888967063a18842d4805906ba17bc28186531942322c20490c70c8e10041fe830911c643f499f81b503de1dc43ee883910a621ec8a0829d05821994381938901fa08e40b3812881971be402d86eb0b5e325c06e85030a22322c4b38c9b00b2016c5ad80ff068a4ca49c68d9680b3016406580dd8c423252065c0dd00b617bc649816b19221be4065823f192e016c1b680970de2038c5af85131ded038e0b58c9105be54e4539405981a6197c300805b00b217bc2a8405980b60db402c816b1921016602c80cb012e038c55d81851fd2291a071c0e3030b016c37891d5031e376a071c05905ce163404b86f90de209b412886c51936038c77b9321018228d40fa818484db17bc02d425185ce32c40718a7480b30164069423f8bf2016a02cc059193505ae2fa805a80b3016c03e80cb02d6025c1d7805b0bde2d7457886c105be36dc02c855b14e905ae2d4865f0c020ebc02d816b071a4754314416b8d7a0162099c0ab0265037604b8aea8197016c04b8093044e032a069c05b019b17e464b407d8bea324202dcc9900fa01ac02d8c910dba219441780cd01ba2c2a066cc9900fa016c64880cd063649a49b58a730d6a07ac64886dd10d61cc44328843105e325478f8c81285e123464b8fe10c15033664886dd10ca20bc65b846f1e3d016e64c807d00da016c2d4854102b9016e2f98c9700d6229458580cd134e016c57a40cd80d62c2c2f98c97019a1c4c1c181c505450336035853f146a2c2c2f98c9715b20b14ab885e715e101f60368c9900fa08fc0878c99019a1b7443787cf192e01ac069816b15ea2b6427a90f910ee4c144d283b50c56152451a81a105763b840938aec82d7326c64c807d19221b74432936b01a61f248ae825104da29940b59275254603ac2ce825b0c560f2a128c0d107121b7443287c922ba2efc075d551034205ba069cc9900fa033411f806b192e3244069825113de269c4e989c3004249d495180eb13d50946035854515d20c6c64840d3993201f436e886f192201ac13682510a8a0b5451a8a7701a6299216ad36b15d109464cb936b134d033603e8c23019a569a107c10f00d905ae0358c911932225c51a8a7714ea09b453286b50721033664c807d00da033436e886321ea2194035861d192205ac4b381c314e60e2416a8251193632445df87c922ba20bc107816f01a1083e13a8ad909ea0c542d5416f8726083a066c6dd10ca01ac64887e715d501f664c806b019a0f0403e85f3192d01f636e886b0e6221943d4807d009e07ac072816e8783033418e85a902ba3264035853f146905be0b78ad8819b17cc64c8c97019a2d6c35d83c1009e07ac07343c9a30a0afa1e0cc9900d62d6c02781eb0416490c51a40cd993201ac5ad80cd10ca45741e0804f03d64ad457743c196b6013c0f592b515b22ba412f95b2819b32648798b5a80cf1c4c06695cb0ffe21d403343b38d820e741b18c2a852b139414a43ab813a0a0416543a983e241ca1d1d22d0b0d080e5718202874307ac13742179dba085c7eb8fde871702bc19941cb849a072a1bec61f25f907061b08cfa81bf070406f41cb8492072a1b8c1cd05610afe93d8e3f095a0e5c16f87cf0f7e1cd41da83b7256a0d5c89c428f86da021a0f0c1e1188a179c068d2a700da310c616834518961b74435873110ca210c15f81e1188a31240688c3d0d7201ac1478c4725b650bc096428f989a2b740d38389057e31241a28c4b0dba21ac39888650f9245740f08c4517523ab43ae81eb019e254c12d828f18a90346621806b057e3124616834518961b7443190f510d61cc443287d50f92457441781a704f2234c56e8c3f0a0a40945c18501189a2ea44af814b08d6307c3238ead0eba03441b88c551db612d41fd8f5b09310d160f085ef1889069e0f08c450bde0d146218a6718964dac0d3434583c2179c622431984b64a52163c0ab093e0ae20f0c1e1058e312a0f0c1e10bea310a163c1e11886149436e886522ba01ac56e8ae31751078662681e1057e31240108c4b058e00ec60f43058d7a18d42c587970f3e37a426c85c6804318d42c5831d0dba0084a9192c721f221ac26c879f0e62488c75892f5093a02ac18242c78b160afc6248635063107861638c45068a310c0f08c1f057e)) (q (ReplayFast.packedGroup 6 0x1ed43f98eb7164a1ab43588b0d10660c7419a8e0f02420b3c083897902061ae405b9160818301641d7836b012a018c3a087b51c22248c76540958d5e1ac40128029005a37ac75d832701e5003635880f1031a05ec6d9800d1b9d02363588dbf022e37aa024c089035e0154a58804d015a0524024808d004e018c9eb8df70e863b0c04a877d0df9009e01480270056379c3018dba811b52d43588b0d0d5e0232024c24d009102460138e27208101263588b0d011206bc02a94b1009a02b40a4825903d6001c15480490236379439c91b7296a490c10f86dd22be074a024c6b1161a1abc37b86ef0dea01241088029296a4f5c046cd2d25de345a024c6af0d62012407980f1061a05ec13c825d1b9501560b580911b3602b40a48d8b055201540d78da501560134060849f09260232060c16b296a34b46ca8091009a01640a4916b08aa0934060416b835e36940268059015a17c4330865b1b59058602681b08123013422f8058809b1abc21c804d292a0134a4f81af009a369421d8d9f0d5e1ab421c85ff0ba636b425085bd015a02ac0a48d8b0672361a026c439015a05240d780890d5e1ab435894b1009a3b0c0488f2f087a3cec2ff85bd1e1a09340668ea11c5252a429491b71bae1ce4192811b023e04840b08dfc822f05ec078404d887205243578441009a102475d404d887e110408b824d1e0a01347834117815a0aa42208439029206bc04486af0d5a09642ff816b022e3a541f28823020a03349728dbb1d4e382c6f384a1143d05ae2de82a9087e110404494b1087252a48c8949922f2174c0668f351c3e128418740ad829206bc04486af0d5a3bd46c88eaf296205ac39c91b7015a10e4220843f1dd63bb402681050bfe3a24a55944e815b06bc0448ef51b2252c40b5873b24361ce40a48eaf00b206140d6815f1dc605040da8e8900560224358845f08aa3bac776884f07b2371c18580ad266906d6044824d1dc506b60c286b101e202240a08ee2830b06bc0448ef51b22052475794b1030a1abc37b86ad0dea1ac46f881ad036a06c47998a23126e4dac771824d06fd06d60448dc702d61cec90d86af02be476c45e809f04f23bac77883e70aba10441388218835b02240d78ef51b22052475794b100b206b40d8c0bd00b106b60448df1030a1ab43588979035a282c4b795230be2541a0d6c0891be205ac39f87650e7207648e781b11c2a09ac77381ad28c64fd472081731cc106b6044815f0d5a25e477184e30d7214642b681ad1cc249fc0b983bf0af625947208ef90aaa51820d8c193031a51aa0c2c16b0e76486c39c8051011206146f8811f1c2a066477382b50692066c77c41858236022435786b1250e03c40af81851b8e213c7a48eea830b046c35880f101124cd40bd80bf1cc2048470a416b81121abc35887551dd605ac0318de50052046c6f892871e9105ae04487551dd602463578090829306bc0a4815682c303c40bd8e7482af09047864149848208dc04481af01c652c40a4815682bb180432b41578d5e1ab42ff843901123b8c7468b490e861df4036856d0982053632d8f148293038c0d785db0be209040884117a9663a82088c07500b103f604482191b8e36ec13d8dc281db3cfc21e84091e61038e1208d9481b31ab42c1911e81a71ab428e851b0aee4742066c6ad026e200a065c3131a4d03066cd8d9f1b0e1ff46c5409188721022044c0d301121abc20482531e0a022402c809123b2094c2208f0c8123094c78382530112016421f8f0d1cb2022605e809104a60222048c0cd08721ab412985f1047a09541248e65000e365474680a1039a00ac5a48739236e0244060897881233654732815f01220aec37b86ef0dea43bc071821101960362071ce6502be0aec37b80cf0306064c06cce190ac2003439740d384a609546ca40cd8d6203c437b86ef0dea03341298210819b1abc35686b10151032e37b86b103260d42060cd951cca1bdc37786f50d6202940918193042202fc102408987aa022205ec50f00d902960608e18812308f405e85f100b2095406680910196046c1b585050996029478640cb817a17c412a80910dee1bbc065856d037e09241298e8d1b2a02241e78e6502be066423640cb8d5a1472044c6af0dee1bbc35686f50d620222048c0bd0bda0242052c2490b7a36540038e8d014a10fc1928f070e72174c8db8ff91e29024604880bd033a06640ca818f0492094c2f8825501961ab4358851d1c323a346ca8e651c8a15b4090802b01424ed44bc8937102605848ab40cb80b21abc28284cb022205248e88f0d085a365422092e51e09024606980cb012220ca069c0cb10e63c02065c117017a1a5406540cd8bda02f2065c253077502f605e86af0d5a08542ff40c19b2a048473240bd84aa094c3578d950cf617ec786805908825282048c50500d901f66c58d9f0b8636b203acf0d087e3c1a02dc6bf073a29f202cc26d1926326c03a80cb00fa016402d806b146a17e40b58c97192206c456c84f5012101d6065807500d62b1a03ac16b00b632442fc858b073a01f435e8c970c6a1ccc90b91d72a82030443d80550436548403a83dd017a00e406640cb81a601f453986350cbe16f402c805b0d5a032cad3838903ae1bec32981571e2e0d7402d80d90299032e02d870b13d2016c386870b0de62f0c60e80738c6a) (q (ReplayFast.packedGroup 6 0x4840a093cb1bf101e635681372a5a138c2af86ff03323c6203ac05500b200f40158011000a1abc03a8e2d019a03b203ac0d91cf204840448ef90cde3d6415680a300b25264798802d087a0cfc79f84a71e96018e2f68dc080ab004402a8004807b0044002803d00ab130c036403d807a00ac00880050d5e01642048f05087a3c1c27d85ed12b100f601e801123a2113c0158055005a001478880890d5a3b8c3378f15055a12b4031811b29b20292031c0891dc6028c19f4055807a00448e8844f294500f67888e190022001401e84e5009a0224357868d0d2a1bdc3568f07089e516c4ac87510a2a3c14a37873706ca00542128346807b0014008802b007a013408d86ad0a2a113c22c8f07179e3c12026c6ad2a5900f604486f70d5a00f439b952c807b1abc261840900b21a3434a86ad1e0a10f41b28f0712b21d44212946f068e0052015cda9005635f400880050d5a0154a96811b007a10e422784591b3e366c27284a910e21fc489193cb29b635e201ecd7d0d5a14540268d9f09ca00f46ca404d8d5a1abc2048d9b06ca01642578415009901560158011095e1abc35691d1082a113c02c84091b360d94026c6dd0f721112024c4ad054100ae6d48011000a1ab46ca802b2a5a138c27d803d08c6147201ecd9f0952015c0448d91000a1abc26185830812360c6cd83d90cde36b415091fd084e090403e402b826e3652008c03d005600446be84fb1b3e369400280491b3610ec00640498d5e056201ec02b0022001404486ef0dea19fc01e8049001a1bbc35684390a3a06342c340498112001437786f50cfe0044015803d0a1213ec09b8110807b1a343498e290376474402c81050882387a015c0050bf6004400280890dde1bd433f86ad0e5200ac6be851b022a1452015c0590dde1ab428d85150b0e04c4714843f1c45004600280890dde1bd433f86ad0bf601640088729007a01d428d86ef0d5a00aa01ec011000a17ec37786ad1b2a146c015c515028a161a013cf2b1e5e10fc6cd4011800a17b42fd80f923a237040138011000a197c0448ef51b22177477840118dea022400285fb0bda03e48e88dc10dde19fc01391dd0036007c271805900a6197c0158da51b5236840088487007a0aa40718d8a807b127c0e7831680571ac42208f531e8e12940ab8ec3063e046c08f80f31bf9009e04480050bf61bbc37a867f01f247448ee801b003e04142718f2f1b363bac798849f004e0c7c75d82411e09009e358811b023e03cc6fc4011811252c40558d90801b17ec02c4005809a016405e8049000a06bc02a804d00b202b40a486af0d5a1ac40068011005209342f880271d8639d4750812302ce0c740e880a900da0ebc0af856d0365009e04494b10052018c3a087b50cc200ac33086af0d5a1ac40918979126e009c4c48f29171243e2013c6ad12f21ac449b936b07a643e44bd4011809209340068049000a02240d780552962013402c80ad02921ac42f880111cb602547408deb00c603c439c873b02be076490d82251b7e4cd401e80bf1c76383ca30853b2769004604486b1002203c432d810a8023004433080892962009c32d8ea6804f057c04486ad1692059c39f831d0eca074410683af0332009c8e5802b8cb639f2013c65b1c61004604486ad0d623b0c73a8dfd1d4203c4015816702be0c740e8820d075e06640d58e28801b012402a804d015a05240d786ad0d62003476180271bfa03c4008815f02f63a843c78dd6804f02b40d78149001a3b0c0248055009a1abc35686b1049a3a840b3831d03a2027c0544011811252c435786b101e204bc0af817b04f202446eb400d809a01642f880ad000a19840248089035e0154a588051009a0524356824d004e018c39c91b7001a3b2c75382a902ce0c740e883bf1e4e0d241d28f59033638c2006c0892962018c39d921b0e720764358800d1d0200440468deb044a057c07840119d0201e40af82251b7e05cc71d80b100f63aac0ae801080f72f040c88ebf02fe3b1a03cc6af0d5a1ac47998a2303ee541a006c0892962018c3a087b50e72014435786ad0d620aa4006807900f636ec6f380b71e66288c9639506816f46dc0ec815f02e638dc05880b71d0a2f040c88e9d1ce63a8a05bc6ad0caa054418e8e91077e074203dc2a9011252c43568167063a07441d782cb04f201ec04fc1c500d901ee35786ad0d6202a40d440798552018c3a087b50e76486c356807902ce0eac18e83af03a101e66f3817100f201ec04f80b701f90036031873b24361ce48db80890d5a1ac4078815f001a1e3c03d8219013e02de5e08e9c801b1ac4078817b0d5a36ec0e68167063a07441df800c809306bc056804d000a01642f88f0d0cc20532002c1af00aa0134056814900920014003808928063c3402882a91cca069478881e107620674780400580921ab43588b0d011206bc02a94b1009a02b40a486af0dee1bbc05b82a901820ebc1aa836b07a20b440f4838d0f620b7c90e92231692018c0028029005a529c94286c50f6e1f0419691c51cae378c73592870821030605681af0292013402a8049016e0584419831d02ce0304083810303c1041e1268e5682071ac4586831d02ce0aa402886af034a0ec4a5a887724d23582060c24d1d4102de04494b11d86396c06080b7005202540a08dea816f018c39c8741239e) (ReplayFast.packedGroup 6 0xb4002806b15be2c2c51c8051858a4cac682404d809a01ac58e404da5b20bec118852525b21b74432915d15c62fda002c06b000a2c740168c5925b2180436e886517ee457417082fd00623412002c04d005a034496c800500a24dac682860100a607bc02a889d14b2456443787cf10c643d493a95511ef249bc95182b3014e12b49154055a5b23414028915910ca1f248ae8027071203ac5ec4051a5b234148ac886f0f9e21943e4805100d600b40138adf00aa0e24310805b157e5224566405b800a341402a862100d600b456f92d900422b3458c83930b3a08b4367820121f50156016806b15be4b648ac886f0f9e28e4162926f15990016682804d00d62c5c0168c530c024b645f98393000a49d2029d2d9009a49a436e886522ba2b8c5f9405183d6013403592d9160649a467d404d805a30fc680807f03d64b640268d050d6a039c96c853f1d5a2962026c53f00d628e436e886510d61ea4398852501c900de0168adf15c62eb2016c02d009a4b9c02882d3005a01345f9806b162e4b646828027070607143ff838d006e4562028c02d009a2fcc0358b1725b234140138383152a014c69d81c500a201340168055021e2e0202ac027038a00b40268bf300d62c5c96c8d050d6a0e0c1ce83631a89014e016804d25d900ae8ac88650f923ae4015947680a3014469e404da5b2009c1b08355079a01b2016c027005a012612f806c805b013496c80270a7e16a40358d05070601242f981c5163a2a6c6a1802d00a3456443287c924e64d3ca48404d80da4b64682802700d60e0c38981c5240e2c2c0b18bf480934b64682804f03d608cc7568bcc808f1b041ce955700b649043818187065900f6315863504f900c643787cf10ca1f249de926f29be4e6a016cbf30be62fda015c62b00c1009e65f85451401008e00186e50eee466ca0e82ef0b3a1b3c48e8023069a1aac9ef8619025604941439392802301ac13480b303d6490c4d740058d6a43e49398ead0e5e18f401a827b03f5000e002800301121bbc37a8011004e19fc233824f04ae04d402682431e2a001c27d802d0b863c1a013c01100061abc35680270bfe095c121824f0b7a04d40164011805600c4002800301121bbc37a84690022099c33f4011800a000c34686ad002100ae01880050006022435786910d1a1a5437b86ad0dea115c0159209290a13cc02c86130a36051c39b8243068e00540778f048063000c01e86af0d5a119c02385ff0062013404791d08063000c1278257009200c47464049827e000a018c003028600f400184670062526408d825700a2057c02480050dee1bbc37a8f151c323c4478282111cca014c2568039015e0a843b080da80a30f1c00140318d5e00f400184670d5a011c2ff865f0486095c02480311b9501260448ee2806300140448031055a52ac7654031850200c44d585451c25011e2de8003007a093c23380050112095c121802d00d23a3478a8f111dc6001c88e84ad06ae399201ec0050006022435786ef0d5a1bd433f84690bfe095c121824f0b7a00140448e8d1e2a3c447868ee3000e0ab425680ab06e100b600180891fa23a3477180070a52372a008c24302a90016002825700050016036802701123b8c0088f0d0156001400186af0d5a17fc121824f0b7a174c0038e8d1e0e0aa40e6849d0561009e23480028023000c23284c9000b19bc00186ef08d2001478385d32a92383400d8e1d0b0d0016001846900b23c34357843b2a2e3c12001c0030bf60012001c0271b2a009c00886ad0006367c02c94991b3610ec6d285770a2a13dc6be80050cde36b425580891b220ab428e811b09c603640a08d83071635e2013c02700070044356800309e615dc28a402b8d5a01c2001c011000a022437786f5000619fa013c0590022009c220843d04ce3cea013c0590d5e1024008800501121ab40138eeb1e56011c2bb866f1cd6145428e8f3509c613dc08d82ad0956387c1998f05015e05046fc401180aa1abc2048011007a015406c807500b200ac00280890d6201e421e8049005a39bc73080cd014619bc7038e7d055a12b41268e5702ee046c08f9219250e378a016c02d00b210f435786ad01de017c2b6865f0d6219bc02880630236048c12680b302be519403e80cd24324a1c6ee407d9c46066478e40638d5e016421e80631c4604dc03dc24b12e10146337802d00b210f402f80a10ada014407c812100c63d0c06982ad095a05040bb83951bf63a640af816d1b9a374a031c02d00f612b425280631e9d01ee1a7807b055a0904765407b81420cfa02fc0a101123bb433780cd1dfa38542568121067e0224a5582411d5d012602a802b000a004401e807501b21a34356869302ca145428e80cd09c6046c0a0804900a202247308e071bc6028c33793cb1cfa478415684ad0599012601e80550d5a14740a0811b00560014008807500f200b404480a1009237c43378e01055a12b419f404980ea0154356851d02361454271803d0d261a340b280cd0056001400880510112017c39c921d239e4f2c70a866f009238c203cc4c70ada01e403d84ad094a3cd47968dc10ca24a6203dc0d91cd615b403c807b0cde3cd203dc0cd1c3e04840448eeb01460ab40bb824d1d2901e606c8e6b01123bac05180511e5619bc2548f3505420ab48f082f70f0e01e470f80d309ca)))) (q (q (ReplayFast.packedGroup 6 0x24021918e812b18bc1da92fb0fba1f8434088430e621222048c5cf0bb20132047cf330096541c99d9044811b210c417858d03ce3c7a001c00303ad0226001953e80ff000c1c2407d8006289a03cc00301f501d6001916c80e3000c1e1406980064e9a031c0031e05018600180c280bf000c790405b80060a5a02ac0031309014600186fa809b000c3554049840e271a013caa9155e2a8c0108ab280230154026802700d6004402c805b03d601440f5936d03d61b74435873100be21b49489243009601245ba405fa4862dea02dc02700d62c3436e886b0e62004402c8b1115ee067c2f38b0880ab0134008820b009a07ac013806b00aa078436e886b0e6221943d48015009a07ac00880e515221b7443287a910d61cc400a804d03d60044072886321ea01ac5249243230a179c51d4055961a01469218b76809b013c0084037a2b207f436c40278be60042004c0030e26440c1c18d7b01ae06740ca8005261a4de4004401180d60164008805122b2218c87a88650f9220bc013802d002a00dc0268b610c423c2c0ba8b2c806f1b5402c8011006e01448ac88630f8221948ae8409004e0744016806d0ada09a40af839700a609cc1d690b480a70e5c35a92b5229a07d46cb872f062231d2028c011004e00b413480150dba219443787c90f9e2dec588936b24d22a440f58621071252245f34037805a01640088027023600dc067805300aa0144026405580da15b4134815f22b2218c43790f50f9e01348a1915721ee0e5c93d82ad146e229c1db84ad05860d6a029c027002a004402c802d006e09e4067860100a61ad48ac886510c620bc8ae87c90f8201548a682731e4a54f45654055957a2d8417f86871e15014e5bd80518d761b64432915d229a2c4201bc00300da09a40e18015006e075c8b490690296020402886bb0db221943e49573000609a403680150dca45b45f386bb0db2218c87a886f21ee49ec02985490c560262029d2d507923ce2028c26907122af45bd915910ca45743e4816f165900de01b804d957a2dec9778a48806f005430086bb0db22194431886f105e1f243e087cf006e0ffc7928f0b0b621a1c4398285076a0caca7790ea806f1aec36c886515ee1f9c53c402d804e0782008c027005a01ac01b801116e100de621815f023600dc4558ac1163e0e5c8798e3d10ee43e4432886310de152425687c921ea1f3c8a180a7055a0d6c975854f1626001407b957d159d00de08d803710c621bc87a87c116e2346c8ab9243006a0b7c35d94450f9e4a348b8839710ee3a4c15f9143227212b415685bf0436029c16680b9225900b6013802d008f01ac583402d806e218c3e0886522ba346c0168279008e2dc4ae681e0808f00dc43787cf10c61f0487a8947110e579c4b18e3f07924c4c8a182a906dd00b668d8971006e21bc3e788630f8221948ae81a716e2365c77d811d2299009e04b8027005a0d8468d836112e207041b0803710ca4574026815f10c61f0487a87c90a3e01b42b68b7105be011c5ee404d9e66099201bd15929c100b636a802d00da50ec389850501be13241d1402d804e0d8405981eb24862dc2013c09706c22c1a007c7a300b1001600280270bde3414007802d000a17e4680402d99fa01642c58635286632fa013c5fd0009003e00285f519f500166828005005a4b6400780150c02009c2f9805322b1009e001800525b200b400780150c3a1b9435a802700da45b4692803714d2227452c8a39072217b454b4037806e009c00292d9005a003c00a86e50c3a01b4692804d157e0b9c56f86010cbe17b458c916700624b1a026d36b25b100de96c802d001e0054002802700da1b9430e8d2516624aec566400fa5b2003c01b92ef045100de1228004801f01ac013800f07122f6458192d90dba21943e4915d006e009a007ca59005a29a496c95510dba21bc3e7926f014e2274002865f25460ab400786450521003e96c86dd10de1f3c43190f510d61e7c43287c9063a1ad4002865f005a009c0af804d00aa29a444e8a592aa249bc9518f79055a029c256805105e648ac8da800f03aa054c9ea4055a5b21b74013800500aa17cc029861d0dca01b49778d2525a9015602692d90dba21bc3e7886321ea21ac3cf88650f92457418e86b5000a197c016802702be315c5fa8a9924de4a8c7bc82bd058612b40358051161609ec571405390ca4574002865f005a314c0358bf3162e2b8c1708030809b000c0138005009a52fc8b6806c809b01340358b0280a30e4c9cd83790d0e0bb417581530efe471c3bc82af05ea193402b85c8809b009c1c492d90dba21943e4915d006f00b40758c3e800b4b6401b853f009a00140358b16800b4b6468286b5009a1b74435873110ca210c002806b163a50bc57c4005809a00141fb404d9e72001467f802d25b234140268bad26560b2467d803725b2341499586b50dba218c87a886b0e624c6c97f849f04f22194421926903de50bca8288eb1d0d013696c8d050d6a00b401380370712001436e886b0e62219442187c922ba03ac6298c57285e30c201bd2d9005a00140268053006e01445348a991a0a18bc9518a5880a34b64016936b18a6014469e403780aa3414002804d25b21b74432915d00a62b8c5fa932b25b21b74432915d00a62b8c17d804d14b20b1401b40558a4a4b62029c04d25b2) (q (ReplayFast.packedGroup 6 0xae036800d17ba346c35a802716e20e748b1915910ca1f249208169140a0e0c0e28362804f084c0358b1100da01ac015853f146e009c5868031161618bc99590f905760b141c687ff03c100c60358027161a00ac29f8a3704be069c16295230bce076a015c06b001a2c1a013c00d0be6011a011c00d1a3603445838a0503c62f72010c07715c50036011800d04d2009c267806d0dca01d4300836104f200849bd8b6519d223c461b86d9072e2194431886f21f221dc3e487c10f9e12b45e993fd277a43ac080926e8043008c006836100422d0c61d8027099e18845d39435005630d2010c023001a09a401384cf0c420e24300827900422da435d86d910ca218c437882f0f921f043e78bd52a7a56aca444021a2b221bc3e788630f8243d443287c9004600341348027099e0d8427495db10ee18ac2a48ee100422cac9de926f03420aec09392e0804300341b0802309d249ac35a8027099e180413c83c92a7a0082011c023001a0d84439800d06c20c0c1348027099e01b43728075006e2194431886f0f9243d43e7853d076a001415d803116f600fc696403184d2009c26786210d6a05d47bc90ff0a920e82011c00d04d201b40af856d06c20c0c5968be70d761b64432886322ba1f040298042804301ac564400d801a1b74435873110ca210c0138279006233244738ccd17960084663932b247a4c6c3179505054e4a8c19d4021804218ac02a4021806200346648ccd004233140138bcb0dba21943e48ee1291e096c011885702f1008e0138621006200346648bcb199a008466286dd10ca45741c6839303c2027c059802303d601f202ac027006200346648bcb199a239c36e886321ea21ac3988279254643e4894866325ee0aac19d4031804e09a400686dd10de1f3c43190f510d61cc443288430f9209e403580890a7a0014036802d03c2023493481eb00aa07bc01888c117ce02645f08079004e188411686cf0dba21ac39882bb0cca54bc31580e880631b74432915d0f92218c87a886f0f9e0034134806b004e01b401681e1011a49a402a81eb071214f400286e7011221ac398875d01d6033c051862112a601e4018828b0311028e36e8865105e34a40968f1e811b009c13486dd10ca0034036802d03c214f4002806b10de1f3c43190f510d61cc45868b111596023493792a31ef24ef409c8b0a811309a40138089013f00b40364089804e09a41c486dd10ca1f248ae81e101122f7c69180eb03b50226134806b004e1b74432800d00da14f4002886f0f9e218c87a886b0e621f244178f251bd2124c0f58055004239ec3348d29057601e62b2826e80ab2c345f180771a59003603586dd10ca20bc02a81eb1d1e003401387c922ba01b438781e100f20e2400193a103ba03ac5f0407984c6015600686dd10ca015400281e100d6009c05983890f92457429e8af7199a03ac5e54055804e02cc1c4862500f201b2006c055001901f657b8ae3179501560138381087202240f5807d00d61b74432882f00aa0772044c2d70702189405982a506aa50ec016827e80ab20bc7478913082500c60d082bb00aa0ee40f04027804e0d0c018402781122a3404480a3013e2acc0138a5e813f022436e886b0e62027c331862f1521027e04480a91522009e04f803106c21b74432915d15c607d4044875d01460d543e4882f10c60c742d486b5014a02b40538026815b1ad436e88651086218c2c6862f247a4ffc9b885490a42133423580ab8a620012054c0a30062022436e8865108620bc1d78a6314be3a3ca8294cd2655029e11680070176315442b80b10679028e018820f06c1027e018836106aa01ac0448a41004228ec11680071466027c1078b0a813f0d8436e886b0e622194421831d075e4c6ca8281332655022601883610dba219442187c9105e01b43f38089013e01ac1aa810f1616077478f862f0c6218b40f981ed115a2c84116800715ae3fe464382610f2a12341ed854d060211cc176814f06f5027e36e88650fce0792044c6dd10ca1f9c0f2803100d60d8436e886b0e62199433180ab10ca1f9c0368843105e0ebc0878b0b03ba46c481f4031813e4dac0188088813f028c0188089013e01ac0db40a58b1e20c49ff409f84d21b7443287c910c643d443787cf24d201dc52b4099a65648f498d95050592127c743407782be0e4caa8927324ea487c7bc926f014e02c48d9877f0f4e1ed470b94310bc100c604f8a57013e01b40f0803100ee2a42018d2670dba027c03581e1105e130c02c809913ee3c7c018409fa4ce01b43f3809e8063457432f82e115c600c454840a38b520a6204fc06b0133026456d8ac915fe027c13a8f250bda2c2204ccb1103c246e404c8a36813f130c03bc39300ed026632f86dd10ca218c41790f50506229c1c98f7924de4a8c03b84ad05860af426182b900b21de44d8937d0c99022636e886f0f9e01ac5868b1103c20a0caf78a3680ef2694958887680cf148c002403f807e10a401f86bb0db2218c43790f50792010e0358aca807f1aec5f3838f00d64c5436c8c75152221940d0838906c62c42016c02d007e026402185f300ee3f440338419077a1a82016d5bb0706010c0e282d30ffe0db4389857d00d60ebc04c802d081201041b286e9011208ac02f409985a61ffc0ce813a80871c4c1a940098386143c6bd819d032a) (ReplayFast.packedGroup 6 0xf402092df004600fc0f08b152bb90106011806b0d7e078455e8937072e03fc0d180df1df615643ef87db0ee61f0c36390f502520cb419480bd24f6017417482b7056100fe1098023001201ac036851101e2151401e84e303c217bc1ae85f90bfa332403692df034603547ff85830cb610d480d844704aa008201ec54500da32f401bc5030011002e005807e806b20ec4ac90170182406a018d07320e2032c7c2402b8bfa0022013c5f50011008e03680090a220102010cf670186406200ac5ef001100362fc800980fa00341c1806d00be0024013400d80fa00ac03580230062008403a8035007e000c38a862100860e24023804f002a00341c9853d00e60264029803d10f6141401b403d8726010c02987dd10f600f2029c38903720d8a01ec59d07261884372926f277a0aec0d08037083e02cc0578081015602e403440378112020c35f8ed0806b00d405180150c5e023c0234035809e008c00a80430042011c018805505c20e24313809505760c641044023809e00541628071004257bc70187e103e21cc402980a2802b01d400a400d80e2057c03a80230042019c00a802b03c200dc360806d0ada02341c4809f014a0aec164803504b600f401f800d076606849b04035a736453c3e587c9006a1f0c3ee8d9715264ef201ec621053e00f46a040a5a0da232c07092f3007e096c1978098811b00c4162884d0119027e360838904f21d747fe87b7034243d43e0872107664e24a9e408d814603840524075811a00c403a807c811b01ac02185f3014602340f89039004102362fd85f3011901d6023806d0a7a02b403a408f8b1a023c331926510a6123481d408f892655da03cc02d097a030c86690490a5a432203bc079202d017e1b5802680af430c7ce80cb2195014e2f381df0131004605780b7002100b606890d0804f014c01387ff032a00b2013c041004e01f40cb802c804f009c02080d6804f0b6438990c10be2009a029c04100f9009e02b804101320b64035805f004e097c087809f022603c412990e9000e17dc88390190b86196c80f402785b2010403b8099004e214c16c82bb0082029a013c041007e164416982d9011e0aec421860700a6009c39880a6804f010416c82bb004e1f9442a80a78cca0052013c87f0082017c8ae875d05a60b641d78e5f004e029c00a40278082009a053c84322ba4534111408f808201c6035804280af0104169806b0132017c02180a30062162c66f40418bea17e4286836d00d6015c0e28383008248346bd8419045601c2043c0cb20b2469481740799ece032c80c40578a0614342f7836d00d6017c38983af01e201e480b8087018a15dc2c18435203a376c80c84a900ae032c7b3920104aa093c12180012026402c09e8006810f033421a901880f31434204405f81b201ac071808f038e01e41b680e70096029c2f9808700be3ccc49b904501b6056a053c0d900d6023c0e3807901ce012c4b780a700930e7402440a781b201ac04781c700f217bca8380e3141625bc22186bd0e0621ec43e882f0fca3b542fa8f330b163d840668eb0811f01ac06c80e50bde140c288950712de039c0258049011e0e7449b80a71f761ccc43e87c32a8a2c02047c0d901ca1444389836d1bb617bc073806b0bea023a073c5110a06159a072c0d900f9038e03580d90a1a143c03c40df821a3a6a06dc2750496025c06a89f081b3033c0e28383030606541af40d7838a01f2069d031023a416a068d0d30a5a412a02cc41700b1033621d8058819710f402c40c3887e0162060c44100b1017602e8058817b107402c40058a6a001205dc539000902e623d8004816f15a400240b38ac60012057c4d7000902b63738004815312a414a402d805a03d2053c06b051d027e2cb837c810f01ac043405f8bf2017a041c22d0be2020a04bc3ff00b1008e17082df0045017e03685fb0be618940468409012e3ec402f82570dd1025e2f985fb08120234036802d012e06fc19b81992bd2095c04f807901e2467c7b540a58bce0262006c00d0195028e0068d18807b003401e409f801a25e204cc00d1a41023600683648113003467a407d801a4aaa03cc00d144501de0068c5a80cf00349a94055801a2c8a029c00d2761013e0068c4a808f00346654043801a2c3a01fc00d1a4d00de0068b7880630034547402b801a34ba013c00d14c1008e0068b3c804300345f24015801a34aa008c53300090036006853f002100360068d1b002a0044013800d03c200841c48bdd242a1b74432886f06c61f3c2584021802a01ac01186dc802b01b4008800d005a4ae2008c06d004201ac00886dd10ca457429293a08023009c0108011002a0784087804f03d6497410140118042179c00a81e1004217cc1b490f9071a00ac02785f70396071c008402b804217cc1b4916b0a9243e41c68653002a07841aa8d7b08a237449ce8193209a14cc0334015804217cc01580210bce0da49518be321f20e648b5915910d61cc43cf886510860ebc00a831d0d6a4c9c723866311322a2454582c70b2254c433e8606805700842f98021009e07ac01386b51d5a295c0738be28043003495c86dd10de1f3c43190f510ca1f248ae800d0056310c0138d1b00d60084142402b801a346c543802717ba0b84036802b0dba043c1aa927310ca34543e4949127a205a41c68d7b1409))) (q (ReplayFast.packedGroup 6 0x54ac41c883f0fca15542ac882f0f9e21547b091410582025c3ac82f2800301b40138015006e00fc0008011000645d401a840900ed000e03680010022000c02f80048007000c01b80510442009c00a803f00d60e9ca1b803500ed001600082592202085a000c06b00ae00fc7e88255049e090c10b8007000a00cc000400b80da009c00a803700ae00fc00780131fa209541278435001606f468b83a91519002e067802f008e005401b803f0016068408e8017058a40a485481930302151a00bc0cf006e015c01f806b208a2a245408181017a064c00d401380da005401b803f00222a245408019017a3e62008c06d0022011c162805f1f2100460138015006e00fc03581bd1a2e2a347cc81f10866004c7c2400f806e00542018047004e00fc091811f001606f468f8d17151a33cc0f887e70fba205c21584ed076d002e0238027002a002c31a8d1315121f9c9a4400b806e100c023933326c2295a000c003063a404c000830720150016001805123e6018a001c00d002a00ec0138003000a064c27b84fb042a00dc01084cb001e2124117801100f201941f38e770016017a002c02d000603240cc8119003a007c06383e1000a024411740058006032408c80c7003e06641f08053009a0634a1e819300420014012802b085e009c00a91450c02005c02f8293051209e40114017802a000c08c80c7003e06641f080c900a6013401391450c0210bc01d818d287a064c00b825904f2016c146802380463a2c0038fe3213a405482a809b07890096010838900be005e0358027061a0962002c003031a50f40c98183005613240018119003e00ac21780c703320f840648053009a066c0c98021000a005c2ce91cd00f202ea00bc0030232007c015842f002e06640c6943d0326008c013837700cd005e0018119002e0212010c061000600ac8f5401ba05e416408e9018800701b400a8037007e10d402b806b000600844b7801b006e00fc2b68025006200e40458f99216e00a40c79059005e469201cc06b00ae000c078892d031e2832018c0250042006c001803700ae00fc035902f2056022c0c7892c804b015c03580030042012ca83896f003600dc01f8039000e00c401285c3206a003432d40318006015c01f8031205d00e67e8806b21d208d411d821705364112018cfd1216e3f9c0c79059023a05b448f4025aa0e022c05e85c3023a4d7c027402180d6015c00180f1006e00fc21a901900423f44127825504860004006900b2026001c04e865b039a0e1c80f402180d6015c00180f1003640540c78fff006e00fc21a90191fe2008403b8f671efa0014050893707d215dc5e8901d135213940278cef128a0dcc02c821c803701ac001805701e200dc01f801b1fe200947b3803500d6015c001801b01e200fc01b8ff1004a3d9c80c8077004200142bb858317a240747be89dd09ca12a449b83e9009e25141908372804b3f44000824f04aa090c80590132ace001a00dc96f0092012a001c03f004a005401b8003003300fc21a4003801a009c00d8015007e006402b8043095e15dc0018f7d00f60112001c0150032006c013800d008615dc2578037007e057c02b80550ada01ac99e804500ba40cc0348003074e00c401c80871f323dc4272804f19de33dc20181bd16d60e5c8d340698ca60da4a99405d80ae00fc03d4045806e015c01f865d205a42fc86284e507d233bc4be8ee512fd010e01f800e8037160c00c8015006e00fc21a800e8033006401f8024803309540218057007e3f4401b806b003215dc2c194c709a601bc7298389003610bc02e803700ae40ac83795692176011485b401980ae00fc9f7801880cf42d406690b68033015c01f8e5300ae00fc7e880671c3a006400b801b00d2103c004827680d300140218057007e3f4402e90b51fc641bc24a8a7880cf01542c381970301019610a837707ce50641b3825880c300dc036402380460d2a02fc02305b5017601188728013513400440578a22002202ac70b0011014e36f800880a31b2c004404f804630f2023c02303c1010e01183ac807b1b8c004403b8dc20022017c15f00790016004803b000900b61138008800b0024113800907e20014004402587e20022002d0c3000a17d403d400580d6046c78780250056011c7da802f000a1d4402b93832a1e002436f85b500c10016021905b009e15ec0c5802d0009013e017802b0236145a017c00900d6010c82d802b008e00947da8f0f0236140c017928702fa1b84028804f0b6e543a027c331001d011e6818043805601ac0128f9d0236048ca56901b00ca003c27d9287085d00be011806b004a3e7408d81c901e2416c091901a804b002401d8025005e034c80d811b27dd00be0048093001200ec004806b023600cc80d8193209602c40128fd1288e3fac0c0831d0bf200bc4b78a0b0bde090c12784352a0e001c83a90cb00b20cf4aa04033817e5122012c025031a063c1218340804b0024011811b031a06440c7903121a642e40128fd10a0e115c86584e50d91009608d8feb00860094019806f08c2430a021c0430486001a021c18d2062046c0c790b906460ad40c5904b016a064486987472186010c83a82471ca642ac22b80a92195010e191833d074a0f5c1ec87992196448c22b842f09c60422020cfb9007b0024288803d007f1434004403d807e) (q (ReplayFast.packedGroup 3 0x1b40238027002a00dc02b803f0ada0004002802f000e4ae4a6a93dd0a8e224448f89ff0b16000a003c06d002a00140238027007e0e24004865306d2102486380071a2e344c0398bdc800f011c04b83092a2a01cc5e5400580da009c00a8037007e33dc68d8d23017a0014004865306d2433c9b982f9218d00160208a0e800301b40238027002a00dc01f800119ee34b468d8a911a4602f436182c50b161f9ca9c87dd102e20e434482e305c20ed42e481ff09d500060368047004e005402b800112e625dc4b880dd12510006036802f008e009c00a8037007e15b4005800115122a1c5468a811132162c05e80039d62) (ReplayFast.packedGroup 1 0x3d001a01b40138015006e00fc0358001160e2c3458881db1602162c05e8eb1107220bc13a8f608003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38000 : (runProg 6 (evenMask 217) (s38000,get4 s38000 0) p38000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7073,(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R (R Z5013 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1731,(R Z5572 u93 93),Z1731,Z1731⟩,⟨Z2719,Z6166,Z2719,Z2719⟩⟩,⟨⟨Z290,Z3885,Z7579,Z290⟩,⟨Z1088,(R (R Z5268 u42 42) u106 106),Z1088,Z1088⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z5653 u42 42) u102 102) u106 106),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z2939 57),Z6350,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z509,(R (R Z4575 u42 42) u106 106),Z509,Z509⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5373 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2273 108),(R (R Z5765 u42 42) u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6534 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4875 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1541 126),Z5482,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2497 108),Z5968,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3469,Z6786,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,Z7137,(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5040,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,Z5589,Z1787,Z1787⟩,⟨(R u126 Z2807 126),Z6204,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4227,(R Z7651 u28 28),(R u7 Z339 7)⟩,⟨Z1126,(R Z5297 u127 127),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z5675,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6382,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z551,(R Z4750 u127 127),Z551,Z551⟩,⟨Z1355,(R Z5411 u127 127),Z1355,Z1355⟩,⟨(R u46 Z2297 46),(R (R Z5781 u42 42) u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3322,Z6580,Z3322,Z3322⟩⟩,⟨⟨Z758,(R Z4936 u127 127),Z758,Z758⟩,⟨Z1571,(R Z5507 u127 127),Z1571,Z1571⟩,⟨(R u121 Z2548 121),Z6006,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z6847 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7298,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5207 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1831,(R (R Z5610 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2837,Z6250,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4381 u42 42) u93 93) u106 106),(R Z7742 u28 28),(R u65 Z418 65)⟩,⟨Z1191,Z5321,Z1191,Z1191⟩,⟨Z2055,(R (R (R Z5710 u42 42) u102 102) u106 106),Z2055,Z2055⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4802 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1388,Z5431,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5831 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3357,Z6644,Z3357,Z3357⟩⟩,⟨⟨Z796,(R Z4966 u93 93),Z796,Z796⟩,⟨Z1640,(R Z5524 u93 93),Z1640,Z1640⟩,⟨Z2631,Z6052,Z2631,Z2631⟩,⟨Z3572,Z6896,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z7453,Z163⟩,⟨Z1032,(R Z5233 u93 93),Z1032,Z1032⟩,⟨(R u108 Z1859 108),(R Z5637 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2888,Z6306,Z2888,Z2888⟩⟩,⟨⟨Z469,(R Z4467 u127 127),Z7781,Z469⟩,⟨(R u57 Z1242 57),Z5347,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R (R Z5737 u102 102) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6492,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z653,Z4831,Z653,Z653⟩,⟨Z1432,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1432,Z1432⟩,⟨(R Z2427 u15 15),(R Z5861 u127 127),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3415,Z6716,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R Z4990 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1677 1),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2659,Z6108,Z2659,Z2659⟩,⟨Z3617,Z6983,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,Z7084,(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R (R Z5017 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5577 u93 93),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6176,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4057,(R Z7591 u28 28),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1104,(R (R Z5272 u42 42) u106 106),Z1104,Z1104⟩,⟨(R u46 Z1926 46),(R (R Z5662 u102 102) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2947 57),Z6358,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4587 u42 42) u106 106) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1320,(R (R Z5377 u42 42) u106 106),Z1320,Z1320⟩,⟨(R u108 Z2277 108),(R (R Z5769 u42 42) u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u126 Z3301 126),(R Z6544 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4893 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),Z5490,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z5976,Z2507,Z2507⟩,⟨Z3475,(R Z6808 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R Z7238 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5050 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1793,Z5596,Z1793,Z1793⟩,⟨(R Z2821 u102 102),Z6214,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4275 u42 42) u106 106),(R Z7690 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5303,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5692 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4774 u42 42) u106 106),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1362 u28 28),(R Z5419 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2304 46),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3326,Z6600,Z3326,Z3326⟩⟩,⟨⟨Z777,(R Z4941 u102 102),Z777,Z777⟩,⟨(R Z1579 u15 15),(R (R (R Z5511 u42 42) u93 93) u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2560,Z6018,Z2560,Z2560⟩,⟨Z3528,Z6855,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R Z7355 u28 28),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5212 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1845,(R (R Z5614 u42 42) u106 106),Z1845,Z1845⟩,⟨Z2842,Z6260,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R Z4405 u93 93),(R Z7748 u28 28),(R u65 Z428 65)⟩,⟨Z1202,(R (R Z5329 u93 93) u102 102),Z1202,Z1202⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z5714 u42 42) u102 102) u106 106),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z3047 121),Z6440,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z593,Z4808,Z593,Z593⟩,⟨Z1392,Z5435,Z1392,Z1392⟩,⟨Z2401,(R Z5842 u127 127),Z2401,Z2401⟩,⟨Z3375,Z6656,Z3375,Z3375⟩⟩,⟨⟨(R Z810 u72 72),(R Z4972 u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1652,(R (R Z5531 u93 93) u127 127),Z1652,Z1652⟩,⟨(R Z2637 u52 52),Z6060,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3591,Z6923,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3861,(R Z7502 u28 28),(R u84 Z181 84)⟩,⟨Z1046,Z5239,Z1046,Z1046⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5641,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6316,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z480,(R (R (R Z4515 u42 42) u102 102) u106 106),Z480,Z480⟩,⟨(R u57 Z1250 57),(R Z5352 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),(R (R Z5751 u102 102) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3195 126),Z6500,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4848 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1436,(R (R Z5463 u102 102) u127 127),Z1436,Z1436⟩,⟨(R u79 Z2440 79),(R Z5865 u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3425,Z6739,Z3425,Z3425⟩⟩,⟨⟨Z859,Z4995,Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5551 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),Z6116,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3635,(R Z6995 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3703,(R Z7108 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5021,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5581 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2761,Z6184,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4081 u42 42) u106 106),Z7597,(R u7 Z312 7)⟩,⟨Z1114,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1114,Z1114⟩,⟨(R u46 Z1933 46),(R (R Z5666 u42 42) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2951 121),Z6366,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4667,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1331,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1331,Z1331⟩,⟨(R u108 Z2287 108),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3305 126),(R Z6558 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4901,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1555,Z5497,Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z5986,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3495,(R Z6829 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R Z7252 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R Z5056 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5600 u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2828,Z6230,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z392 1),Z4319,Z7698,(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5308,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,(R Z5701 u127 127),Z2036,Z2036⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6408,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4782,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1366 u28 28),(R Z5423 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2342 u110 110),Z5792,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3335,Z6618,Z3335,Z3335⟩⟩,⟨⟨(R Z783 u15 15),(R Z4951 u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1614,(R Z5515 u93 93),Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6032,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R Z7424 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5221 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1850 116),Z5625,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2852,Z6276,Z2852,Z2852⟩⟩,⟨⟨Z443,(R Z4427 u102 102),(R Z7754 u28 28),Z443⟩,⟨(R Z1207 u20 20),(R Z5335 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),(R Z5718 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),Z6452,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4812 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1423,Z5439,Z1423,Z1423⟩,⟨Z2407,(R Z5852 u127 127),Z2407,Z2407⟩,⟨Z3382,Z6672,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4978 u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1656,(R (R Z5538 u93 93) u102 102),Z1656,Z1656⟩,⟨(R u116 Z2644 116),Z6068,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3608,Z6937,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z7523 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5246 u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1885,Z5645,Z1885,Z1885⟩,⟨(R u116 Z2911 116),Z6324,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4541 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1270 121),Z5358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2219 108),(R (R Z5757 u42 42) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3201 126),Z6510,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4862 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1461,(R (R Z5467 u42 42) u106 106),Z1461,Z1461⟩,⟨(R u46 Z2458 46),Z5869,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3433,(R Z6754 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z882,(R (R (R Z5002 u42 42) u102 102) u106 106),Z882,Z882⟩,⟨(R u65 Z1701 65),(R Z5559 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6126,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3647,(R Z7043 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7130 u28 28),(R u65 Z22 65)⟩,⟨Z917,Z5031,Z917,Z917⟩,⟨Z1770,(R (R Z5585 u93 93) u127 127),Z1770,Z1770⟩,⟨Z2770,(R Z6194 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4213 u42 42) u106 106),Z7613,(R u7 Z335 7)⟩,⟨Z1121,Z5288,Z1121,Z1121⟩,⟨(R Z1947 u54 54),(R (R Z5670 u42 42) u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2955 121),Z6374,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4735,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1339,Z5392,Z1339,Z1339⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5777 u42 42) u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3318,Z6570,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4927 u42 42) u106 106),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1562,(R Z5502 u127 127),Z1562,Z1562⟩,⟨(R u121 Z2541 121),Z5996,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z6841 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,Z7265,(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z5200,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1818,(R Z5606 u102 102),Z1818,Z1818⟩,⟨Z2832,Z6240,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z402 1),Z4359,(R Z7736 u28 28),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R Z5312 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2049,(R Z5706 u127 127),Z2049,Z2049⟩,⟨(R u57 Z3021 57),Z6416,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z583,Z4794,Z583,Z583⟩,⟨Z1378,(R Z5427 u93 93),Z1378,Z1378⟩,⟨Z2347,(R Z5810 u127 127),Z2347,Z2347⟩,⟨Z3351,Z6632,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4956 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5519 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z6044,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3564,Z6892,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7446 u28 28),Z141⟩,⟨(R u84 Z1017 84),(R Z5227 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1855 108),Z5629,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6296,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z461,Z4449,Z7771,Z461⟩,⟨(R u84 Z1226 84),Z5340,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2123 121),(R (R Z5731 u102 102) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6468,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z629 79),(R Z4822 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1427,(R Z5443 u102 102),Z1427,Z1427⟩,⟨Z2418,Z5857,Z2418,Z2418⟩,⟨Z3388,Z6706,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),Z4982,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),Z6092,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3613,Z6950,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3881,Z7531,Z247⟩,⟨Z1076,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1076,Z1076⟩,⟨Z1897,(R Z5649 u127 127),Z1897,Z1897⟩,⟨(R u116 Z2921 116),Z6338,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z493,(R (R Z4563 u42 42) u106 106),Z493,Z493⟩,⟨(R Z1282 u93 93),(R Z5365 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2223 108),(R (R Z5761 u42 42) u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3208 126),Z6522,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z686,(R (R Z4866 u42 42) u106 106),Z686,Z686⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5471 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2486 108),Z5958,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3443,Z6764,Z3443,Z3443⟩⟩,⟨⟨(R Z886 u20 20),(R Z5009 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1712,(R (R Z5565 u93 93) u127 127),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6138,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3656,Z7059,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7074,(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R (R Z5014 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1734 u42 42),(R Z5573 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2735,Z6168,Z2735,Z2735⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3886,(R Z7588 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5269 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5654 u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u57 Z2941 57),Z6352,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4577 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5374 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),(R (R Z5766 u42 42) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6536 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u110 110),Z4879,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1542 126),Z5484,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2498 108),Z5970,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3470,Z6788,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3753,Z7140,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z941 u20 20),(R Z5041 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1788,Z5590,Z1788,Z1788⟩,⟨(R u126 Z2809 126),Z6206,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4239,Z7652,(R u7 Z340 7)⟩,⟨Z1127,Z5299,Z1127,Z1127⟩,⟨(R u7 Z1990 7),(R Z5679 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6390,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z557,Z4769,Z557,Z557⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨(R u46 Z2299 46),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3323,Z6584,Z3323,Z3323⟩⟩,⟨⟨Z770,(R Z4938 u93 93),Z770,Z770⟩,⟨(R Z1574 u15 15),(R Z5508 u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2550 121),Z6008,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,Z6848,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z7299,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5208 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5611 u42 42) u106 106),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2838,Z6252,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4383 u42 42) u93 93) u106 106),(R Z7743 u28 28),(R u65 Z421 65)⟩,⟨Z1196,Z5323,Z1196,Z1196⟩,⟨Z2073,(R (R (R Z5711 u42 42) u102 102) u106 106),Z2073,Z2073⟩,⟨(R u57 Z3032 57),Z6430,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4803 u42 42) u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1389,(R Z5432 u102 102),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5832,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3359,Z6650,Z3359,Z3359⟩⟩,⟨⟨Z797,(R Z4967 u93 93),Z797,Z797⟩,⟨Z1641,(R Z5525 u93 93),Z1641,Z1641⟩,⟨Z2632,Z6054,Z2632,Z2632⟩,⟨Z3575,Z6898,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,Z7456,(R Z164 u20 20)⟩,⟨Z1038,(R (R Z5234 u93 93) u127 127),Z1038,Z1038⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5638,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6308,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4473 u42 42) u106 106),Z7790,Z472⟩,⟨(R u57 Z1244 57),Z5348,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R (R Z5742 u102 102) u127 127),Z2189,Z2189⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6494 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z654,Z4832,Z654,Z654⟩,⟨Z1433,(R Z5460 u102 102),Z1433,Z1433⟩,⟨Z2428,(R Z5862 u127 127),Z2428,Z2428⟩,⟨Z3417,Z6732,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z853 65),(R Z4991 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1678 1),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2665,Z6110,Z2665,Z2665⟩,⟨Z3619,(R Z6992 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7085 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R (R Z5018 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5578 u93 93),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6178,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4059,(R Z7592 u28 28),(R u7 Z305 7)⟩,⟨Z1105,(R (R Z5273 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1928,(R (R Z5663 u42 42) u106 106),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6360,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u79 Z520 79),Z4649,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1322,(R (R Z5378 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u108 Z2278 108),(R (R Z5770 u42 42) u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u126 Z3302 126),(R Z6548 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4897 u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1547 u93 93),Z5492,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2509 57),Z5978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z6810,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7248 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5052,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1794,(R Z5597 u127 127),Z1794,Z1794⟩,⟨Z2825,Z6216,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4289,(R Z7692 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5305,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5697 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6402,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z573,Z4775,Z573,Z573⟩,⟨(R Z1363 u28 28),(R (R Z5420 u93 93) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,(R (R Z5786 u42 42) u106 106),Z2308,Z2308⟩,⟨Z3327,Z6602,Z3327,Z3327⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z4942 u42 42) u106 106),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u79 Z1585 79),(R Z5512 u93 93),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6020,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3530,Z6884,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7357 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z5217,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1846 108),(R (R Z5615 u42 42) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2843,Z6264,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z430 65),(R Z4407 u93 93),(R Z7749 u28 28),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5330 u42 42) u93 93) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5715 u42 42) u102 102) u106 106),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z3048 121),Z6446,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4809,Z599,Z599⟩,⟨Z1393,Z5436,Z1393,Z1393⟩,⟨Z2402,Z5844,Z2402,Z2402⟩,⟨Z3376,Z6662,Z3376,Z3376⟩⟩,⟨⟨Z811,(R Z4973 u93 93),Z811,Z811⟩,⟨Z1653,(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),Z1653,Z1653⟩,⟨(R u116 Z2640 116),(R Z6062 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3593,Z6924,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3862,(R Z7512 u28 28),(R u84 Z183 84)⟩,⟨Z1047,Z5241,Z1047,Z1047⟩,⟨Z1871,(R Z5642 u127 127),Z1871,Z1871⟩,⟨(R u116 Z2905 116),Z6318,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z483,(R Z4521 u102 102),Z483,Z483⟩,⟨(R u57 Z1253 57),(R (R Z5353 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2213 u44 44),(R (R Z5752 u102 102) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3197 126),Z6502,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u84 Z1437 84),(R (R Z5464 u42 42) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2448 u103 103) u127 127),Z5866,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3427,Z6740,Z3427,Z3427⟩⟩,⟨⟨Z864,Z4997,Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5552 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2698 116),Z6118,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3642,(R Z6996 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R Z7118 u28 28),(R u1 Z17 1)⟩,⟨Z908,Z5023,Z908,Z908⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5582 u93 93),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2766,Z6188,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4083 u42 42) u106 106),Z7604,(R u7 Z313 7)⟩,⟨Z1116,Z5277,Z1116,Z1116⟩,⟨(R u46 Z1935 46),(R (R Z5667 u42 42) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2952 121),Z6368,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z529,Z4683,Z529,Z529⟩,⟨Z1336,Z5384,Z1336,Z1336⟩,⟨(R u108 Z2288 108),(R (R Z5774 u42 42) u106 106),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3306 126),(R Z6560 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4902 u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1557,(R Z5498 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2524 57),Z5988,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3498,Z6830,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R Z5194 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1815 u67 67),(R Z5601 u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2829,Z6232,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z396 1),Z4341,Z7704,(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R Z5309 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5702,Z2041,Z2041⟩,⟨Z3018,(R Z6410 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z580,(R Z4783 u127 127),Z580,Z580⟩,⟨Z1372,(R Z5424 u93 93),Z1372,Z1372⟩,⟨(R Z2344 u110 110),(R Z5795 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,Z6620,Z3337,Z3337⟩⟩,⟨⟨Z784,(R Z4952 u93 93),Z784,Z784⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5516 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u116 Z2587 116),Z6034,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,Z7435,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5222 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1851,Z5626,Z1851,Z1851⟩,⟨(R (R Z2872 u103 103) u127 127),Z6284,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4429 u42 42) u106 106),(R Z7760 u28 28),Z446⟩,⟨(R u84 Z1219 84),(R Z5337 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),(R Z5726 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u127 127),(R Z6456 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4813 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1424,Z5440,Z1424,Z1424⟩,⟨Z2412,Z5853,Z2412,Z2412⟩,⟨Z3384,Z6678,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),Z4979,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1657,(R (R Z5539 u93 93) u102 102),Z1657,Z1657⟩,⟨(R u116 Z2645 116),Z6074,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3609,Z6938,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R Z7524 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R Z5248 u42 42) u106 106),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z1893,(R Z5646 u127 127),Z1893,Z1893⟩,⟨Z2914,Z6328,Z2914,Z2914⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4551 u102 102) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),Z5361,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2220 108),(R (R Z5758 u42 42) u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3203 126),Z6512,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z680,(R (R Z4863 u42 42) u106 106),Z680,Z680⟩,⟨Z1464,(R (R Z5468 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2463,(R Z5871 u127 127),Z2463,Z2463⟩,⟨Z3434,Z6756,Z3434,Z3434⟩⟩,⟨⟨Z883,(R Z5003 u102 102),Z883,Z883⟩,⟨(R u65 Z1703 65),(R Z5560 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6130 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3649,Z7045,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7132 u28 28),(R u65 Z23 65)⟩,⟨Z932,(R Z5035 u127 127),Z932,Z932⟩,⟨Z1771,(R (R Z5586 u93 93) u127 127),Z1771,Z1771⟩,⟨Z2771,(R Z6196 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4215 u42 42) u106 106),(R Z7633 u28 28),(R u7 Z336 7)⟩,⟨Z1123,Z5289,Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6376,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,(R Z4737 u93 93),Z546,Z546⟩,⟨Z1340,Z5393,Z1340,Z1340⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4929,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1564,Z5504,Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z5998,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,(R Z6842 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,Z7267,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z5203,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,(R (R Z5607 u102 102) u127 127),Z1819,Z1819⟩,⟨Z2833,Z6242,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z404 1),(R Z4367 u127 127),(R Z7738 u28 28),(R u1 Z404 1)⟩,⟨Z1182,Z5315,Z1182,Z1182⟩,⟨Z2052,(R Z5707 u127 127),Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z6418,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z585 108),Z4795,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1379,(R Z5428 u93 93),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5817,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3352,Z6634,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z790 79),Z4958,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1634,(R (R Z5520 u93 93) u127 127),Z1634,Z1634⟩,⟨Z2611,Z6046,Z2611,Z2611⟩,⟨Z3566,Z6893,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z152,Z3833,(R Z7448 u28 28),Z152⟩,⟨Z1023,(R Z5229 u93 93),Z1023,Z1023⟩,⟨(R u116 Z1856 116),(R Z5631 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6298,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z462 u42 42),Z4453,Z7773,(R Z462 u42 42)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5341 u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5732 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6472,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z632,(R Z4824 u93 93),Z632,Z632⟩,⟨(R u84 Z1428 84),(R (R Z5444 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2423 u15 15),Z5858,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3390,Z6708,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4983,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),Z6100,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3614,(R Z6961 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z268,Z3882,Z7538,Z268⟩,⟨Z1077,(R Z5261 u102 102),Z1077,Z1077⟩,⟨Z1914,Z5650,Z1914,Z1914⟩,⟨(R u116 Z2923 116),Z6340,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z496,(R (R Z4567 u42 42) u106 106),Z496,Z496⟩,⟨Z1288,(R Z5366 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2224 108),(R (R Z5762 u42 42) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6524,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z689,(R (R (R Z4867 u42 42) u106 106) u127 127),Z689,Z689⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5472 u42 42) u106 106) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z5960,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3445,(R Z6769 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z887 u20 20),(R Z5010 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1715,(R Z5566 u93 93),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6142,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3658,Z7060,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z7075,(R u1 Z6 1)⟩,⟨Z899,(R (R Z5015 u42 42) u106 106),Z899,Z899⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z6172,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4003,(R Z7589 u28 28),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5270 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5655 u102 102),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z6354,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4579 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1317,(R (R Z5375 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u108 Z2275 108),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6538 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4882 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1544 126),(R Z5487 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2499 108),Z5972,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3471,(R Z6796 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R Z7192 u28 28),Z35⟩,⟨(R Z942 u20 20),(R Z5046 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1789,Z5591,Z1789,Z1789⟩,⟨(R u126 Z2813 126),Z6208,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4265,Z7659,(R u7 Z341 7)⟩,⟨Z1128,Z5301,Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z5680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6392,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4770 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1360,(R Z5414 u127 127),Z1360,Z1360⟩,⟨(R u46 Z2300 46),(R (R Z5783 u42 42) u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3324,Z6592,Z3324,Z3324⟩⟩,⟨⟨Z771,Z4939,Z771,Z771⟩,⟨(R Z1577 u15 15),(R Z5509 u93 93),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2551 121),Z6010,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3522,Z6849,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7300,(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z5209,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5612 u42 42) u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2839,(R Z6254 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),(R Z4393 u93 93),(R Z7745 u28 28),(R u65 Z422 65)⟩,⟨Z1197,(R Z5327 u93 93),Z1197,Z1197⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R (R Z5712 u42 42) u102 102) u106 106),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z3033 57),Z6432,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 Z591 108),Z4804,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1390,(R (R Z5433 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5834 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3372,Z6652,Z3372,Z3372⟩⟩,⟨⟨Z800,(R (R Z4968 u93 93) u102 102),Z800,Z800⟩,⟨Z1646,(R Z5527 u93 93),Z1646,Z1646⟩,⟨(R Z2634 u52 52),Z6056,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3579,Z6900,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3859,Z7460,(R Z165 u20 20)⟩,⟨Z1041,Z5235,Z1041,Z1041⟩,⟨(R u108 Z1862 108),Z5639,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6310 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4475 u42 42) u106 106),Z7811,Z477⟩,⟨(R u57 Z1245 57),Z5349,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z5748 u102 102),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4837 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1434 84),(R Z5461 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u79 Z2431 79),Z5863,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3422,Z6733,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4992 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2693 116),Z6112,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3620,(R Z6993 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7097 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R (R Z5019 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1761 u102 102),(R Z5579 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2748,Z6180,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z306 7),(R Z4067 u93 93),(R Z7594 u28 28),(R u7 Z306 7)⟩,⟨Z1107,(R (R Z5274 u42 42) u106 106),Z1107,Z1107⟩,⟨(R u46 Z1929 46),(R (R Z5664 u42 42) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2949 121),(R Z6362 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z522,Z4651,Z522,Z522⟩,⟨Z1326,(R (R Z5379 u42 42) u106 106),Z1326,Z1326⟩,⟨(R u108 Z2285 108),(R (R Z5771 u42 42) u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3303 126),(R Z6550 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4899,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1553,(R Z5493 u127 127),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z5980,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z6811,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z5054,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1805,Z1805⟩,⟨Z2826,Z6222,Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4309 u127 127),(R Z7694 u28 28),Z387⟩,⟨(R u7 Z1139 7),(R Z5306 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5698,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,Z4780,Z574,Z574⟩,⟨(R Z1364 u28 28),(R (R (R Z5421 u42 42) u93 93) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2310,Z2310⟩,⟨Z3328,Z6606,Z3328,Z3328⟩⟩,⟨⟨(R Z780 u15 15),Z4945,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5513 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6026,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3545,Z6885,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R Z7361 u28 28),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5218,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1847 116),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2848,Z6268,Z2848,Z2848⟩⟩,⟨⟨Z436,(R Z4409 u93 93),(R Z7751 u28 28),Z436⟩,⟨(R Z1205 u20 20),(R Z5332 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6448,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,Z4810,Z609,Z609⟩,⟨Z1421,Z5437,Z1421,Z1421⟩,⟨Z2403,(R Z5846 u127 127),Z2403,Z2403⟩,⟨Z3378,Z6664,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R Z4974 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,(R (R Z5534 u93 93) u102 102),Z1654,Z1654⟩,⟨(R u116 Z2642 116),(R Z6064 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3594,Z6925,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3863,Z7513,(R u84 Z187 84)⟩,⟨Z1049,Z5243,Z1049,Z1049⟩,⟨Z1876,Z5643,Z1876,Z1876⟩,⟨(R u116 Z2909 116),Z6320,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z487,(R Z4525 u102 102),Z487,Z487⟩,⟨(R u57 Z1254 57),Z5355,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2214 u44 44),(R (R Z5755 u42 42) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3199 126),Z6506,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z663,(R (R Z4859 u42 42) u106 106),Z663,Z663⟩,⟨(R u84 Z1438 84),(R (R Z5465 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2454,(R Z5867 u127 127),Z2454,Z2454⟩,⟨Z3428,Z6741,Z3428,Z3428⟩⟩,⟨⟨Z871,Z5000,Z871,Z871⟩,⟨(R u65 Z1698 65),(R Z5554 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6120,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3644,(R Z6998 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7128 u28 28),(R u1 Z18 1)⟩,⟨Z910,Z5027,Z910,Z910⟩,⟨Z1765,(R (R Z5583 u93 93) u127 127),Z1765,Z1765⟩,⟨Z2767,Z6190,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z316 7),(R Z4119 u127 127),Z7605,(R u7 Z316 7)⟩,⟨Z1118,Z5286,Z1118,Z1118⟩,⟨Z1937,(R (R Z5668 u42 42) u106 106),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6370,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,Z4697,Z535,Z535⟩,⟨Z1337,Z5390,Z1337,Z1337⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z5775 u42 42) u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R Z3315 u127 127),(R Z6566 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4903 u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1558,Z5500,Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R Z5990 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,(R Z6839 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R Z7256 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z5196,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5603 u102 102),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2830,Z6236,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4349,(R Z7733 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5703,Z2042,Z2042⟩,⟨(R u57 Z3019 57),(R Z6412 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4785 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1373,(R Z5425 u93 93),Z1373,Z1373⟩,⟨(R Z2345 u110 110),(R Z5801 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3339,Z6626,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z785 79),Z4953,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5517 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),Z6036,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3550,Z6890,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R Z7444 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5223 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5627,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6292,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z452,(R (R Z4431 u42 42) u106 106),(R Z7762 u28 28),Z452⟩,⟨(R u84 Z1221 84),(R Z5338 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2105 u42 42),(R Z5727 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4815 u93 93) u102 102),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u84 Z1425 84),Z5441,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2413,Z5854,Z2413,Z2413⟩,⟨Z3385,Z6680,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z828 1),(R Z4980 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1658,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1658,Z1658⟩,⟨(R u116 Z2646 116),Z6080,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3610,Z6939,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7526 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5253,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z1894,Z5647,Z1894,Z1894⟩,⟨(R u116 Z2916 116),Z6330,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4553 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1276 121),(R Z5362 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2221 108),(R (R Z5759 u42 42) u106 106),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3204 126),Z6514,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,(R (R Z4864 u42 42) u106 106),Z683,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5469 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z5872 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3437,Z6757,Z3437,Z3437⟩⟩,⟨⟨Z884,(R Z5006 u102 102),Z884,Z884⟩,⟨(R u65 Z1704 65),(R Z5562 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6132 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3651,Z7046,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R Z7134 u28 28),(R u65 Z31 65)⟩,⟨Z935,Z5036,Z935,Z935⟩,⟨Z1773,(R Z5587 u102 102),Z1773,Z1773⟩,⟨(R u126 Z2800 126),Z6200,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4221,(R Z7643 u28 28),(R u7 Z337 7)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z5672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6378,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,Z4738,Z547,Z547⟩,⟨Z1341,Z5394,Z1341,Z1341⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5779 u42 42) u106 106),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3320,Z6574,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4932,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1566,(R Z5505 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6000,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,(R Z6843 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,Z7273,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5204,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1822,(R (R Z5608 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2834,Z6244,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z405 1),(R Z4371 u93 93),(R Z7740 u28 28),(R u1 Z405 1)⟩,⟨Z1184,(R (R Z5317 u42 42) u106 106),Z1184,Z1184⟩,⟨Z2053,(R (R (R Z5708 u42 42) u102 102) u106 106),Z2053,Z2053⟩,⟨(R u57 Z3029 57),Z6424,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z586,(R Z4799 u93 93),Z586,Z586⟩,⟨Z1384,(R Z5429 u93 93),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5824,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3353,Z6636,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z791 79),Z4962,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1637,(R (R Z5521 u93 93) u102 102),Z1637,Z1637⟩,⟨Z2613,Z6048,Z2613,Z2613⟩,⟨Z3568,Z6894,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z159,Z3835,(R Z7450 u28 28),Z159⟩,⟨Z1025,(R Z5230 u93 93),Z1025,Z1025⟩,⟨Z1857,Z5632,Z1857,Z1857⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6300,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z465 u42 42),Z4455,Z7775,(R Z465 u42 42)⟩,⟨Z1235,(R (R Z5342 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5735 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6476,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4825 u93 93) u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u84 Z1429 84),Z5449,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2425 u15 15),(R Z5859 u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3412,Z6713,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),Z4984,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2655,Z6102,Z2655,Z2655⟩,⟨Z3615,(R Z6972 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z269,Z3883,(R Z7568 u28 28),Z269⟩,⟨Z1079,(R Z5262 u102 102),Z1079,Z1079⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5651 u127 127),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z2924,Z6346,Z2924,Z2924⟩⟩,⟨⟨Z497,(R (R Z4569 u42 42) u106 106),Z497,Z497⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5367 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),(R (R Z5763 u42 42) u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3229,Z6530,Z3229,Z3229⟩⟩,⟨⟨Z690,Z4870,Z690,Z690⟩,⟨(R Z1473 u61 61),(R Z5480 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2488,Z5962,Z2488,Z2488⟩,⟨Z3446,(R Z6783 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5011 u102 102) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1718,(R Z5570 u93 93),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6150,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3661,Z7061,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7083,(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5016 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,(R (R Z5576 u93 93) u127 127),Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),Z6174,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4025,(R Z7590 u28 28),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1103,(R (R Z5271 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1925,(R Z5656 u102 102),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6356,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4583 u42 42) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1319,(R (R Z5376 u42 42) u106 106),Z1319,Z1319⟩,⟨(R u108 Z2276 108),(R (R Z5768 u42 42) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6542 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),Z4883,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1545 126),Z5488,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2504 u110 110),Z5974,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3472,Z6797,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z943,Z5048,Z943,Z943⟩,⟨Z1791,Z5594,Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z6212,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4273 u42 42) u106 106),(R Z7688 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5302 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5686 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4771,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1361,(R Z5418 u93 93),Z1361,Z1361⟩,⟨(R u46 Z2302 46),(R (R Z5784 u42 42) u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3325,Z6598,Z3325,Z3325⟩⟩,⟨⟨Z775,Z4940,Z775,Z775⟩,⟨(R Z1578 u15 15),(R (R Z5510 u93 93) u102 102),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2556,Z6012,Z2556,Z2556⟩,⟨Z3524,Z6851,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R Z7322 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z5210,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5613 u42 42) u106 106),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2840,(R Z6256 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z427 65),(R Z4395 u93 93),(R Z7747 u28 28),(R u65 Z427 65)⟩,⟨Z1198,(R Z5328 u93 93),Z1198,Z1198⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z5713 u42 42) u102 102) u106 106),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z3034 57),Z6438,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z592 108),Z4807,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5835,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3373,Z6654,Z3373,Z3373⟩⟩,⟨⟨Z803,(R (R (R Z4969 u42 42) u93 93) u106 106),Z803,Z803⟩,⟨Z1649,(R Z5530 u93 93),Z1649,Z1649⟩,⟨(R Z2635 u52 52),Z6058,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3589,(R Z6922 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3860,(R Z7491 u28 28),(R Z166 u20 20)⟩,⟨Z1044,(R (R Z5237 u42 42) u106 106),Z1044,Z1044⟩,⟨(R u116 Z1863 116),Z5640,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6312 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z478,(R (R (R Z4513 u42 42) u102 102) u106 106),Z478,Z478⟩,⟨(R u57 Z1248 57),(R Z5351 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),(R Z5750 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6498,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z657,(R (R Z4839 u42 42) u106 106),Z657,Z657⟩,⟨(R u84 Z1435 84),(R Z5462 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u79 Z2434 79),Z5864,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3424,(R Z6738 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),Z4994,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6114,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3632,(R Z6994 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z7107,(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u106 106),(R (R Z5580 u93 93) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2751,Z6182,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z309 7),Z4071,(R Z7596 u28 28),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5275 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1931,(R (R Z5665 u42 42) u106 106),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z6364 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4665,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1328,(R (R Z5380 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u108 Z2286 108),(R (R Z5772 u42 42) u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3304 126),(R Z6552 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4900 u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1554,Z5496,Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z5984,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3491,Z6813,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5055 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5599 u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2827,Z6224,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),Z4317,Z7697,(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5307,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6406,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4781,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1365 u28 28),(R Z5422 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R (R (R Z5788 u42 42) u106 106) u127 127),Z2336,Z2336⟩,⟨Z3333,Z6610,Z3333,Z3333⟩⟩,⟨⟨(R Z782 u15 15),Z4946,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1606,(R Z5514 u93 93),Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),Z6028,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3546,Z6886,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R Z7413 u28 28),Z87⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5220,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 Z1849 108),(R Z5624 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2850,Z6272,Z2850,Z2850⟩⟩,⟨⟨Z440,(R Z4411 u93 93),(R Z7753 u28 28),Z440⟩,⟨Z1206,(R Z5334 u93 93),Z1206,Z1206⟩,⟨(R u57 Z2095 57),(R Z5717 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6450,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,Z4811,Z618,Z618⟩,⟨(R u84 Z1422 84),Z5438,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,(R Z5851 u127 127),Z2404,Z2404⟩,⟨Z3380,Z6670,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z817 1),(R Z4977 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1655,(R (R Z5535 u93 93) u102 102),Z1655,Z1655⟩,⟨(R u116 Z2643 116),Z6066,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3596,(R Z6936 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3864,(R Z7522 u28 28),(R (R Z189 u67 67) u72 72)⟩,⟨Z1056,Z5245,Z1056,Z1056⟩,⟨Z1879,Z5644,Z1879,Z1879⟩,⟨(R u116 Z2910 116),Z6322,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4527 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1265 121),Z5356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2217 108),(R (R Z5756 u42 42) u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3200 126),Z6508,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4860 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1443,(R (R Z5466 u42 42) u106 106),Z1443,Z1443⟩,⟨(R u46 Z2456 46),(R Z5868 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3430,Z6743,Z3430,Z3430⟩⟩,⟨⟨Z873,(R Z5001 u127 127),Z873,Z873⟩,⟨(R u65 Z1700 65),(R (R Z5558 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6124,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3645,Z7001,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7129 u28 28),(R u65 Z21 65)⟩,⟨Z915,Z5030,Z915,Z915⟩,⟨Z1768,(R Z5584 u93 93),Z1768,Z1768⟩,⟨Z2769,Z6192,Z2769,Z2769⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4205,Z7607,(R (R u7 Z317 7) u15 15)⟩,⟨Z1119,Z5287,Z1119,Z1119⟩,⟨(R u46 Z1939 46),(R (R Z5669 u42 42) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2954 121),Z6372,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4711,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1338,Z5391,Z1338,Z1338⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z5776 u42 42) u106 106),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3317,(R Z6568 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4925,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1560,Z5501,Z1560,Z1560⟩,⟨(R u121 Z2538 121),(R Z5992 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,(R Z6840 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,Z7257,(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5198 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5605 u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2831,Z6238,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z401 1),Z4357,(R Z7734 u28 28),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),(R Z5311 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R Z5704 u127 127),Z2047,Z2047⟩,⟨(R u57 Z3020 57),Z6414,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4789 u42 42) u106 106),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1375,(R Z5426 u93 93),Z1375,Z1375⟩,⟨(R Z2346 u110 110),Z5807,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,Z6628,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z787 79),(R Z4955 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5518 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),Z6040,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3563,(R Z6891 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1853 108),Z5628,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6294,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨Z454,Z4437,Z7769,Z454⟩,⟨Z1223,(R (R Z5339 u93 93) u127 127),Z1223,Z1223⟩,⟨(R u121 Z2121 121),(R Z5730 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6464,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1426,(R Z5442 u127 127),Z1426,Z1426⟩,⟨Z2415,(R Z5856 u127 127),Z2415,Z2415⟩,⟨Z3386,Z6688,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4981 u42 42) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z6082,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3611,(R Z6949 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7528 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5257 u127 127),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z1895,Z5648,Z1895,Z1895⟩,⟨Z2920,Z6332,Z2920,Z2920⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4555 u42 42) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1277 121),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2222 108),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3206 126),Z6516,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z684,(R (R Z4865 u42 42) u106 106),Z684,Z684⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5470 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),Z5956,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3441,Z6759,Z3441,Z3441⟩⟩,⟨⟨(R Z885 u20 20),(R Z5007 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,(R Z5563 u93 93),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6136,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3654,(R Z7058 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R Z7136 u28 28),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z5039,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1782,(R (R Z5588 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u126 Z2803 126),Z6202,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4225,(R Z7649 u28 28),(R u7 Z338 7)⟩,⟨Z1125,Z5292,Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z5673,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z548,(R (R Z4741 u42 42) u106 106),Z548,Z548⟩,⟨Z1353,(R Z5407 u127 127),Z1353,Z1353⟩,⟨Z2295,(R (R Z5780 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3321,Z6576,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4935,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1568,Z5506,Z1568,Z1568⟩,⟨(R u121 Z2547 121),Z6002,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,(R Z6845 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R Z7297 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),Z5206,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,(R (R Z5609 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2836,Z6248,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4379 u93 93) u102 102),(R Z7741 u28 28),(R u65 Z415 65)⟩,⟨Z1186,Z5319,Z1186,Z1186⟩,⟨Z2054,(R (R (R Z5709 u42 42) u102 102) u106 106),Z2054,Z2054⟩,⟨(R u57 Z3030 57),Z6426,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u108 Z587 108),Z4800,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1386,(R (R Z5430 u93 93) u127 127),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5825,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3355,Z6642,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z794 79),(R Z4965 u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1638,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1638,Z1638⟩,⟨Z2626,Z6050,Z2626,Z2626⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3839,(R Z7452 u28 28),(R Z162 u20 20)⟩,⟨Z1027,(R Z5231 u93 93),Z1027,Z1027⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5636,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2878,Z6304,Z2878,Z2878⟩⟩,⟨⟨Z467,(R Z4465 u127 127),Z7777,Z467⟩,⟨(R u57 Z1239 57),Z5344,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5736 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6484,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z652,(R (R Z4828 u42 42) u106 106),Z652,Z652⟩,⟨(R u84 Z1431 84),(R Z5453 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2426 u15 15),Z5860,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3413,Z6715,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),Z4989,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6104,Z2658,Z2658⟩,⟨Z3616,(R Z6982 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z270,Z3884,(R Z7578 u28 28),Z270⟩,⟨Z1082,(R Z5266 u102 102),Z1082,Z1082⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R Z5652 u127 127),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨Z2928,Z6348,Z2928,Z2928⟩⟩,⟨⟨Z503,(R (R Z4571 u42 42) u106 106),Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5372 u102 102) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R (R Z5764 u42 42) u106 106),Z2241,Z2241⟩,⟨Z3231,Z6532,Z3231,Z3231⟩⟩,⟨⟨Z695,Z4873,Z695,Z695⟩,⟨(R u126 Z1539 126),Z5481,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,Z5964,Z2489,Z2489⟩,⟨Z3447,Z6785,Z3447,Z3447⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5012 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,(R (R Z5571 u93 93) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2713 116),Z6160,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3663,(R Z7072 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38000 ok38000)
