import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s30210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 4362346527) (lf 1035922482765021228) (lf 4362346527) (lf 4362346527)) (node (lf 69823350956079) (lf 8191047997842755108872) (lf 69823350956079) (lf 69823350956079)) (lf 1892581)) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282290339) (lf 139649520484396) (lf 12282290339) (lf 12282290339)) (node (lf 1026930679425286276) (lf 6272568601973985820684) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407411994831)) (node (node (lf 11879587985) (lf 864791193073483830) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 828750302432985110) (lf 7449862223) (lf 7449862223)) (lf 3080313)) (node (node (lf 84122774184073) (lf 131956025982987) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 139652943790238) (lf 909828290939273254) (lf 139652943790238) (lf 139652943790238)) (lf 3293455))) (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 864779649745617040) (lf 1035927980323160118) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325175) (lf 7453232278088559411208) (lf 17114325175) (lf 17114325175)) (lf 1630363545429098570)) (node (node (lf 6346382602072256233604) (lf 810731504870522904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450149) (lf 8486403092794760036404) (lf 1450149) (lf 1450149)) (node (lf 1035941177416278150) (lf 828755799320117260) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1657386792661942320)) (node (node (lf 14161207443) (lf 105562176667712) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 1053962172457893952) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965201) (lf 882806692101259286) (lf 7583965201) (lf 7583965201)) (lf 141304358953199)) (node (node (lf 1270031589404983306) (lf 810733705034629144) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135801968320663) (lf 1144040757645852758) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789635) (lf 891817192172601406) (lf 15369789635) (lf 15369789635)) (lf 3195163))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 15436316774) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 999900281473581064) (lf 106115557171361) (lf 106115557171361)) (lf 1062978719843958954)) (node (node (lf 1187975) (lf 1277959) (lf 1187975) (lf 1187975)) (node (lf 15772000427) (lf 105565330604086) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 7305604288900155785236) (lf 14027399365) (lf 14027399365)) (lf 811059)) (node (node (lf 99516339626117) (lf 1053952273028038728) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607917) (lf 14631370824) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728709) (lf 7674584212968361459744) (lf 1728709) (lf 1728709)) (lf 17249067201)) (node (node (lf 103914654638229) (lf 98966247473176) (lf 103914654638229) (lf 103914654638229)) (node (lf 136902151184565) (lf 9371999957110039068772) (lf 136902151184565) (lf 136902151184565)) (node (lf 125909316706469) (lf 8781650092559614853200) (lf 125909316706469) (lf 125909316706469)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1144040759659315302) (lf 15369412773) (lf 15369412773)) (node (lf 14161584323) (lf 5534689831825006821388) (lf 14161584323) (lf 14161584323)) (lf 61030076833839)) (node (node (lf 2214731789) (lf 119858311290924) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314768067) (lf 882806691967041556) (lf 129207314768067) (lf 129207314768067)) (lf 8523800663)) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499315) (lf 9371999941716876279880) (lf 1499315) (lf 1499315)) (node (lf 122610245066955) (lf 8191237162221244547104) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 6375596055) (lf 128653061865496) (lf 6375596055) (lf 6375596055)) (node (lf 103366039781530) (lf 7674476113383164837896) (lf 103366039781530) (lf 103366039781530)) (lf 16040911047) (lf 3375413)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 819754098697355316) (lf 4362346513) (lf 4362346513)) (node (lf 11732417495893667069982) (lf 7231844327605877866504) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1892553)) (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 1053962171115716652) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 7674521151578461880332) (lf 47834058006599) (lf 47834058006599)) (lf 140203773452495)) (node (node (lf 1204243) (lf 100064618528822) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 14631305280) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 6272631657866327261206) (lf 16040730831) (lf 16040730831)) (lf 2105593)) (node (node (lf 10805780631) (lf 139652607565950) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 131957099724906) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778321) (lf 8191210143922015158310) (lf 778321) (lf 778321)) (lf 3227925))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 105563585953856) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588483047582) (lf 6494019600652427411464) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13355938164155175485482)) (node (node (lf 774704907278172292) (lf 10200743947) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416589961) (lf 126455917625396) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 891813890684928012) (lf 40136939708425) (lf 40136939708425)) (lf 16175194321)) (node (node (lf 1220629) (lf 1053947873035026443) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 8634103152771341254720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360086160) (lf 1071957876451164182) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304358756543)) (node (node (lf 10537361555) (lf 85772108218392) (lf 10537361555) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 1117018066544164964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 17046929534) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445602264933595545776) (lf 8191210127429340741640) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906726061)) (node (node (lf 1302667) (lf 10470088790) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 7674566191972782178324) (lf 13490495625) (lf 13490495625)) (lf 2023635)) (node (node (lf 6641530511650192507012) (lf 1106006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 131954818023496) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 8191102054232423186464) (lf 52232641470535) (lf 52232641470535)) (lf 1157564758855909568)) (node (node (lf 846764701413228684) (lf 8486322012608304431128) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 9150639029324633423974) (lf 12953526425) (lf 12953526425)) (lf 130307497435301) (lf 3244331))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 7379508371979579588652) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 6124985642184786214924) (lf 15235342531) (lf 15235342531)) (lf 110621361578709332567638062)) (node (node (lf 3288473609) (lf 864790093561856052) (lf 3288473609) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 1026940574022533174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173196812426) (lf 7305766418486741418004) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7986667575)) (node (node (lf 819742003801809030) (lf 125353386082390) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1466515) (lf 15435874390) (lf 1466515) (lf 1466515)) (node (lf 122060489244826) (lf 828755800930730020) (lf 122060489244826) (lf 122060489244826)) (lf 3260681)) (node (node (lf 10805829783) (lf 119856968679448) (lf 10805829783) (lf 10805829783)) (node (lf 1548461) (lf 7305577260705321746440) (lf 1548461) (lf 1548461)) (lf 15503777959) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 119858848301108) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575607) (lf 8191075019440519381000) (lf 12953575607) (lf 12953575607)) (lf 2040037)) (node (node (lf 1400971) (lf 83571943604235) (lf 1400971) (lf 1400971)) (node (lf 1368229) (lf 9150666019036560490540) (lf 1368229) (lf 1368229)) (node (lf 56630687948871) (lf 7453178237092054122508) (lf 56630687948871) (lf 56630687948871)) (lf 8855513644349823500462)) (node (node (lf 5570207763) (lf 1080963975187660854) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 131954281152576) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 828753600967917590) (lf 14966972615) (lf 14966972615)) (lf 1941693)) (node (node (lf 10805780629) (lf 1117019160485757030) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091735) (lf 139654620758136) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520355377184) (lf 8191246172719034187814) (lf 193520355377184) (lf 193520355377184)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1053947876390813760) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 828759097586614280) (lf 175926223028256) (lf 175926223028256)) (lf 130307900137643)) (node (node (lf 647185) (lf 1035911486239457304) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 139650057355316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614661) (lf 7453340366678639755276) (lf 114912455614661) (lf 114912455614661)) (lf 16175177937)) (node (node (lf 10268876947) (lf 1116998268757737483) (lf 10268876947) (lf 10268876947)) (node (lf 106114751783085) (lf 8855473088855513284672) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 8191246163922941165590) (lf 1728595) (lf 1728595)) (lf 140203773386943)) (node (node (lf 14698143899) (lf 1144000077460652056) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 1117021365079048298) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 936857586492899398) (lf 1876069) (lf 1876069)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 125358956576868) (lf 15369281699) (lf 15369281699)) (node (lf 9445602263833815416992) (lf 7674737322161552801800) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1080994218402152620)) (node (node (lf 1433735) (lf 128653330300939) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 9371846809433940754486) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646729) (lf 7674584206371291693076) (lf 1646729) (lf 1646729)) (lf 1728691)) (node (node (lf 30238650343447) (lf 1785995) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 1053962172994764872) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856248672278) (lf 882806692772347936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227907)) (node (node (lf 2214846491) (lf 8412580072309605793816) (lf 2214846491) (lf 2214846491)) (node (lf 12819341467) (lf 9372063010803357253738) (lf 12819341467) (lf 12819341467)) (lf 56631493189671) (lf 3391789))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 981890283426283564) (lf 30239724199971) (lf 30239724199971)) (node (lf 1613893) (lf 7010429357724455305228) (lf 1613893) (lf 1613893)) (lf 140203907735787)) (node (node (lf 5436219409) (lf 12080021515) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 1117012566570106934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 7674737328758622568468) (lf 5436465223) (lf 5436465223)) (lf 17114783975)) (node (node (lf 13745439023113) (lf 139647037456470) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 15302606948) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 936849888569327652) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 12819095707) (lf 8855464059666025971736) (lf 12819095707) (lf 12819095707)) (node (lf 12953559197) (lf 6124994647185017716744) (lf 12953559197) (lf 12953559197)) (lf 135805726941383) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 7084274890716363292816) (lf 12215091254) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 140200686117047) (lf 6494001586253917896712) (lf 140200686117047) (lf 140200686117047)) (lf 2040009)) (node (node (lf 1206973497100812292) (lf 9060401163) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1515687) (lf 7379562419573154644020) (lf 1515687) (lf 1515687)) (node (lf 98531217821735768159698950) (lf 7674566187574735667212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974385)) (node (node (lf 12013707411) (lf 900825487650652224) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 1053947873035206720) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 7674611229068567592982) (lf 5436465225) (lf 5436465225)) (lf 1720444884563640414)) (node (node (lf 12416458905) (lf 1144050653250650119) (lf 12416458905) (lf 12416458905)) (node (lf 105015642841239) (lf 131956025983062) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 936849889374634032) (lf 7181492323) (lf 7181492323)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 119860190478408) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 855785093397463048) (lf 106115691389089) (lf 106115691389089)) (lf 129207851638955)) (node (node (lf 647199) (lf 98966516588596) (lf 647199) (lf 647199)) (node (lf 10994736874783047434250) (lf 1035947773143072820) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027399367) (lf 8191291194421656813580) (lf 14027399367) (lf 14027399367)) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 109960223178824) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 9150639008433912496192) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 909828290133966874) (lf 1728707) (lf 1728707)) (lf 1153061708313116862)) (node (node (lf 88521223397517) (lf 8412490000317058220056) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639129) (lf 1144050659424714872) (lf 12416639129) (lf 12416639129)) (node (lf 1603336999258325028) (lf 1071971072872398928) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 1080989265364385892) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 8191264170624869285896) (lf 5033746499) (lf 5033746499)) (lf 69826572574823)) (node (node (lf 1695919) (lf 11543830572) (lf 1695919) (lf 1695919)) (node (lf 1351106279510409228) (lf 126456051843126) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175328513094792527882) (lf 8191102047635353419796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147495)) (node (node (lf 84022336846697872777953286) (lf 16107233392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 8634112164368642523208) (lf 12282405043) (lf 12282405043)) (node (lf 1646745) (lf 1071957877122252832) (lf 1646745) (lf 1646745)) (lf 3449251)) (node (node (lf 2080595991) (lf 10201251864) (lf 2080595991) (lf 2080595991)) (node (lf 12013887643) (lf 6272523563778688778248) (lf 12013887643) (lf 12013887643)) (lf 16040911075) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 11543429164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369543875) (lf 7674512144379207122956) (lf 15369543875) (lf 15369543875)) (lf 132507192058031)) (node (node (lf 14026940557) (lf 1035926879670681652) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 9150639002936354357302) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 7674539171474529533974) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 126458468032614) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 99517816152213) (lf 16644784248) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699612367) (lf 828759099599880230) (lf 140202699612367) (lf 140202699612367)) (lf 3162383)) (node (node (lf 14966841503) (lf 900814493943660588) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 7674521149379438624776) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 1053936881274535980) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956063) (lf 6125039683181291503624) (lf 69823350956063) (lf 69823350956063)) (lf 16712081639)) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 119858310856748) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 6493929530858903093260) (lf 1630279) (lf 1630279)) (lf 131407411994799)) (node (node (lf 14027071633) (lf 900819990092513334) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 981894682815037504) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 7305631311597431685142) (lf 14027448523) (lf 14027448523)) (lf 17249018103)) (node (node (lf 10268893333) (lf 131956026204272) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (node (lf 1144036915530023070) (lf 936849888703545382) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326223))) (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 864779649611399312) (lf 1080963976596946998) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 17114325167) (lf 7674593206973476683784) (lf 17114325167) (lf 17114325167)) (lf 1630363545429098538)) (node (node (lf 702640716170477700) (lf 819738704125280280) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416491657) (lf 12080300084) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 7453250294686092181516) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 202317723467824)) (node (node (lf 12013756563) (lf 119859653435456) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 1080983770222166080) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540187664) (lf 891813891356016662) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 141304358953151)) (node (node (lf 1270031589404983306) (lf 819740904289386520) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 7010591510958326464662) (lf 1144046255204073558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 936853188446388286) (lf 15369789603) (lf 15369789603)) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 15704752234) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197695649) (lf 1071957875511640072) (lf 141300197695649) (lf 141300197695649)) (lf 1071985919098699946)) (node (node (lf 1302673) (lf 1278087) (lf 1302673) (lf 1302673)) (node (lf 15772016811) (lf 981890284097372214) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 6125039689778361270292) (lf 114912455598217) (lf 114912455598217)) (lf 679987)) (node (node (lf 10537312389) (lf 1080973870792310856) (lf 10537312389) (lf 10537312389)) (node (lf 132503030833297) (lf 125357748158536) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728661) (lf 828753601639006240) (lf 1728661) (lf 1728661)) (lf 17249018097)) (node (node (lf 103914654638221) (lf 8412526029114077249560) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 9150666049822886068324) (lf 12416622745) (lf 12416622745)) (lf 15906676933) (lf 3326247))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 1117021360918298730) (lf 15369281669) (lf 15369281669)) (node (lf 15235326147) (lf 5682263784414951669772) (lf 15235326147) (lf 15235326147)) (lf 69826438291535)) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 1035927976699150390) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982089117834) (lf 891813891221798932) (lf 981897982089117834) (lf 981897982089117834)) (lf 8523800631)) (node (node (lf 6715326495144419672198) (lf 17046683659) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 9372026963314640552008) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 7674737335355692335136) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 6375858207) (lf 131951596797976) (lf 6375858207) (lf 6375858207)) (node (lf 104465551409306) (lf 5903624711100845686792) (lf 104465551409306) (lf 104465551409306)) (lf 16040911015) (lf 3391797)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 10625612834976808763408) (lf 864790094971142196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11732696719620923834398) (lf 7305631303900850290696) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 16175112393)) (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 1080983768879988780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 6272586616372495335436) (lf 56630151028807) (lf 56630151028807)) (lf 140203773452463)) (node (node (lf 1543675923) (lf 100061329932299) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 125357211287616) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 6493992586751244533782) (lf 13893198023) (lf 13893198023)) (lf 2039993)) (node (node (lf 10268893321) (lf 1053967664244621323) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 136355146301546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778273) (lf 7305793449980110340134) (lf 778273) (lf 778273)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 6644080675) (lf 119859653607488) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 7305676339897124077576) (lf 1581121) (lf 1581121)) (lf 131407546245347)) (node (node (lf 139271) (lf 83571944112152) (lf 139271) (lf 139271)) (node (lf 1515697) (lf 128654940913716) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 909828289194442764) (lf 44535120453641) (lf 44535120453641)) (lf 16175194289)) (node (node (lf 29138736029715) (lf 1053947875249963072) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 9150611986836148224064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131955422773392) (lf 8191210135125922136086) (lf 131955422773392) (lf 131955422773392)) (lf 140204310388959)) (node (node (lf 120407060603027) (lf 1026906487148806168) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 1144039664308437092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 936856486981271620) (lf 15772442819) (lf 15772442819)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 125354795368534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545760) (lf 7674728314962298044424) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175177957)) (node (node (lf 1433739) (lf 14631010439) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 9371810780636921724982) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712329) (lf 8191075026037589147668) (lf 1712329) (lf 1712329)) (lf 2023603)) (node (node (lf 1237015) (lf 704523) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 136352864600136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 828759099197227040) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 846763051944411276) (lf 8855256894083166552088) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711688377) (lf 9150666050922397696102) (lf 16711688377) (lf 16711688377)) (lf 1062975421309026468) (lf 3260715))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 981883686356418604) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161633475) (lf 6272559594774731063308) (lf 14161633475) (lf 14161633475)) (lf 110621361578709332299202606)) (node (node (lf 5435957257) (lf 900818890580885556) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486564) (lf 1035947773277290550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058124478159274122) (lf 7305793440084505690132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114800375)) (node (node (lf 819742003734659206) (lf 126452897726550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 15704342614) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 855785095276511268) (lf 122060489179290) (lf 122060489179290)) (lf 3293449)) (node (node (lf 12819112095) (lf 1026904284635775000) (lf 12819112095) (lf 12819112095)) (node (lf 1548445) (lf 7674512142180183867400) (lf 1548445) (lf 1548445)) (lf 131407143526599) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 1035926880811532340) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 6272631650169745866760) (lf 12953575599) (lf 12953575599)) (lf 1876169)) (node (node (lf 1663115) (lf 105562176487435) (lf 1663115) (lf 1663115)) (node (lf 12416589991) (lf 7379517383576880857140) (lf 12416589991) (lf 12416589991)) (node (lf 98530627489893313900199942) (lf 7674539165976971395084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 1080963973643681803) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 7674593214670058078230) (lf 16040714439) (lf 16040714439)) (lf 17181802684)) (node (node (lf 10268876937) (lf 1144040758250029158) (lf 10268876937) (lf 10268876937)) (node (lf 135802505339063) (lf 125358956118102) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859683) (lf 828759099868315690) (lf 1859683) (lf 1859683)) (lf 3227927))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1116998271174115392) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 7231916385199915925512) (lf 175926222913568) (lf 175926222913568)) (lf 131407411962059)) (node (node (lf 385035) (lf 1080947482513244184) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 119858847727668) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 7453376395475658784780) (lf 13490512069) (lf 13490512069)) (lf 17248952529)) (node (node (lf 10537312403) (lf 1144019867529101376) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 9150620994035402981440) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 7674755344256643710998) (lf 5839151171) (lf 5839151171)) (lf 1153061708850118878)) (node (node (lf 14698111123) (lf 6715389545532692463640) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 1144042962843320426) (lf 12953526455) (lf 12953526455)) (node (lf 55531981545509) (lf 999907981276201030) (lf 55531981545509) (lf 55531981545509)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3260783) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 136354072854648) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 8191246156226359771144) (lf 1597507) (lf 1597507)) (lf 1957999)) (node (node (lf 1695879) (lf 136349911933048) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458404) (lf 12214517814) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 135255098540210)) (node (node (lf 47830836387863) (lf 15301640203) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 1080983770759037000) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419007622332438) (lf 891813892027105312) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260675)) (node (node (lf 2214846487) (lf 8633941001194523066392) (lf 2214846487) (lf 2214846487)) (node (lf 12819259563) (lf 9372063014101892137072) (lf 12819259563) (lf 12819259563)) (lf 61029808136231) (lf 3440941))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 109962706092076) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459205866317692932) (lf 7231790286609372577804) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 132507192090831)) (node (node (lf 9731940489) (lf 98965106901044) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 9150611981338590085174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 8191246162823429537812) (lf 6376005711) (lf 6376005711)) (lf 17114783927)) (node (node (lf 18143619768329) (lf 139646433148939) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856916) (lf 15436824678) (lf 169328347856916) (lf 169328347856916)) (node (lf 8523604055) (lf 999900283352629284) (lf 8523604055) (lf 8523604055)) (lf 3244301)) (node (node (lf 14966579355) (lf 9371972893730832941080) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 828744803935240200) (lf 12685058221) (lf 12685058221)) (lf 135805726941351) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 725166411895472272) (lf 100066027814966) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 140200686117039) (lf 828753600028393480) (lf 140200686117039) (lf 140200686117039)) (lf 1117024664420122824)) (node (node (lf 9887652990688889487364) (lf 136348502523915) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1368201) (lf 105565196386356) (lf 1368201) (lf 1368201)) (node (lf 927851487757353094) (lf 8781388846397831544844) (lf 927851487757353094) (lf 927851487757353094)) (lf 62129856716849)) (node (node (lf 14161191059) (lf 900825483422728203) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1144019866924793920) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 828759098526138390) (lf 62127843434569) (lf 62127843434569)) (lf 1720444884563640382)) (node (node (lf 12416393353) (lf 1144050653854679160) (lf 12416393353) (lf 12416393353)) (node (lf 100617327796375) (lf 136354072559702) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181459523) (lf 999900284157935664) (lf 7181459523) (lf 7181459523)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1278038) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 882806691161735176) (lf 106115691323553) (lf 106115691323553)) (lf 1071986469458690250)) (node (node (lf 647215) (lf 100066028216374) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 1080983769416859700) (lf 11745468587) (lf 11745468587)) (node (lf 1646791) (lf 828744804740546580) (lf 1646791) (lf 1646791)) (lf 974947)) (node (node (lf 10537345173) (lf 119860190306376) (lf 10537345173) (lf 10537345173)) (node (lf 11879686289) (lf 9150666030031676768320) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 936849887898239002) (lf 1728659) (lf 1728659)) (lf 1148553160883421374)) (node (node (lf 86322065875085) (lf 8486276976612030644248) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 9150621013826612281444) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 1071978769453793374) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 1117018062383415396) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 8191291192222633558024) (lf 5570617411) (lf 5570617411)) (lf 62129856897071)) (node (node (lf 7600842271574581133446) (lf 11543085067) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 128655075131446) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 828759098391920660) (lf 120410416439491) (lf 120410416439491)) (lf 8121147479)) (node (node (lf 84023517438318590189256710) (lf 16107044875) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 8855473093253559795784) (lf 1482931) (lf 1482931)) (node (lf 2039961) (lf 8191210140623480274976) (lf 2039961) (lf 2039961)) (lf 3482023)) (node (node (lf 4228112411) (lf 14630977560) (lf 4228112411) (lf 4228112411)) (node (lf 104466222563498) (lf 6493884492663606050824) (lf 104466222563498) (lf 104466222563498)) (lf 15504007367) (lf 3244337))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 14631141420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369576645) (lf 8191020978444014092300) (lf 15369576645) (lf 15369576645)) (lf 140203907735759)) (node (node (lf 10805715081) (lf 1080962874132037643) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 9150666024534118629430) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 6051252714582900473878) (lf 7449731147) (lf 7449731147)) (lf 25233924214)) (node (node (lf 1261025489527685128) (lf 128657491288170) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 846777897163571364) (lf 17047437438) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140202699612319) (lf 855785095410728998) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 1318945) (lf 11544002604) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 8191029983444245594120) (lf 35738356211759) (lf 35738356211759)) (lf 16175128805) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 2214797329) (lf 1080958479038808108) (lf 2214797329) (lf 2214797329)) (node (lf 69823216672815) (lf 6493974564656153624584) (lf 69823216672815) (lf 69823216672815)) (lf 1974503)) (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 1026940573351444524) (lf 15503581351) (lf 15503581351)) (node (lf 47833655337027) (lf 828744804203675660) (lf 47833655337027) (lf 47833655337027)) (lf 140203773485263)) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 9371846814931498893376) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 7674566193072293806102) (lf 14027448519) (lf 14027448519)) (lf 2040055)) (node (node (lf 88520954929289) (lf 136354072682616) (lf 88520954929289) (lf 88520954929289)) (node (lf 30239992635415) (lf 139653278580836) (lf 30239992635415) (lf 30239992635415)) (node (lf 139652943691934) (lf 999900283486847014) (lf 139652943691934) (lf 139652943691934)) (lf 3178773))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1116992773615976502) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 8191102041038283653128) (lf 17114325151) (lf 17114325151)) (lf 1630363545428901930)) (node (node (lf 774698310208405636) (lf 864774700399067160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515685) (lf 14631206964) (lf 1515685) (lf 1515685)) (node (lf 1646665) (lf 828759097855049740) (lf 1646665) (lf 1646665)) (lf 16175194349)) (node (node (lf 14161240211) (lf 119859653468224) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672337) (lf 1117012567241195584) (lf 62125695672337) (lf 62125695672337)) (node (lf 131955422773448) (lf 936849887629803542) (lf 131955422773448) (lf 131955422773448)) (lf 141304358887647)) (node (node (lf 87421711769747) (lf 864776900563173400) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 1035953273251348580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 999903583229689918) (lf 15772475619) (lf 15772475619)) (lf 3277083))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 16107405424) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 7305766411889671651336) (lf 141300197630113) (lf 141300197630113)) (lf 16175177963)) (node (node (lf 1433745) (lf 1277963) (lf 1433745) (lf 1433745)) (node (lf 15771984035) (lf 8633941017687197483062) (lf 15771984035) (lf 15771984035)) (node (lf 1646789) (lf 828750302298767380) (lf 1646789) (lf 1646789)) (lf 1666396739890462770)) (node (node (lf 12147990677) (lf 1117002667811340360) (lf 12147990677) (lf 12147990677)) (node (lf 12953460881) (lf 126457259802696) (lf 12953460881) (lf 12953460881)) (node (lf 1613973) (lf 7305658338692754096160) (lf 1613973) (lf 1613973)) (lf 17249018049)) (node (node (lf 720662262378037388) (lf 100065759117336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711622837) (lf 9372026978707803340900) (lf 16711622837) (lf 16711622837)) (lf 15906676901) (lf 3162411))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 1117024659453182064) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 5903624713299868942348) (lf 13624729795) (lf 13624729795)) (lf 110621361578709332567834670)) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 1053942375477067830) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053955576127045770) (lf 936849887495585812) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7986798679)) (node (node (lf 711652314142883974) (lf 17046790270) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12282388627) (lf 1785942) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 8191246169420499304480) (lf 122610245001371) (lf 122610245001371)) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 136349643374616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1581245) (lf 828743704423596040) (lf 1581245) (lf 1581245)) (lf 16577781959) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 88521357631641) (lf 12080873524) (lf 88521357631641) (lf 88521357631641)) (node (lf 96114251527134608588390430) (lf 7453205256490795139080) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1974501)) (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (node (lf 11879637157) (lf 1117012565899018284) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 7231817308207136849932) (lf 56630687899719) (lf 56630687899719)) (lf 9372026984762366017742)) (node (node (lf 1812111379) (lf 119858982346806) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 828752501456273430) (lf 14966972619) (lf 14966972619)) (lf 2105581)) (node (node (lf 12416393367) (lf 1080989262411497483) (lf 12416393367) (lf 12416393367)) (node (lf 11437512780695877238806) (lf 139653681234026) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376005665) (lf 7674728331454972461094) (lf 6376005665) (lf 6376005665)) (lf 3293461))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 1026926278626541632) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 7674611221371986198536) (lf 35738356162593) (lf 35738356162593)) (lf 131407546245291)) (node (node (lf 253969) (lf 119856969080856) (lf 253969) (lf 253969)) (node (lf 1450121) (lf 131953475846196) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 936849886958714892) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363537)) (node (node (lf 1243006692703223812) (lf 1116998268757737479) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11216124835161333678096) (lf 9371972915721065496640) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360086160) (lf 7674728322658879438870) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 140204310388927)) (node (node (lf 14698127515) (lf 1035913686403563544) (lf 14698127515) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 1144040763820064870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 999906881764573252) (lf 15772442787) (lf 15772442787)) (lf 3244321))) (node (node (node (lf 9463472261) (lf 3441003) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 126454307012694) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595480224) (lf 8191237149027105013768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16175177901)) (node (node (lf 1695883) (lf 125354795655268) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 828752501322055700) (lf 14027399305) (lf 14027399305)) (lf 1859795)) (node (node (lf 30238247673875) (lf 1785863) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 7305703374689027883040) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 846764701413179532) (lf 9371765728147973521432) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9150449853405433594008) (lf 9372063008604333998182) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1892455) (lf 3309867))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 7379517379178834346028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 6493920523659648335884) (lf 15235375299) (lf 15235375299)) (lf 110621361574202983892762670)) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 1053962171786805302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 7674728321559367811092) (lf 1695823) (lf 1695823)) (lf 16712130791)) (node (node (lf 1253401) (lf 131950455947350) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 16107044950) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410617757850) (lf 882806693040783396) (lf 120410617757850) (lf 120410617757850)) (lf 3326217)) (node (node (lf 14966595743) (lf 1144034162321113112) (lf 14966595743) (lf 14966595743)) (node (lf 12953559221) (lf 8191020976244990836744) (lf 12953559221) (lf 12953559221)) (lf 131407143526567) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1080962877085319220) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 6493992579054663139336) (lf 12953575583) (lf 12953575583)) (lf 2040049)) (node (node (lf 1155085) (lf 109960223064075) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 100067638165556) (lf 1450151) (lf 1450151)) (node (lf 98531217785703672605851654) (lf 828750301761896460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9372026984762097385646)) (node (node (lf 10134659219) (lf 1116992772206690358) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 8191102048734865047574) (lf 16040845519) (lf 16040845519)) (lf 2089087)) (node (node (lf 12416393365) (lf 1080992560946429963) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 126458467762262) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 882806693846089776) (lf 6913040483) (lf 6913040483)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1144019868938387520) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421881) (lf 7674638242969750470664) (lf 106115691421881) (lf 106115691421881)) (lf 131407411962027)) (node (node (lf 385031) (lf 1116976279532273688) (lf 385031) (lf 385031)) (node (lf 10994466657705893576714) (lf 1035926877187522612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512069) (lf 8191264172823892541452) (lf 13490512069) (lf 13490512069)) (lf 17248952497)) (node (node (lf 12147925139) (lf 13422878792) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 9371981922920320254016) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 828753601236353050) (lf 5839151123) (lf 5839151123)) (lf 1153061708850118846)) (node (node (lf 8043492070650799079562) (lf 94568200896536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719513) (lf 1117024663613931632) (lf 106115288719513) (lf 106115288719513)) (node (lf 195719848542276) (lf 1071965575314260038) (lf 195719848542276) (lf 195719848542276)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1035953269090599012) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 8781541966586139164680) (lf 4765294659) (lf 4765294659)) (lf 62129856929895)) (node (node (lf 1433759) (lf 810742494416699403) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458380) (lf 14631223350) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1486230763019452426) (lf 7305658332095684329492) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023543)) (node (node (lf 47832447000599) (lf 15435874315) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 1117012567778066504) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248573974) (lf 936849888300892192) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293443)) (node (node (lf 4228128799) (lf 9371810764144247308312) (lf 4228128799) (lf 4228128799)) (node (lf 12819259547) (lf 5460866824533992112136) (lf 12819259547) (lf 12819259547)) (lf 13208400242012121219142) (lf 3457325))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 40133852209157) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 8486403088396713525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940559313576148996) (lf 7305577262904345001996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507192090799)) (node (node (lf 10805715085) (lf 119858848129076) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 9150620988537844842550) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8781541973183208931348) (lf 7449747535) (lf 7449747535)) (lf 16577781943)) (node (node (lf 18143619751945) (lf 125358956118027) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 15705260138) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376054815) (lf 8191246171619522560036) (lf 6376054815) (lf 6376054815)) (lf 3293453)) (node (node (lf 12819095703) (lf 9371981900930087698456) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 7231799291609604079624) (lf 12685058205) (lf 12685058205)) (lf 131407143297191) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 864779649745649816) (lf 119858982518838) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819292335) (lf 7231871349203642138632) (lf 12819292335) (lf 12819292335)) (lf 1925227)) (node (node (lf 95118293082253) (lf 139647037456395) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 981890283963154484) (lf 12416589989) (lf 12416589989)) (node (lf 8486430125394151096454) (lf 828753600296828940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 202317723713616)) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1026940574693621824) (lf 16040583343) (lf 16040583343)) (node (lf 7583965257) (lf 7674638250666331865110) (lf 7583965257) (lf 7583965257)) (lf 1720444884563509310)) (node (node (lf 6789122479188201341064) (lf 1144050653250650123) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642742935) (lf 139652607492182) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 8191246178216592326704) (lf 15504023779) (lf 15504023779)) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1786012) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744817) (lf 891813890416492552) (lf 141300197744817) (lf 141300197744817)) (lf 1071986469458690218)) (node (node (lf 81605370723245044590002182) (lf 105563586355264) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 8486529193584326639668) (lf 11611234467) (lf 11611234467)) (node (lf 13490512009) (lf 7674521155976508391444) (lf 13490512009) (lf 13490512009)) (lf 974899)) (node (node (lf 10268876933) (lf 1026930675263766600) (lf 10268876933) (lf 10268876933)) (node (lf 16174686381) (lf 9372062987713613070400) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 8191291202118238208026) (lf 14698569923) (lf 14698569923)) (lf 17249067257)) (node (node (lf 103914386186381) (lf 8855211858086892765208) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 9371981942711529554020) (lf 12953526453) (lf 12953526453)) (node (lf 195719848296484) (lf 8191291221909447508030) (lf 195719848296484) (lf 195719848296484)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 1053968767111741542) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 8781587002582412951560) (lf 13356277955) (lf 13356277955)) (lf 69826438324327)) (node (node (lf 1187857) (lf 94563771711499) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 131953610063926) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 7674638249566820237332) (lf 129206509461699) (lf 129206509461699)) (lf 8121147447)) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 9371981927318366765128) (lf 12148170915) (lf 12148170915)) (node (lf 16711753881) (lf 7305793446681575456800) (lf 16711753881) (lf 16711753881)) (lf 3514795)) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (node (lf 104466222563482) (lf 828739306377019400) (lf 104466222563482) (lf 104466222563482)) (lf 15504007335) (lf 3260721))) (node (node (node (lf 9740205143286557491204) (lf 3539321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 8781316788803793485836) (lf 13490495621) (lf 13490495621)) (lf 140203907735727)) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 9372026953419035902006) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 6125039690877872898070) (lf 6375989319) (lf 6375989319)) (lf 25233924214)) (node (node (lf 1261025489527668744) (lf 128657491050507) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846777897163571348) (lf 126459138850916) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 139652943790286) (lf 882806693175001126) (lf 139652943790286) (lf 139652943790286)) (lf 3244303)) (node (node (lf 35736342749209) (lf 94568469676076) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 7305604282303086018568) (lf 35738356211743) (lf 35738356211743)) (lf 16711999717) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 4362346521) (lf 1116987276057837612) (lf 4362346521) (lf 4362346521)) (node (lf 69823216672799) (lf 828750301493461000) (lf 69823216672799) (lf 69823216672799)) (lf 2040039)) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 1035947772606201900) (lf 15503646887) (lf 15503646887)) (node (lf 56629748359235) (lf 7453160222693544607756) (lf 56629748359235) (lf 56629748359235)) (lf 140203773485231)) (node (node (lf 7674638256168252833928) (lf 12214255627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 12885606464) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 8191075027137100775446) (lf 14966989007) (lf 14966989007)) (lf 16712130745)) (node (node (lf 101715631349911) (lf 136354072715384) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144036915530023070) (lf 1071957877524906022) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195157))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 12886179904) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 8781397851398063046664) (lf 140200551833775) (lf 140200551833775)) (lf 1630361895557480490)) (node (node (lf 774704907479523466) (lf 900803497418096664) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1351817) (lf 125356405981236) (lf 1351817) (lf 1351817)) (node (lf 44535120453701) (lf 882806691430170636) (lf 44535120453701) (lf 44535120453701)) (lf 17248952559)) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 1144034165005467712) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912791167120) (lf 999900282413105174) (lf 114912791167120) (lf 114912791167120)) (lf 141304358887615)) (node (node (lf 10671595675) (lf 10470227992) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 1080989269525135460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 1071961177267748926) (lf 15504007363) (lf 15504007363)) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 16644276344) (lf 55528894275589) (lf 55528894275589)) (node (lf 7121298999747529801888) (lf 7674701293364533772296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15906726117)) (node (node (lf 1695889) (lf 1278091) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 8855301946572114755638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495625) (lf 7305631310497920057364) (lf 13490495625) (lf 13490495625)) (lf 2023651)) (node (node (lf 12147925125) (lf 1144024265575612488) (lf 12147925125) (lf 12147925125)) (node (lf 16174817457) (lf 128656283091016) (lf 16174817457) (lf 16174817457)) (node (lf 14094467220) (lf 7674593220167616217120) (lf 14094467220) (lf 14094467220)) (lf 17248952513)) (node (node (lf 846764701413228692) (lf 8412535036313332006936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136901614280857) (lf 9372063007504822370404) (lf 136901614280857) (lf 136901614280857)) (lf 15369543845) (lf 3195179))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 1144050655263965304) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 6051198665889813790732) (lf 14161600707) (lf 14161600707)) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 819754097288069172) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 1116992771199778870) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398212746) (lf 999900282278887444) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 7986798647)) (node (node (lf 819738705199775878) (lf 14630838358) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466531) (lf 15301640278) (lf 1466531) (lf 1466531)) (node (lf 122060489244874) (lf 828753601907441700) (lf 122060489244874) (lf 122060489244874)) (lf 3227913)) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (node (lf 1548469) (lf 7231790284410349322248) (lf 1548469) (lf 1548469)) (lf 16577781927) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 98966516187188) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732696719070564040734) (lf 7674566185375712411656) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 16711983305)) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 12416508069) (lf 9371972904725949218860) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883331) (lf 7305604284502109274124) (lf 56630687883331) (lf 56630687883331)) (lf 9372026984762366017710)) (node (node (lf 3422724115) (lf 1035927978913873974) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 128655746220096) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 7674584207470803320854) (lf 16040714443) (lf 16040714443)) (lf 2105533)) (node (node (lf 88520954912905) (lf 1144039658134208523) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (node (lf 663585) (lf 7674737338654227218470) (lf 663585) (lf 663585)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 1035933477881299008) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 8191120055436793167880) (lf 175926223028272) (lf 175926223028272)) (lf 130307900334283)) (node (node (lf 385041) (lf 1026904286984699928) (lf 385041) (lf 385041)) (node (lf 1515657) (lf 136351522422836) (lf 1515657) (lf 1515657)) (node (lf 1477224663142154308) (lf 999900281742016524) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 132507191877809)) (node (node (lf 1243022085866012676) (lf 1116998269764829248) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11879702701) (lf 8634112159970596012096) (lf 11879702701) (lf 11879702701)) (node (lf 131955422724240) (lf 7674737329858134196246) (lf 131955422724240) (lf 131955422724240)) (lf 140204310257855)) (node (node (lf 10671579283) (lf 1053928084913078296) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719541) (lf 1080992568060018794) (lf 106115288719541) (lf 106115288719541)) (node (lf 8634112179769926238370) (lf 1071964475802632260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277089))) (node (node (node (lf 10000343173) (lf 3457387) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 128653330301014) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933327044768) (lf 7453376393276635529224) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15906676909)) (node (node (lf 1302663) (lf 126454307283046) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8486403093894271664182) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399305) (lf 7305649324896429572116) (lf 14027399305) (lf 14027399305)) (lf 1859763)) (node (node (lf 47830433718291) (lf 1785867) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 119860189904968) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 855785095008075808) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195139)) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 12819341483) (lf 9150666053121420951658) (lf 12819341483) (lf 12819341483)) (lf 61029808365639) (lf 3375405))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 981884785868062764) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 828743704692031500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192090855)) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 1080983769551077430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 7453376399873705295892) (lf 5436465227) (lf 5436465227)) (lf 16712130743)) (node (node (lf 18143619768341) (lf 136348502523990) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 16643981398) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999919527894007962) (lf 891813892295540772) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178765)) (node (node (lf 10671579287) (lf 8486529178191163850776) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 5903633718300100444168) (lf 12953559213) (lf 12953559213)) (lf 127008828350631) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3490121) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 864791194482769974) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 828752500516749320) (lf 17114341567) (lf 17114341567)) (lf 1974473)) (node (node (lf 9887652990688889487364) (lf 1105931) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508041) (lf 981884786404933684) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768226848774) (lf 7453205258689818394636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9372022478413690945710)) (node (node (lf 10403094675) (lf 1144014369970962486) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 119859653034048) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 6494019608349008805910) (lf 1712209) (lf 1712209)) (lf 69826438225983)) (node (node (lf 10805780617) (lf 1144042956669141003) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841255) (lf 128657491050582) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181475939) (lf 891813893100847152) (lf 7181475939) (lf 7181475939)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 13423050824) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 8191147077034557440008) (lf 106115691389105) (lf 106115691389105)) (lf 131407411765419)) (node (node (lf 385055) (lf 1143997877296545816) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1026940573888315444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 8781559983183671934988) (lf 14027399367) (lf 14027399367)) (lf 16174948529)) (node (node (lf 86321931657349) (lf 13422362635) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 8855491103254022799424) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794259) (lf 7453250302382673575962) (lf 1794259) (lf 1794259)) (lf 1153061708849987774)) (node (node (lf 88521223397525) (lf 981879286967664664) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184567) (lf 1144046261378203760) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848542244) (lf 999913478834339920) (lf 195719848542244) (lf 195719848542244)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 1053967667600113764) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 7674755336560062316552) (lf 5033730115) (lf 5033730115)) (lf 69826572574827)) (node (node (lf 1695903) (lf 900814492534374444) (lf 1695903) (lf 1695903)) (node (lf 1351104630041640972) (lf 125356540198966) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1486246156383641610) (lf 7674593213570546450452) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 8523817079)) (node (node (lf 47832447049751) (lf 15704342539) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 1144034165542338632) (lf 3691405331) (lf 3691405331)) (node (lf 2040009) (lf 999900283084193824) (lf 2040009) (lf 2040009)) (lf 3318163)) (node (node (lf 6375612447) (lf 109961363914776) (lf 6375612447) (lf 6375612447)) (node (lf 12819194011) (lf 6051162634893771505672) (lf 12819194011) (lf 12819194011)) (lf 13208400242012121219110) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 9371846803936382615596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495683) (lf 7453151215494289850380) (lf 13490495683) (lf 13490495683)) (lf 140203907735783)) (node (node (lf 11879456909) (lf 119858848161844) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 9371981917422762115126) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8191291198819703324692) (lf 5302214727) (lf 5302214727)) (lf 1144050661371723958)) (node (node (lf 1261025489527685140) (lf 125358956437604) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 16107913328) (lf 169328347742228) (lf 169328347742228)) (node (lf 8523603999) (lf 828755801064947750) (lf 8523603999) (lf 8523603999)) (lf 3326221)) (node (node (lf 14966579351) (lf 9150666008041444212760) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 7305586267904576503816) (lf 12684992669) (lf 12684992669)) (lf 135805189808295) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 1026920781068402742) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819292319) (lf 7305658325498614562824) (lf 12819292319) (lf 12819292319)) (lf 61030076604459)) (node (node (lf 95118293049477) (lf 85772108619800) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879620745) (lf 109963242962996) (lf 11879620745) (lf 11879620745)) (node (lf 1035937878814244998) (lf 7453232280287582666764) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 202317723713584)) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1035947773948379200) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 855785094336987158) (lf 5436416017) (lf 5436416017)) (lf 1720444884026638398)) (node (node (lf 1269787) (lf 774704908015599640) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1035953265466703958) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772459235) (lf 882809992917844030) (lf 15772459235) (lf 15772459235)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 15302099044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744801) (lf 936849886690279432) (lf 141300197744801) (lf 141300197744801)) (lf 1071986469458493610)) (node (node (lf 1187979) (lf 109961632866376) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 7379562420672666271798) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027399365) (lf 8191029990041315360788) (lf 14027399365) (lf 14027399365)) (lf 811091)) (node (node (lf 12147957909) (lf 1035937874518523976) (lf 12147957909) (lf 12147957909)) (node (lf 106114751766673) (lf 13422477384) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 828752502127362080) (lf 14698569875) (lf 14698569875)) (lf 17249067249)) (node (node (lf 88521223348365) (lf 9371720692151699734552) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288703129) (lf 9150639028225121796196) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789637) (lf 8191291226307494019142) (lf 15369789637) (lf 15369789637)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 1117019161895043174) (lf 12148056197) (lf 12148056197)) (node (lf 13624713411) (lf 8781650052977196253192) (lf 13624713411) (lf 13624713411)) (lf 61030076833871)) (node (node (lf 1140957193) (lf 119858310512651) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 855785094202769428) (lf 129207314800843) (lf 129207314800843)) (lf 8523800679)) (node (node (lf 100615582834835) (lf 16643981323) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 8855491107652069310536) (lf 12148170899) (lf 12148170899)) (node (lf 16644636824) (lf 7674728328156437577760) (lf 16644636824) (lf 16644636824)) (lf 3547567)) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (node (lf 104466222497946) (lf 7453115184498247565320) (lf 104466222497946) (lf 104466222497946)) (lf 16577847527) (lf 3309873))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 15369543813) (lf 6051207673089068548108) (lf 15369543813) (lf 15369543813)) (lf 140203773485287)) (node (node (lf 14026940553) (lf 1144013270459334708) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 9372062982216054931510) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 6493974572352735019030) (lf 7449731143) (lf 7449731143)) (lf 25233924214)) (node (node (lf 88520954929301) (lf 131956026171504) (lf 88520954929301) (lf 88520954929301)) (node (lf 846776247694688404) (lf 128658162139236) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610177917086) (lf 891813892429758502) (lf 122610177917086) (lf 122610177917086)) (lf 3260687)) (node (node (lf 2214846489) (lf 119858311430188) (lf 2214846489) (lf 2214846489)) (node (lf 69823350956087) (lf 7674539163777948139528) (lf 69823350956087) (lf 69823350956087)) (lf 15504023753) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p30210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e0df80a29d330c7474c47878eca22043c3812c9e1f01b40f4818702c53a9e75380768343021c08681a09e1b16ac01a4f0b8e921c4a3eac8630fa93c2602a8e5a9d1b03a47464f0780da07a40c281629e0b10ac1104e6f823e0f8a3e3ce6f0f8d3c0e02680f31cb5028e04680f5014539ee0468e7a9e031aa429644a380e2128a77fc7930fe13bf61f483de9df719c477cc73f0e711fd60818528889f20cc3fa4447889e1c3c2234ef78ae62a0a411c7f710451e7e43f879e9d43021407182d10086025a3e0c0151d421f0277ac10b02de0562779c08f03e63ba2778c1e901b51dfe0af81268987014c261427780ce09da05ec77f01793bbe1648eed809a03cc7304eeb820a141406d4ee9820a3b9e28380da8137398c04d4335866a036a3c5c8550f153b962558ee38d36148a770c0891d253b7e40587629dbb1e844064ec980c63b2276dc3b907493b6603784b90bd2128276bc4c10a513afe22c8ebe9da72ecc2b98b969ccf399c05e4e4185fe3902734c80d1037220440d477980c602f43bc887f0ec601ec0028e4286870d0c06d480f817a39a40ad477d817a1de43be887f10de1d8c4078ed3092513ae04984ea9dab01bc18680da9d9f076c0438ece9da7001c03d4ed1870e3942767c1131d9b0e1c7494ecb8072026a764c32d1c063902762c4ef00c611647624ec780c63b162558494904b20942914e499c9202f23c1c7830179103e38b840e9d8702f43bc887f0ec601ea760c06302e6056a75fc61f09b13af63bc80bc9c87390c13b4ebb828a151a434c88310d21b1275ac0631d693ae63b387da9d6f039c03fc06300fd3ad601e80769d6705cc07382f91ca13ac60318e5c9ceb10b41964e5180c639d441987c104ea003c0028e509ceb018c3b587971ce9399e733827a8fe721543f94eaf8f261e8a729c015017a394c3a747cd90661f32756c0d90a593aae03681f702c9201e4378806902b1fdc40a4e639cc602f23bdc77b0179395605e8e5503413aa675184329d4f3a541054ea58ece1dca15ac08905693a8e43a87fc9d4320cc3aa4e9f897214a243ac87710e91e063c080bc9d3b38dc1b84e9b8dc215cc38e4885910e221471d4e998a12036a3dcc0f30f711f1643f87c49d2f08b42e9827c8f7b21bc3de4e958f5a1d9e43787669d1b019c7464e9380ca02f4734815c9d230dc4747ce370df9063e027818e9d1b00ec03b477191021dc26eacdd50655029604680a49d17374c41c4e7d8112019c1168e7d056e1eec744c8810f8d399e73387bc814b03e40524e8780ce39f2273c09309cd3a160e880bd0132398e3bc887f0edd280607182d106551ee6046804d01411d5e5008a13048a29523a6c7b90f821d343ab87631026398a741c77d0179398e731807a9d0321bc4074e7f8f8220cc4094e7d845a09da73dc2c9014939e622c854d093139de08182209ceb01dc00181589ce7025c1948e718ee239be44087d89cdb024c735c50301b5399673280bc8f2721bc3c94e698f26399e437877c9ccb1dfc6fc81588fbf1d5c3ef4e63800e1252730c08d01491e3e43f878e9cbf019401e80e702e6397603b8861817a21843b147a590aa1e9272dc08d0145393672687b89cb307640ac4e5790fe1ee23d0c8810f41202e43f880a9cab1e84729c8810ef5392672487808f2b1e5442a87be9ca3056403b8e4f8f1e393643f87629c9722043c34e4984ea391e3ab87c09c8b2224425c8831095390e3e080bd0eae1e02720c22d04e938fe1948dd5817a1f5c430c87f0ef11d6e3ad88608fdf1b5c6ea475f8e7e19dc39a42398ebe1fba11bc23704721b4a1b7c12904820dba3b0c761110938f636c86fa9c771b5c38e4e398dfe0dcc71bc8730fc7220c3f1475990ea1d643fe842e8ec31d8443886fe9c6b0c7c2174e338dca12342a74e3186b20df2717c12906e538b636b86fe9c5708c401a4e298dc61c721e3c3eb02720f1a713c20708611fe6218838b0ff21fae44387ea878f0d6c1e3837c9c4b084409d81c69c470f9c71147e58fca10c43ac87fc9c470f0c09f4e21869e0dca09fc35b027e0df270fc155071521ae43586c48f3b1bac39a475d8eba1e7270ec7590fda0e2a417c887105d386e1ee83df06ce0b1a1a4c8770fc90cde1a4833701b5386601780310b5d385e11e8317058d385637481550aa1384e18982c69c231c6434e852f910a221c42d45258a4a031c2974e0f8dc60ffc1c44e0d87ba0f84048822f062a0b1a705c41707b938261bc8119029137962328de49c0f0ef41f6837a9c0b04540a44e038f7221fc3eb4e0187d20f826ffc74107de1c4a6fec0c701ae086a24dc0710935063e03580fb031e02026fdc8111bf321543ca4df78bb617943694df587ce0d6c1bd4df3819a034c01a4231846208cc3694df180e2142c24d4def8dd615f26f6c51501b537ae0f6857e844703ec0358197098e020210ec223018608726f4c5070a59379e18886949bcb024c28584e29bc707b410d45818126117c6f1457d8b02035c2be44c380d603fc26180809bc7140c2714de184d6095c01a4ddf87ee1c4a6eec3f10e25376e37e85b71bb321cc41dc8831075375e36886c903de07c41d34dd58dfa1c6c4388dd3910e22126e8c6db0dfd373e09281b49b9b1b7437f4dcb8a7214ec01a4dc98dfe1af41b84dc786461a8a6e2c23506260a2a6e1c32305a5) (ReplayFast.packedGroup 6 0x21c2817c5971bb537666ec86fc8b77165c2dd502d8d3e40ae3ad8878a0533f046e64f939f26124a813c4e30c85409608180f518f1408e16582b4a04300e404c501f83b23d4280ecec10ee5406e048831501b54066085811318c5405e2528526a02b1d3c3b2480f80ca203a809c0fb032e0202808c5a7201f1bd4369500d818e031439886928f8f0bdc19487c705690ade17b822905960ada805c69b065940260f7811d02d5401e28884a09fc7142c7f1500586b20fd41be50038c4640061fc82b307b53ffe1ea8f4a9ffb0b9407b8e609ff70d243fe4ff988223fde1b083da9feb16542db4ff38bae20cc41c4ff1867211427f7c3c506f904e609c837c9fdb09641bd4feb8e8a1c4a7f4c6570e353f9e18a84289fcb19143894fe388ca12727f0c7430e253f7e3f483709fbb0d6c1f04fdb8a6e151a7ecc1ad03953f5e1f6837c8f9f210c3e74fd585823802312c6570c493f4e2cf863a9fa31d1c3894fcf8286151a7e6c5a30b4200d27e5c5370acd3f2620b84488687022c044862486670ccc1a14fc787d21c4a7e2c67d01b53f0e37f8fc19d4610c27dfc3eb0e253ef60a2837e9f770c8c16a4fb98a6e3ede0d685689f6b0b0431e4fb385820f6a7d8c22f058d3ebe04580891f4d3eb643a884c9f570ce42244fa98e5e0f727d3c5970c4d3e9603388131d02391c741800b04ed3e8e04584fb10313e8604680f501b53e7e22e84b309353e7602c8e5a9f37125476f807a9f3307b40818ee69bf701942a6886d1bf605727cbc5a50c75113e17d842d0f02113c2044f95807e12a424a8f939dbe01e2659ccb70ba632ca783c11d1e0d3e462b18dce9d4f10b40ea8ea69f1f05941dc816a9f1b077c1c381589f17171c26284809e73191c79c4f898ec601ea786c0591cc139260438067060a076c72445f18b5a3c322f5c5eb0be21b4a7c3c5370ad93e162d786d29f0703541104f81861e0d2a7bfc46908ce1b4a7bec1e904413dee04483011ca9393672682769ef313342964f77896e12827bac4b709353dce33d87329ee306347554f6f844e3ad479bce4d04e909e679b82789edb0d641bd4f6b897a02027b4c51109453d9e27988189ecb01b40fa80da9ec701547304f61807212b403c8f5f9d4a02627aec6990ccd3d6e32286710c7d3d2e21483eb1e953d6619c87b89de301b47784f5781be00e403b4f5586063a0a7a9c6b70a593d4608981a29e9f1e140964f4d88523d2e1b083e09e93105406d4f47861e07e47744f4583f237b27a1c45509253d0633980da9e7f1fdc3e14f3d822a05aa74cc1f500da3a6279dc1650062126a791c5151e4537b618e8dec9e73167c3204f379cfe125a79ac7890ee53cce32286409e471cc47914f318a0a126a797c3710fc61fec217475382b637e43a94f2b8d663caa796c5050a4d3cae07a85288d671acc35887129e5315b42c34f2780661202792c54d02b9209640c88249e470c7434a4f21805e09b2757c15b1d5e068a78fc8050cd13c7622e84a29e3708c41364f198ece01ea78bc0f504413c567468ef580761e1a775c7550fc13b960f5843904413b3e21c8ecb83320882176c11502c50ba6176871105d13b26398831d08513b1e0f58220906303d473046c590621b12760c76700ed3afe01d8ebd8f0e01da759c64905dd3a5e400843088c3118c23086d28e4f0c7439384289ce7038c02182d11ce53a2608185269d0b12ec25043ab82e63962051c05501450e8e1d186cb075539f673f84949cf30e0c1168e410f763a2415c4e73810a39ca04dc0850135390e0338e429ccf019c7334e7581c23a1272fc0f11dc9221e17c8ec88e9b01a43a6488383a6397a440c2fb1ce921fe0458ebe90ef0c14767486f80d23a5a436c4f91cf121ae0e98ef490cf01c4775486383a63b0242cc1d31d65215e2788ec690ab0214765484f85fe39f203dc06300f501de031807680fb018c03e407980c601e213ac06704e90ade04482b68347021c0d1449580d2125204bc085012d124e0348492893301a424c449780d2125a13cc06704f109f6033827c84f7019c13d415d80ca05720adc06502b50566032815889ab022c26a44d78116135a04cc08501310ae604482b889b3022c26c484590ee21aa41ec87710891fb643b87ec906f21dc41e47d191061f423a8c86f0ea11ed643787b48f1321bc3c4481990fe3af23a5c87f0e95200e43f88189003200c40047e990061fa20f2c83703c920d641b8834906320dc4184817906e205a424c863109d211e4318846907f218c41f4755910e1d52421c887109120ce44388428fef1fdc42c482d8fee20b2404c7f71011201641988568f6f20cc3db47af90aa1eba3a7c8810e9d1ece44088048f5322043d946c590da1b123aac8670d8907963d481e4802b1d5400a47538ea600523a8c75100291d3e3a780148e971d2c00a4ea781ce018c7534e4180ce390272cc11300ca3962789c1d103413b662828ed8827f0f9c09f4e178122385a709c0911c25382602d8e089e23040c6f444e38126138a054c08d0151139604984e489d3024c274428b80de0a2a163c091058d1276038849c82c701b40b1416980da05a20b5c06d02d5020603580808143023405040a7811a029a0b3c06d02cd059603681649b9f023c6e741b5811e06d224fc071093d128603884a09be311946f8422380a6088a6e2c06f1b89)) (q (ReplayFast.packedGroup 6 0x1b4681889782e2331a334c6d70e310e1628e86b500d601c4629889700de307c0368bf70a32147c06980cf00c2009c5f6816d032a06645f48c0b0216074c5f885850e2a2ff4732877b0f060e141c3881b0fee31143988c550cd219ac30e85991c6614cc26a84e5189d2ff6037807100d6307c183830518aa1cc46224bf180d601c40368bf703a6042c0378c1f101e0bfc1828c2b188a0f5c7578bfc97db1294301855e909f089c85946b58a3a256425384ab0a32147c252860301a6033c036806b00c2440c3a3873f0d4e1ad44278c0117e216146208bfb186e157c0b6819503322fb4608810b03a6225c60c8c5f05fa399260cc0d1019e0e0c21490d497e3033c060806f00da01ac0308c1b184a2fc46138c190aca0bf4610808b08b21354411878303a63b2c6014c01894a147c28c84ab094e440c39f86a70d6a213c06980cf00d6161462685410ad1213e30180d3019e01bc036806b00c2160c6208c25189a2fec62f8c37060e213c600808703b21dec3d0855f032a06645f68f131821213e035806f01a6033c2c18c2518be174c183806d17f6180c030855f02da06540cc8bed1822425408581d318b2022c4278e65185e0f5c86a5103894e12ac25280d3019e01ac8818c3b189a44642bf511b882e1cd288cc6030a6e151c88bc1950abd42de0698027216d445622c84d4a08b07648225103894a440c389911387d6230a888c7e306e1443e2ca85b4a21309142de5103804e005c87ac5c30901430606780c102da08848754f3581323cd409650b78c8a13924b6c899101d180e06780c100d642dc4b6870b220612942ad8221221212ac2538c3b0a8a43ac87a8603218144262ad870b21864422886d0ff18793e6e00980051f35442e2ab88a692db25b485b855b2213186430a90f5114d441e0358c3a97cf01c45f384ab095a33aa5f3c07100d62fa42538be6a1d701b403590ea92db01b4385806f12da10441d1496d8e1642dc4b69103095612b4038806d1a4636a40b891058a8a338a881c557126925b62ab896d1206440c49c496d8e1642dc038806b0a3a25b488189110c06243c2468c3ca2070554881496d8c2a25b2881c70b00da01ac5f951018a3a24420a6c151029a394a87fc4ab095a36a287ec7631016124a87dc64f1bfd43e62558db2a1ef193c38950f58a3a22ca879ceb50ec609cc40c4f2f869e3cba7cac4551f293bae7758370a1e33f7c7fa50ef9d720caa3d9c7b308e5438e36f86591c2142de06980cf216e161487150eba1d243ac5f2806d00d643b60b78bf2a1d701b4874806b180d43a6874817302ea32ea874ccc521cf05c4680479584fa1e540ae50e582e23492871c70b0aae43746db50e182e6355a86fc0cf018208841f8821aa1bb034c0608526a1b7033c060822104360fc406986b30a59435e036806b17f6435c60850d98796088286bc16f17d94356036806b17f60e1c62450d39882349c0b88ce6a1a301bc03686ef219f0d841d450cd9002223a865c7e306e542ee82490bb103143260b98175197942de38590b6a18f105c1f2844ca18b01bc0368421217b0d841d650b78c32156c06980cf018201c4036806b0c0e18542968d251b6230fc86090bd02e233942a28dab044212a485b893902aa240a861c07100da01ac6918c3d02e6354a860c8b1114e123445550bf80de01b41ac83a8a17b01b40358d25187e05cc6aa50bb87f60e22719c6e50d8a38ca85cc0d301823c0285bc06f00da10641d150b58ed220442558493000e01e2859c2f91c851d363a682768ff307640ed87f8a1631b34368823ea15f0d84856c3e907b942ae0f790a983160592853c227214b0c1c13b48299e3220a2851c04d01e60202850c4ef213f1354239909d900e207284dc51309393dce39f8f72a133035c06381890441425e06380c50e621a5a84ac45f09c5424e3798734a1230bf40718e82985b02240438c2d07ae2ffa207c1e30612103a220c43908820f6a847c46d0da505fe0bf81649bcb15946f2508d85fe09f2757c1d9022605bc757484f8116187c1168e4304ee213c3e183250fee199a7e0c20710873f0438047e190861f827fcc3e51ff1422e03681650052036a844c873107616d2843c3e50e2519de33b90858de21cca841c6c106e942062cb85b4a0af1bcc20c9056a0ff07ac80d4f638e2207247b181c6a0fb0d7c09a837ea0f719542cc8620a0f30ffc218507780b202a283ac449063e1a7a839cc1b1afa12a46bf50719aee360430f8d86a0df20dc42f506d8b2e16dc7efcfdf108141ae04680910c9e099c1784e4d9c9a01ea3afc6f10ebd32861688ca0a0d3024c047856aa0cf374c38d50658c82190c3228694a0c7194c38d5061907e1f9a82fc08d011e072a82ec4fb0cd620143c0505b8b2e16da70fc6e91c3d4166049808f1f0d415e3a087368bb3176436950558c9237fa829c6dd20a5387670e888aa0a70e2c37f823910f9414601c80791d4a2152827c08d011e07227f8c845111508f61f78ff0847708ec11e86d2a09b1b4c11e83e0a097022417b8780814b02941fb8e5a9cd313dc22c84991cd21362824c067044e1d2a823c4fb08b2174c24c50458226203a821c08b09f22062820c30503c63a0a81fc0f705ba398281ec6df0e3540ee08081eb01b540e6080903783da036a81ac513094140ce43a8dc8a06301440404885910a) (ReplayFast.packedGroup 6 0x6f417c80ed03a605b403580611896311c0248c5d00d630b262ec10b186720647a747ad80d6034c06784ff09fa317462d87ab8e621612244c7ad0f561e4c40c848902b5256615580a4837b01bc0358c33183902de28c8be30f6a02940cc816d037a02da3c3c0770076042c3c341bd81ce00ec0de8076816f129425484ab0076042c038806f00c231646a389591932021406f82a51a82089c05b8eb5090a40524acc959054a35024acc06f1a8e00ec74640b7844e021406f8eb50ec61e3c72b904902b6121c05b82768d6b1cfc38940a58f6a02940358be3094a01b435a8bf30956437487246b58f6a02940b886b500d61ed409480a521d605b45f184a5220e129c86d8c3e8d6b02943da8129218201ac05287b502e2129486e8c3f004e005c24085c3014a05b43da812921d6437c7e8806f00d602943da8171183604a4875816d00da437c389843f074630e41c39100814b01ac05284a50f6a01b45f9810b0a3230fc5f184a718761ad43c88e4b004e005c24085c7182e011c09646b5814a01ac5f18519187e1ed40368bf302162fa435a40a59cea039c07480df17c612ac25289591b3232940528d4a92b3129406980c11ea612940388be30956256473a80df195a1ed40368d25021601bc6c1803b054235c4746c2270182009c00b84811cc204b42d882c90f1a3a1e3db824a9ceb1ed401d80770eca14643da8be3095601b4692810b1c9600ec0964be983c215340ad4be397d22f8c3da806d00e2348c0b8810b094a00ec86e8db101d63af26bacea30e01029606980c1002e02947954be99aea2fa26a6c323086535160e1871297d301c473a8d5317d20aac6a64be98f6a39d45f1807100da340c085812917d201bc78a8d449ceb2f9c28c8be30f6a01b40388d2f021605d40738ebe837b042c0ba8ef48143030400b81bd014138ce02080e101313676020812c99e31e243d14cbd88e23f6a050c3e901413146366854697c71464035807118a230f45f1819918162f9e2c6838497c701ac03884a5019e03042af860321ba31442c690d918151ed625280d30182149c3da8be300e201ac5f38c3d1876129c61f4cbb80e201ac604cc09181e129c6054be78f6a2f8c65d8be69867129c6114c059866129c61a4bf5855630125f5c06d00d62fd42538bf897cf01ac5f38bea985740ac34e47b581a61ed406090168f6b32f425687b5094a01c46d88cf1032a30aa676c38710b133ae3b1807699af0b4404b4cbd8f6a2f8c0388da919d632ee3858195189d226643c87008f6b12943da889918571c2c2af4bfd8706399a44cc4ab17c6129406980c100e230aa3dac4a517c612a42558bfd02da065425584a917c61ed425280d3018201c4037806d12b234846be852911321adc6ca4c2b8a4e25625fed0dd19d92f8e252854517fa32ec3da80d3018201ac6ce816d0332149c6158be30b1a2faa615c06f00da12ac65e8cd7113230aa6ceccbb0e16313a663c3e706fd2ff665d84a50f6a033c0608071004e005c28c854519e2163428e8cc70332088486f844317fa12026bac70b094a06642af4d5f844e09d2662c6590ba9205e32c83ff207912be40b84ae9977357c03584a50f6a034c060807100de01b42a28be519c632ec66984fd03c215346ba8cc50a5a436c35b816d1132336a6bac06f19a601b465d806b17ca034c060806103f605cc0ce889119ea3d4c66d4d5f80e201ac2a28d5d97ca338c2558ce4913313f403081e10a9a226467ac0e905f220644078763000601da677c22d1c8533a617f8e86910b22147164cdda1ea1c4a66ac6dd19a33a3c7104ccf835a0d841ee4cc98de64312660cd550956354a62ccd5d0956357a617ce4f10c52fb637d875510e11ed625280d3018201ac1c287b517da149c5f54bed8f6a0e145f6806b00e2129486e8c5097db30bc5f64c4f894a157a617c3850f6a129406980c100de01ac0b68195187e306c29690b91886174c3028c2e902f205c43d4c01855630d23dac4a51802313c3da4c55810e39d2627c603222d313640d87ba988b0c147684c378e8e421a617c8b10276233a46cc7e306ed1ed61c284a501a6030403887b50a4e33c23dacc01070a129401380170952437467687b509011f6e06780c11d951ed60378cd7019e03042d885c719a200f411388d90592092c3da87a90fb61d941558cdd01d20be419480770856081c0b682211991236606080171cc231e446c82d118570aac66e4c278332437a610c0391cb930061c284a501a60304600852719c9306669081731aa130062a28071094a0e1486e89599b621ebe2548daa8a33129486e438580e201ac35a8385187a43fc882838500e21ad40358c3d00da348c28f81710076042c3c3806b00e230f401d806d1a4605c403b43858d6a01c4036838512b234c21c2c51f0d6a0e146008bed033205b428c80d3019e01c460c8cf30afe1ebc0088003022633042b28cef09aa3b0440e47af80e2331c3d78eb5054a333a3d7c1d300de01c466a80cf00c21d8c3b4878f0f3e1ebc7c681590346082c6748383198210ac764856519ea33bc1838fa29833147c35a838517da05b4085895900de01c46c8803b025a1e2c3b48eb51d1a35d414e8d9c92b3129428e8c0101a6033c2bf85850a6e151c8898027002e2564240873f17f930060ca8bec97fb1c4c325895897e3170c3894be980e2))) (q (q (ReplayFast.packedGroup 6 0x45263758732a28f09148a2c34f06e1343e1f58d0ea11f11ac847514387ca3faa8a0c5990cba188289fc3e506c210441ee513d8dea313a89dc027120544e602b8e5a96371b6c58d47e18fc2189a35cc5030a1e1ae289bc53f036615a289ac6cb1c1544ce21086f30e6d44c61b09010a25f119428584e49d2f3a5c447512d84ba0baa7e9c45f1fa53d360da8f4c98b7316c39b512b86c2107c1ed51299c020f6c0f881b49d3b0d3c74e46ed8dda17e25afc3ef16bd236646c86fea24f1b043135125826600d2891c1a9039538de71b8700a2430554829511f8a3a35523bfc1310efd447606b8428a23315cc5c9511787660e8a889c3ef1fd5441e42688372101441639e8f8aa207009c4a34945804e2512880c027123143d61ff9028a1cf0fe41c450e59d521bfa86fc33d05e5437637183ff0e35083610680daa1b7069c0e450d58842435286cc5990db22fb286ac6f30e75432637885f8a18b4234805d00b111542e632c87eea16b0e9c855c1ef023a06d2852ce9d0e013e4620b8f908d27143c34950a190ea1c02848c51d0d39423636f86590e312d6e32b865d16b535d66ba843291b32364439508981e22092835c33f05e53e463a08f90a09712342ea5041845e172a5afc33905e52d665ac8b5ea077195c3f746258c4a195c815c849111a1c6a80bc2690b95402e43a8e2c9fe7196481e47b583ce036a1a0c3410f693f4e12e85ca91d7009c4754fd19f5a38f27cdcfad0c49268610389a09f231ce439b86f118013e2e3758736843f079c10f4f7b862e1a4a7b0c05f1f153d4e0ed8f7a99af03b466b4cc58dbe33127a7c0eb21693cae22b90a09e2b02148484ef581e2402a768c067208137ee0f08dfa9cbf13d472f488781d2221a5f5c08d17d509c632482709b3b04346ce4ecb82ea439a764c1dd03453b0607280989d7f0c3c81d4eaf83da1612440c0e51ec121fe076888090df13dc43f4303860621ba436c06910d91d8627787608a3f07cc28f47ad83e61eb209cc3f5027105fe0f4817e9d4704748554e8f87fe38a2746c1f91d9121ae032886a9cf7037c42a4e0b87ca382a625c7411895311e1ad8c469ceb191c7e94e1787e641aa33bc73f0ced384e0f98f909bdb18d470b479d8e7a1e7266ece5b00b233726a0c63105c634723e7c64b0d321f3c4a94d1d997634747304d2d89ce139429b845f0a8d347600e801f058e03642724d138ba61d32687c1ad19f315a436883e099bb007c02a8fdb09d132ee06280c7058e00cc2724c998a2a0c5c06d4c5d8a223e7a62dc6cb07b5315e12282d68f9f315c042808912b6236c322824512ae0b5c3e78fae98af19344ad4c4f86c20e92625c4192125311e1f383da986b05cc62246a38d4640ac3804c2d81d21d32613c6d1075130367278078980b0d6c1f383dc9803143c18b86370d211d367cd874c97ff08b48464bf98dca1b6c3708bcc96bb2d645ae865516c12d6632c865716b12fd61f082db1c192fae03580f31bd92f9e0c584cd21452f8e113830504e92f8629b856892db1b4c23089598b5200d2449c6d707091f3622e8f308f6b1d1c35c476188ae1352347c42907ca0f82346c5e12135133e07f84cf010108d611a8e128a3f14342b285828a3307d421444c98d1a0364347427185820baa0dec5951fea19647f940b780a6132404040a58db2165484486fc8143174c852402780da01ac05b80a517c612940138017014214641388bef21ba06f466e851e84e301b425280d30182009c00b84ab0a4e147c1388d048a3302dc0528be30f6a1464252817501ce12ac01d806d01a603040378027002e149c28f8d13090216c42e382ab1a1e34741138eb50eca1dc43d48cd7049639ec644451980d602dc036851917ce2fe2050c0a5184e01b403580b717c61ed425280d3018202845f78be70a4e2fe2050cc2700da04a401d84ab0a320a946878d052192039c75a87630eca1dc43b08e5700da01bc689822705f209dc2438cd71912028467c8087021a41223b0c2ab1a39147e0368beb095212ac69640b7814a1c2c05b8c4e888715a427543858ec21c62138ccdd037b110c3ed40b797c61ed405280b7037a1f34138819900de01ac1c28be718050e165f187b5014a02dc0de87cd04e213c40cc816d021601ac4498c0d01160e1428f81e10a9a203c17c8bf491271ed45f180a5016e06f43e68be704e312940138017090206640b6810b00de01ac0308893010a010428c8c571846303c27b845903a603840968c5d0f0a1e3c3a5827110d5224e25290dd033201ac6078be11802074c0358c5709ee022c0378c2302da042c03080ed05f21224732854d070e316c62380d3019e030400b857f0b0a1ca42a0856d1cc2028487b47cd816e02940cc816d0f6a042c5f18129094a034c060806f00d6009c00b90dd09c6224c6118c0f03a6256461a87cd05f203b45f08e611cb60fdc0e3856518b613f42a6896c91272f8c4a4854d07091f36020810b181e074c09687850f1e1e7c5f481a318b615945ff47ad8aca06d2244c1d301da203a0dec51917c602dc0358959180a02943da87ad037a0be40cc8cbb01da066465d816d0792074c08580611126122410547ad80d602dc4ac8be3180a02940cc8cbb085a1f3427887ad188d1f3603580b712b22f8c60280a5033232ec3da8be718590ad615a87cd209530b60cc8cbb085a) (ReplayFast.packedGroup 6 0x14ec8b783f903f2105c2bf816b018e13b4584894f175e04a409d8f1723752ebe1b583eb1e2e469461983cd0442073473089db009a081c5d74c339e2e46940b68b7915aa1b746e69053205221cc438887d00ca042c10482010fc61fac4009145071210bc02382f918651e361c283eb0d6a1e342a38129026604ec0a191b90dd644148a491a31fee0fe421191af0da60d3458491bb86e61f8c3fd8431040e276a8dcc3850f1a46de82091b6a26b44d48d151b78a8e04a478b91a586e61fa443e8b791b9a2b528d0c41708953c5e1a78ad49d9714746e3478d8c221e325d7cecb180d1e365bc838520821b248d18b0907d62ebc1fc86b50f1938960e38f1703951e3656a9029040e1e325d7c6d10d9246823dbc13b07d6072c7a68e25003a39823c6c6dd0dfe21c43f588730fc60d3c36686c90a6216c471c91450482011c2e5870d0e6e0fe482987590712042c17c8227025a1e143c68e570f6e09dc12590d906462eba820c3eb06c21084379918d07b6069c8db82c70476469482051b788420d841ed80d9062e15fc86a51b5864610ba8d9c30b058d46c66f5857f209e07cc8cb51af8b4216746f98690a343468439d51ad8e82105c70d83df23570c5c39a51a988de00d28d3c36108421bcc86583aca2df1b4436483db07ba07cc2bf80d90a2a45bc3868734a34b14ec36886c907d610848c683db03e608d41d68f8f189d37b61ed8ded0da546861ed83172341468e3a084170e6d410636886cd22661084386904107b5468636886c90e6e0f6c386916e8d6b192c35a438587d60e148cdc53720b23ee40d6856d0a1a465c2c2503d88be1392334c6570cd13fde1b385a30da50e161c28b7a8c1f166432e900320790e161c28ff716ee2dd432b8b650ae61b8438c888d0eb62de4307869d232714745a04ff787d6466c5bc43859fee1b5c5ba8b770cae0e1436b85892325467e10a844c9c5f14c43618e2e9fef192c61b85fb07d62dd436b8b0916e6166432e86ff10e621c44258dd30c461c6c86e82b31fed46761a68370a337192c7f0514b8dea452a892c6cd0b4616848928546a05b40b471651998cb21a728cbc0d503f2386a8cac51d185730ac716519398561bfa8c8c1291c7138be7178546a31f184c2af42d587d61f4c3fe842f08660fe40fd83db039a0acc04a82d4a31b0d8421083dca3170d8421083da92db00d41b3896ca30f1474708c6df0cb215cc7085175848a444636b9110a2cf05541e58d26a2ab117c27451498e7a45227c8c3e51f221d048b34f2f864609147974e379c6e0dda89bc39d07c544467168ddb10e61b04888512b836e06d22d4c5a916ea3ee42d48a429fa319347e345a98c2a16a233ec3ff1d3516a62d4867d16f13be609d855e8cfb16a433e84e70a1e3f4477c83f9082e13a422f846b1422151c09d8b091f82276a7e8c67d0b52134c5bd8fd10c0a2ae2865c23507b53dce1b0912b022e0f827a6c3e107ba0c54163467d8b523d3427385030a1e0d0433e84e90066139c06c85030a1e0d041638ff908be11ac306854702520d047b98b7b0dae236437f824510e61f8c1b9834f14dd3dce5c286d719a22ba27a6c5a909ce13a4235845f1e9a1cfc8998f730a1e3be41fc86d509a6432c1f586b50c9a2c242a381290dfe23648aa887310fa1f8c4008373085e0d3c1658a6ea19728ac8ba864d0c9644da7a6c5a909d2117c236846b09ce035c06c84d323163d342a38129230e193486586d50dae1b74369836115c1461e5bd8a7b0dae091446c4f4d8b6200c48c3913705660fa47a6518b8b524622865c54702520fac8aa88d90566090486582f0a31318345b8518794921b5c8aa5185825223628aac54702521bfc8aa8872a1970fac2a3812903761bfc1f08873069a432a65dc6cf07b516a62d48cbaa30711c42a34cbb9f72291a2d4ccbb0b5146062388dd899773ee465d8a0c99bb01742404cbb8a6e15a40d88c371976192c3268fb9147e292436b859713f609146ed4cbb882e32ea2d4c60d0b51052e0a5820702ed16a67dc8a470b523ee489b8cdca2ff0ee489e5137947e165c4fd82451bb61af48525131891a055469150df8252151a2d4cfb9148e3ee42d48a270c9a3f1c39f8fb921be292287ac0ed109d437e50c8e2987fe373487a88710b16374c71445a98c9a3f1c39f91371f7229241b0864d07d214dc04984d311863f442d48a4099bb3ee450645a98dea44c436984e50b52031c01a8cdd21be45f629b917b80be45e602d8546a28319748a08e45207945de1b086ef0da545be8b782c6868319341a051758d7245ce18f87598eb21bf28b8c42907b545b61b083e29bb337648404fd19fa245028b5d1411c8a45b233ec73f07ca105c39c8c5b0a1e19f48b584ea9fef3fdc56a516f8b4641027fbc3f91fed45b632e86df0e312fb61a78beca27b0a1c89e516b80660b1a8b4c02f058d44ae1b083e1225606d27a6c1b51e9a0f7a65dd0b70c9a1c4438680930e72316c287867d1976036a8b3c41718b545961b08ff908221bbc1db82350749458e2b98718a2c31bbc1db83a4a2b712348ad515f836210942b486c90e6d456e8ad86fea2bb20cc438515b90f2211c2ea51598b2a1b646ed5157869e1b9c3aa51558fc6212c89383729c6b0fe471a5153868e11228a8c6f50751453e1228e9d9d3a37328a6c245069e3a428a5c2871db5)) (q (ReplayFast.packedGroup 6 0x37bc1b085bb175e37bc1ad8aa4975f44446f78361069a1b4416a83eb035a34bc7db856d0af2134c6968129175e0dcc3f387e9109221f47d38e3d05660f7c39487130ca218146e68ad8975f37bc1b0835b0da206b46978fb70af215b4696813b0af64164888834d175e0fe4890514d87d606b46198d2ea223444416c8a7ea22344446f7834d20d944466f7835b05b22aba4acc5a712b1226644c85b6a0830bec0788e3ea0170ecc78b4fdfa29a29ea78bc74722a538ee8058e9a9bdf3f7c8f3904107d63c5c36b91e922223bdc54486ff10e621c44258dd30c1e38ec54383f90dea0a1c1ee83ad1db637ba888d1e3048a3c5c88891e69e2f47a47ef8b7b07d63c5a8a6d14f15a93f7e8f191e723d216ee2dd8a7a9dd746042a345bb9a3a09148c2914d0b2e3bac29886c30a8e11c47ef85baa29b34748a68aec9dd73bac56a51859a3a46128f1d1e323d22a926e3c3231b8e163c21951e7a3ce06b416c8b78a3cf0b648f38b78a3d7081c0aa8d00a3d306b48f3c3eb07ba14dc7dc8d2f0e5e41328f1c3eb028a0dfc152837ca3af11dc2af51d5849e097c01a51d38482381a8e2c8030edd226641f8898a20f0b2c8f250cba20e479215ac2f705692fb636e8bec9e2f10843798f170772432a8b3c1ad180a0d6c1f5904d0e5e3eda833d06710b5432e1b090cb189d4596420883b1002217421791c50d3d3bae1a78eeaa0830fac01790409f171cf47c591e10afd3cae0e581910391219639e91d285b30b6479591e323ae15f45b283eb22ca156c432857315aa459c4ed4f2ba3ae478c5bd4b97848a4752432d00902ce00bc1b48f4c8e3f3a2c82d42d985aa478c5b882d923c618545bb43c7825205da16cd1d723c60f1c5848b7b16ea2a945b28a7b0b2e195c12286e10ae60c8c38c8889111a20ec3e8884b0eb616ec16c86210d4242445cb43c7a3c62c241e391e323ae0fac5bd8a7b16ea21945b286e10e3d2e5e0228f2a8e3f0d6c19186570e3e1c64350888f0b1e20046a64865864615cc2c48b970cae1a84432880123cd2e662b98b98a3cf0c8c8cb89e98ae627a2815d02b23cb165c31151e3a3ae14dc697504da09a3d32697c1ad07d63edc2b68d2f088141b6122906c9fdf0fac1ad81451fdd1e6e3f1879aa3c31cf43ce85151f15477e286857ea3bb09147fa4f87835a3e1a8ebc2d523ad476e0d691a4a3af1cf48eb51d988c212028ebc3eb23a718548e951d5869e43c28e9c6510e2547460638584a39f035c29349b7840e26da8e6c5150afd472e3a0857f0e7147260908166a38f1bc439a452b8206088406b852aa38b194c1fc879ca387009c4a151c186b604e61e18138a37f195c81651bd8ae642328ddc831237301640e551b78cae43727f3c3e11fce0f72801c3230d3d20ce419885a8e3f217442d884b1ba61c6438f86bb200530ce20b8c32a363143427251af8566188a8cdc22f2365465e10384329063071c41881caa24b195c34e500f8b3a403a859c3230eb10e261a786dd07113cf62e990b29a5f03248cb4021811e00845f8478d961a0f6a35ac6d70dba1b6457b45fd82ca0e8a1e0c5a304a2172a16ac2d508fe11ec23c83eb07820d6c0a2905f06fe095c49a912487830b543c685371f7206b42b683858a1a40f216ac3eb23360e141e0919b07d61ad42ab85250ab63c5c16a878d0a6e3ee40d6857b0a8e15b479e912f0bfa2ab45518a9f13822a54554851d02aa123469751ad89ce469e286850f2291466e1f5919b06b60514130837ea3370fac1e082d50f1a14dc82c8fb9035a15e42bd85470ada463409d84e500663d341a686cb235a2ebc1fc8aaf22432a8c4e09121152937862cc86550c452ace77c854687830fac8cd83c0888314342c243c187d611043c6838586b605141be854720be0dfc1e085390a7609ac6f080c10fb60e122e2c5731565110616a8441028a2a92220c3eb0a8e417c36885390a7617143c6837f06fa378412b826b0182034473082c7088207323c6c2d5154917162a386d107d61e3416a87490b8a1c4a8d2c3eb1c4a0f748c7c1eb038d17162e2837f15491e36305855f0c960fac16a813b0a8e417c36685390a76172c552826b027e37840cc80c1070b39840e642d5870a1e3416a85371f7206b42bc903d0ad92fc61ee83df01222c3216ac2d50f1a0fac1c28b090e822fc28b7c08f01220f7a16ac78d070a0fac16a873d17e10b563c6847b05aa157a827c0bf01920884827512587d62c3401a904183523d3278bc3eb231a06a41f5918d234e37be0d381649a3b1b7456a47b7818e15fa16ac3eb0276417c3c6847908f611fc49a8b0d0f6e06a416a8034926b009c49a42d58f1a15041c283eb0d6a04ec1b38ff70daa2de437f887516ee29ec19182d4961b0d9c1b480348f1b0fac1c286b50f1a14dc82c8fb9035a15e42bd85470ada04a409d84d309ca00cc7a6834d0d9646b45d783f9231e17f468e83730fce21245868b0f20f62c4268ec3730fce1f8c42487fb0862081c4f189e120f6277a5d7c3eb1c360f7c0628d1d044207223c6c78d0ae20fac5d78def0c063c5c7fb91b10a8e050c09980cd0a1a14446f9912508dd3c5e1f58385175e155c2ad878d208214ec8b7816703f2105c2bf80c70a8608840e690a30e162c244ed820721d2301a5d7cbaf236e0e12619c3df07ba024436591ac975f1e341c2904107d6) (ReplayFast.packedGroup 6 0x31046ab854b02e622c493688a2814b034449c89891272029492b88cb004e182449d48cb912625e446586590cba0fc44bf897b12cf1d1c7f2493981a6033c06885851272009c3648fb70ab222fa49cc0d3019e03442c286c924ae1be401180171f6e05242a384c50abd23be1fc888481a3034406780d30afe230c36586c923021594705445b80e201ac62985d318bd03463a086f1019e008c89a83e5082e316c39c90b7036a034c06890870c5a1a447e882d4814b495c22d88ef014a15c401390b7121b156449d48a7804e156449c40a58de215c4364890d12ce23249348017004605240aa80271162229c2a3847108f6029445749678d96033c01181b51c152436379857112d224342b8896912ce055445649698d923eda477c9691291116e22d88ef12d315cc4b048ef88b61b2492d85710aa715a40d688c888b723bc92b85530de624240138939069e1bc44b587410e2a15c421586d50dfe414c43c887107f2211c3f58739071a194c139845b24da499c2ca861312d1116e0f180270d7e499c27e845b092620443f9840aa4cf1b542ea45538de215c42a990b712f1154e92b857111de1b5493386ff10e21fac417855324d60d3c1c6926d8ba22fb2935c6f3121a49a637986c91f6e22ea933d2570ae21afc3618549216e1bcc36a80d3019e24346e8905310f20fe442391cb0ca6175285bc7410d92159c84390b71f2149962c4869ca4c7156447545218a423e22930c6531125497e2e988929d2b01b41c38d268417039c1058e9500f1497636a871d0e320e1c2e989150dea264292dc9890ae6259a92cc8b70ae622aa92bc02712ba180c37592558aae494e49c8573128d49464cd857312dd493e4848573122d49366bf924b8a9a3612924c6cf0d8e0ea2923c3b11be93e2601e90491f11491607580ef02f5490e2628546a02b405403d50938e7e424a920d1e504820acc17552178da6150c1bf4fb387d23eca628c64f18a2172a8d0cfb5058232ea7dac6491f691f0611387c117c506f636f81bc99af010466b4ef585fa3bd2431c16f10c543ce3a091a097d707e45f5427187d209c282ec3e7242d05fe08a817e9f27019c879414d80ca05327a7c08b20b939960328e648ff307443fc444f83aa113a73fc5d3208e39fc13d4e7d8ba639f4050486383a6484219fc4ad007e01e2001c1731e9e12ac6fc88630022000c7c94331867e0cc406d523f809e02027f6c3f31fd948f6378868b0e6948ee12c8df4a03f1e8480f42d98e6a0c5c16c83df024606d27e2c67b1f8948e62249237862240e28d0c3e5234141ae04e906aa46b47b40e65233874e0a3c1d651e7811e023405f80c923cd3d2e064858520d100861f5808f012203240658f4b004148c62d1825105020d8c11f522f8d9e1b1c1d3522d850208fa915c7a10ec917ce2f986d2a4072c3490151f988fe47e2914d05f0276413a901cdcb240600d2913c0c51f0548960f581c497f300d40d48bf097432fe45d050ed83d63f9a808c359202143a68748c0721da2f926c9c4790a72151a6b4c08f01220f82650cd93194235a2911cd9f1b5a1c5c6d752138126484a910c1f907b9487e28385849bff06ac6ff521d86160c4431e51cf8186473a90dc1ef02c948660228ec0a42f0d6c1be521583de04740b1521388be00d2908c10b02b5483e1d483a5241b07d40b247e58fca0dc2890c6d10d9e44822ddc0c30b75482e220856c8d2f0c7434b41a5834a071c0f48126a08b15348224cc19982301a903c53f0356481c904d1b10ad9481e2b3856909ca06ac6f95205835a14dc2c28568a40704cc1f581a9024e071c0c491a4a4031bd48fe86d2a3ff0ea41afc1210da50d761ae835f006947e61fa847923f147f61b18365006947ee283852699eb019c67a51f9828a47ca8fbcd851882366c69388591aad47d62b98b9aa3e741f41bf835d006946763f1919ca3e31b441d251ef8dde47a208dc11902361b4a572c6d715c947b606380d7044147a61b283a4841b084410651e7844207127e9c09d039137fe29f856897431b645d04cf987ee167c32482c10c7a37fc7e981ad19f20f7c18e873103f23d2a6ffc59f0c920b0431e864101260fdc8d58fd3035a33e41ef91131e8a25748d5865307ee06b467c83df1bfe30dc2b88f451e4617fc44991029fa70b042cf86490c8218f42878fd309c53d262098f48a3c7069c1ef51ab87ee027419f82ee9fbf3f7c7f44ac587fe1fba4e9cac513a6055458c518588e2420246bc02711ad46060d6856ca2cf03e47865153818a030c214514d84820ac2890c46f1619444622e849e8c43165c31050a58d6a1bea825c30f08513f7e80091e49bdf0914697d0a50d8222621bdd1d506f52ebe1ff842e95db0fe48144ae78caa412a572c6e10dc62b9a544c3ff1d2e43722ddc0c70b0d0b6621191ab07b50b562dd82d505b22b945448b7095cb16ec16a91e916e10b6616a85bb16e20b642dd82d507d614dc0d691e91f6e46342b6834d0af234b40948ae506e61fa443e8dcd15ad2b9629b91670b760b5455342d985aa16ec16c8b8295131b4469745bb8b7637bc1b08baf1fbe2b94576914f15112b961b0834d0da206b47db856d0a1a34b40948e390db61b745724fdf8b760b645c54baf8b7637bc1ad8aaa8b7744446f783610da216ec8a68fdf1bde0d6c36885bb229a2a922ddcbaf2222)))) (q (q (q (ReplayFast.packedGroup 6 0x1ff42ab91a31c4e2462205c14f0dd2157c20588a1116a0d3c2628e390252151c29b88ac8817157c0a780610e2a005c06980cf081615748d1857f0a6e131447e81551ba221c44178017234615c470a86c320a60fe443d86630e221d743a08547025205dc0fd844d0556112a331c7410e260fc445c459181d201ea2aec95d029e0d3c030871508161d040aa855f002e3744829887310e20fe43f1882f0e6e15c470a84c51c5d102e0aa8383004e033c060806f00da01ac11083cd21d624e46808bf31a2215141a7820703fe0814690892f007e414c182840b1e321fc222dc0272215053e0308cc91209018600b806f00da053c4a48dd110e2374c03088ff1d360fe422d90bd11cd154e1f8896688b701840a7894911fe498c45085731ba221c4417855d0d863852030c949029e034c067858500c216442a9845b02da06540cc83b9249e1fe448b445b829e252400b80610b22154c6e888711ba61be406980cf0b0a157c4b08573211a116c30b89108aa71be406980cf0b0a154c1d983b90fb6157c33186091325198e01386db00e201bc03585730c12249c45188b08aa7009c2a9445b9ba221c44178dd310e61f8c36d807100de01b42b98e9b11260fe432983090cc60eb41a687070ba6116c698854f0996077c29a8dbf01d620d40b88372906b224473247f9a4c2009c037806d00d615cc44988351a2a352461287f919b120d6038806d0ba6116c6b28d3119e61fe6073886b007630322c8c14f129201846e888711ba60d3c4b0867d0b221572383c07100de01b46c88d150b9e152c3aa4591879222aa2aec14f129215cc6e888711ba6009c37c80d3019e1614038806d00d6157c2ae86091162423430b88b28abb37444388dd31d3610142b9889310f620d43ae87eb0db605541c68bfb1a62497c27f874d248a08142c840619ba221c46e980d3019e16142ae806112c1157606980cf0b0a25846e888711ba6009c038806f00da15cc74d8db31b0a0fe492f83a30aa7243c304890280c301bc2b980611d3508262d28fb4829f009c0a792550c05053e06980cf0b0a053c46941e580da435c0f28ccb02e632fa0f2c17102ea341a0a7cfb9130902963708e1d1d35018674a8d84802f029400b81e50412180c2ae80610de625142ac814e87271b2c36481ad1f6e0fac7d4414f922a033c060806d0e0d018603080a5002e082406980cf0b0a180c0f28071029e359410385531169053e104807101a6033c2c28061014a1f6c6d94061814a005c10480d3019e161430181e5018201bc4a280610ab222d411082071a91018600b82090c0625142ac80a5002e08242ae80d3019e1614301899b03ca23f444d80c100da01ac03088b50442081c6088d071aae05c492e8155029e0f3466588890dea0e4c2a287e31322356c6b08377091e00fc3e0455d802e0824301896e8413005c104896f0dd6009c92a4209814a005c0f280cf018201b410492510de624542ae8707916a08841e691ea8abb082400b85538ab22512104c0a5002e0794375802724a6157437785730dd6245c06780c100da088492c820702aa1c1c68041e5925e180c37589330ae6248200bc0a503ca248405281e50412229447480170df21b542b989330de624041e6834f23224302104c0a511560796104802703ca243445641e5802e08242a986d503ca1bfc43e88010df20294037806b02da081c219831f079a4304094914d11b1154e379925a8413005c2c580170ae208243fc86c90aa51fe600b8573120a1bcc4b04209802e07942c486d5004e15c43648383069e38e4094854704123edc45f42098df2029406780c10ab208841e684bf1aa9079600b85710d9223d47db88b8802f005c05280d3019e07943798585123a0e0c36a86ff10fa2004037806d00d60824218842f03f60c7c8fb83931b12312442c8d2a841301bc03683f907720e8a0f2c027002e07942ac890283cb22dc0f286f10daa1bfc4388dd3004e005c7478559128d079636a86ff10f622dc4538871105e1fac43987e3004e005c0b688bd11d6240c49f8895069e451471c855103ca23cc43e880110f620d4104859101e210ca0f2c20102ae0ff43fc81e48aa3042c29a855091e7011c013807100de01ac030812d0f0a1e2c3b4807911e6153c60f8533209123ce248848f2175232e13985d6917b156400b48b7802e0294455c5592201229e4538016913b349c8708c40802f005c067889d014a030411086d5004e034c38a80cf0b0a01c4037806b114622f49028922914722144498309040e35246b28c1121ca13fc92f8c2c913b005c38a86c901a6033c44f85851f6e22b200bc6f9014a005c44e83cd1146430445548a3802e227436a812911e63344484489d8de625c200bc0a50182033c11086d501a601c4037806d00d6005c37a86f3132624cc2c288ff113a22dc10380271a0e35246b28c1121ca053c247817101d23e2471b40179196029406080cf04421be406983cd002e24cc2c288b7040e355a00bc6d5014a030406782210d96005c45088a3069e227c71c812923b503466d385d31b41005e37886f9079a1b2c011801721d6052449c80d10e5e25e60d6896987d60f7249dc4ff044e39f249cc06d11d247ac47348cb814a030406782210df2034c036857f13121bc437983cd01a2239c693815511410346038806f00da01ac6938db31b0a) (ReplayFast.packedGroup 6 0x12ac2538bd5044631ca28cc73f1fa1125e165832a872b0e54637400d895613fc42b8ec5092e003463b85750a3231ea910c18b098515862868560a4370e3c63752059be231d2332c3d30e2a031c1e7831505b62fd41a5861d0d0a1a643328c7c99df02246774d0b80be073c0eb81d503a6074463d8c7118c2318c283806d011e04742c2857f20121cbc2b183990462342a8fbc27b1cce395c0008ceaa3e3476c8b251eb802602820cdc19b18dd476e0788307095632fa331c4f709e231dc63c80930cc54646044808718d645b61eb8c628ccf0be40338e430f023754112822d100a0b246358667079e0f5c30e83d31e9945965ea82a3854631ba79fcc790b9a0be4726877909e213d463a85e118f93936000800b1c9930b63988eae90a30fac0e6451989e214644288e81092a114c0098455185a31ca28cc50d012601bc0e782fd0d3613c4333866b0c3a1c548d8851f0062318c0ed81d103b231c46328c6106320e7406d8519042e058a616c2fd0d3613c461691b10aca187463181db03b231c4630916518d2174c3338f3f04ed45961ce8825830e31ba006c00d05fa1a6c07884f100d22092885cc6d05fa03c42558cbf18d2442c8a6c28f18dd442e63684ab09e203c4633803d00f61db441687f8a2030a6463750ef83ea42ee0b48f0f831a31ba0c3d0bb18ca3c3c0c3811f023a318c0ed8c710872469410e50bb83a2318c0c692149a17118401a4c83855e31ba2efc5d308aa13fc24c45d98bbe176263fc3e921750b3e63f82cf0596320a63fcc7f059a342a60ccc19187543962338546a1c30bec3ed482981d620a429150d78a022062828c0df20a100ae01582f0a19b0764860c7a5034542f60d88c048023004424950bb9c0207c41ed50b78d9e18d434746ed8b4a1bb284ec0ff247d41e638983eb146d41960498091011e0f8c368856c92a341644a8402b803200ac832498581e2261283ac3f5028a417a624cc491d1d41be04680911d65419619e826c9e9703347a55053811a0244386870f05e141061f28d689dbf00e476f8c5ea02f353c0b98d1e986f05c466f4c15819a032482c857e97b70d846b44bd98122023c1b08e008c97192c61b4bd797b230545eb82cb17b5305616682cf182940162a086d29fe30244047842122d93f7606680cb012602448324fab87de3eaa77ec091011e3bf27d4c091011e3b761f283de9853024404783e71fb9304e4368edd1d912f665ec8c1305a230a27cbc64d1fc13e263858d009efb1b6c6ec4f6d806a06cc5f84f278b3e00c416083691f6a3ce4700850f0366138a792c09101263ce278cc64f08fe405a72dc2c107d209c417880f71cb53b9e7fa85d7048209bc1584ee38aca37aa761c6c106e13ae60d6913e9d370d0416a4e959dbe180a745c2c11ff139f617c82769ce703ac19f49ed82c600bc14549e993d227b2735c6f507591c7e38f8fe89c7f07b40f391349c4f105c8f091050f3a0f943a08e269c730f2c7d54e27a47243ca70ec5a50cfe18f2703c4bd093520fe18f883e9c0b0c8c8b2456188d615842754dbf874a0ea40fa91ff02c9369e3a083ef08323eaa6c8c2bd1c0136263298c4a9acb00747934d6181d23ad26adc67f1895352686f83749a8b03ec10d4d318a2a48da695c1f32441349e6a2864f1e192fde0318bf6981f03a407680f1181d2fde032806917ed345621682fb1ce5344e38881c8804b00cc0158025003a0fac3c6432986523ad23bfc53706c206cc3bf447588ae136484e84749a0f1b5c6ec4cf38cae188a3d6c64905820f7c1ed86cf02461eb43204cd980b638240a481b307b933463558c0099970ec47b6466f8cde3e5a664c6c923e132fe27f8d1298bf037c03d4c5389921a4428a87369893433483c4c2d8a1a4252194ceb9065130961828818896312c43e64c1188b213dc24a4bfb807201e2294c0c301ae14a24d8c503207925fe00d897e933707dc0b4499380be00d423c8900932302240438c8a93131704480498584520b2c3e3497f806212024bdc16f18dd2026404877692e326b41038a2e92cf03ec7be49619c4a07a40e34949823a486a4a3c04f1c09251607d8220927305a40b380c300360202499c50b08ca128a497c00d124f004c72149238ae6248651482071351246651a82071361053e323814e8cdb1404336491780ca019c1c64911822a059a487c1f502d1243607490ef00f52416389864505a9148e27785229203017c13648ff86b6381a47ec35b0da523d60a2900491e71b342b4856d08da46c238ecff10e3923a628684e291cf19647fa88ad10760fe442e90748b6b1a7483785b48d731ae4339863a91b313cc0f19040917f0fe413783a4917b211c44644af895e1bea452c3ed114922e61208ff4916f13842b348b591461a7a459c69f03c6101445148ad9fe63a2c7fa48ab876a084c22348a7875e38c2452c3af1ed9228e07884f31c7d20fe2cb883f109249042db48a180be484a44dc64d186d22460368bf1023a00d2435c2f9185920d60f3808f020639aa3fcc0f11dc51f6e0318ec28e0f17a478e46c38076043407381a3245601e2331c0ff00d607e4773460389ee1164249455d83c23c9222dc4cd01fe47ea205c6371ef5053e2cf863c80c319c431e40179292053c030840b002e155c475401788b6055439e80170c0615c439b83f90dd2009c1a7838b0fda)) (q (ReplayFast.packedGroup 6 0xbfc63e8c7118da31ac0598ebf01b649546328bd5161a0f5c1e78c6309ae0b1c5fa833318ce40343488c7b0bb2048463081731d6a48ac76444d798d20bfc635830518e20f5c059830718fa066c26b87f198f61e9e3988f290a7e161a26bcc6905fe31ac1838c7d0c6e31dc30e830518e20f5c63180bb02123b243d3882309ad1f367cf8c74816731a41838c7d0a1e31dc2898c7508b2145463d802305fe31ac17c8c6d060a31c405d80b501660424018801b00522c341eb83cf18c63b243d187a71046136430e8bf518ce089c3a8803d1c91130625c8f30881b13d427f84fb18f231d463b809310cd0e3e38a8c6503a60e0c06e80bf18da066c0398173020e31bc1c78c7124da10b420687f10ece0a3c93a449d831239da139ce4717fd066e90d819b098231e43e68c7501ae12b47cf8c728337130463c83ab033613cc63d8273186a2f52139c4c118f2066c2778c770f9a31d425e8df0833712745ea819b093a2f543e68c75097a130463c83ab04e621dc8808c69039e030c8188c67109e48e2606c01f010121de3e68c7501ae022c63b84651c0d127624e8c65098231e41d5910118d221dc04380010012318c0f781f118c231c40b98c0d1f1921de2608c79075609cc8808c69039e1de41828c7103ea07c49408c6118c6406403f90cd0ed112762608c79075609cc8808c69039e320c0f381eb17aa318c6388087060a1de21d5c0eb243509ce90d85cd0f9a31d40e780d704e6396424e8fe308ba31dc639808b10ed09ce8808c69060a09cc6389281250e0eaa72cc7cd097631d243bc03f0fb51f362608c790f9a31840f48c6503ee163463d47cd898231e4278910118d2019c0e7887718ca03bc72c854d18f607e40f98c7118c640641828387010e3a0c73287bd02da05cc5ea84d1220231a406190310f993c06157897a9cb3130463c887718ca13c40778003243521de2608c7909e244046348c8303ce07b40f58bd518c631ec63880eb0a9a21da724d23717a933d627e8e5918e91f365f18c668983486c8808c6900ce073c7248c7103d607d40f881f9250231946308c63203231ec0738087098233d463a8e5918de0aac3e68c6d18e60be401f8e5c9cb3140427c8c7d1cb231da67ace4918e207c4631808703d6319407381f918f607d463090192502440463481cf09fa15345f48cf51bf231b43b48eb5251d130625284c1097231cc63a803f181a2fa2724ce4924c53966232868c9c93392463081e918ca039c0f78c63010e07dc63d80d7018649fc8808c69060a019c0e786990d5221fc63e90d70fad392606b80c31cb2392463e84cb1e0139668808c69070e0c149468e5918ca039c6768f6f25154a3e1508c66a51b1e5c723910118d20e1c0e78c4517c603a4945cc67054231b2943ce4f00fd4a060f581f518ca05cc6304c35a20231a40e781f703f207b46308c71186a319293dc0e92437320c5ea4e5983d2079c6308e5918c50eae0f581f503e231941d58c609d0b486c6384e49a50a018c7248c6503d2079c0f681eb18c2318c63d8c71220231bc6349281055649ec9434e4998de392414c8c689c93035c0b6928502e63184637870b251631d407381cf00c607d4638830903de318c0438e831d023a142af84a5098a392424a528b89764a267cf90e509353a162e685d31d0a31d2943c3090e2e021c0e780d70f0621dc3fb854d0cd631d42e68e84a50b13fc27a84fb18ea31e463b9283896e37c2940c0d701861a641558c6d0d3631e493fc4cb0a5949f69338bd4a4f703a4636527981d249a293bc2fd24d10eae1d58c62a4eb3ad46335273852631ba938c0eb0fb549be0fa816aa4af00f492b526d85f60c246368c7d020a142476a419982da05640e9819918c90ee61dc8c6e9de30404778526b89de115c26c5269852a31b2933c29718dd498e6368795855631ba13ec1df00ca0e1c3ca8e831d261ef4007827c8f2b002400587949c071a6c07882f506320c546348c6b23e2319c6748e03092d422634d908886bf047c1af5261886e3a3292fc16d02e649760b18c60a0470bdc811525b8a9a422a92cc4b718f13ca60fc87310c6e3ca2195c69b0655495e637828f18cd0a8e1518c6682b720444098df91c8e056c00782768d5717343558694a4ab01ac07e80daa4a7075417d881899a3300466886a9020d0c0604483011d05494628487aaa1c34094783c4f109de13d463a8c7718fa178449949ed83123aaa267c22705f203c428a850f18f631dc267858d18c9133e04584f100d215d426788131d02391c741827503c207741c18c611e0e318a006c57500d231b4078803d00f61d8c72b800d18d20be411391db04ea31f41c185150a1e31ec63b904303c20774630900918c500362ba8c6d01e200f403d8763101613b400685cd221631f428a850f18f631dc04586030a9a31840c489ed12920e746318c7103b64382927c2cb18d500367628c770a1e003463e524581f640945ea8575007a4902845c16b18c1198e27e866318f5392622a8c72899f116427b8603092a133c63e85d3053631a2267d2451c9231840f484ce9c93153463d82231fb637aa267c0fb030a05944a481692116006c631838306220c7418b831b099e31b46388c6b18d231e4078822d1c91491606b851518f61534630819709a2059400d9012a48303ac03d523998da48de1548c6e8aeb) (ReplayFast.packedGroup 6 0x10dc4338c79075610a40328cef18d60f5c63180871c861de43c08227094a2014633866509350e4619f83910a2602cc93d866d0b9a320c5ea8cef18d6061c63085eb070e31c401883d718c6126c0438394872302cc93d866d067e17346778c6b030e31842f5838718e231f41c88667010e45b21c8cc7d00621a6c1c84697861e0c546368c6b24f633ba336c66d1e0e31e2336c03109da3dd2251c18718c2008c014819b1e8e04146388ed5070e31a219fc031067e128a319c3d718d50cfe2f58383030e31840598109003600bc06c80c709da14442858505051631ec63b8c7918d2078404583ab070e31c4637833f101e05b425d80811dca2f540b98c64867f141463c83ab030e318403284ed0a2231ec0f080b30a1631dc04588190ec617ac0188155093e12cc25e8c73067e2f522f5c0310bd612ec24f45eb8bd6144463d818718c213b40f0850518f20eac059850b18ee022c03287811c8e17342f4827b18d117ae01884bb0935110e221807a89831644221c00504e90a163d187bd045a06361c38274830f061c0c68c7d062e0c7408e8e6e831b061c0c68c6d023a0c3c1858e6e831b110c63a818d18d2061c06c8031050a128a221c18d18d2320c5ea8063023a318c0c3831918e20c4c635927b021213fc7a942a3a4f6174c42782a2879f01fc252849a831b00c40c684f509fe31e42608c74831b49ec90d818d023a318c04380b3030e0364018819b079e31d42e98e67070642ea1e7c4a3093617341cac4a50ef106360c380d9018a04746318121023e02cc0188023005202b40ee81d103b631ec6328c711e8a320c75f831918fa2f546368c69072a31d465f91db094a47ec63c41878242047c0188187031a31d41cacdf709450e462608c78865b31dc2e68932831b0cb463e80290046066c0c380db01ba0634638839518d2047463180b30ba613fc1c88c6503a2110a1c8c0dd1906409419bc575197e2f52196c19b031a31c41ca8c69023a048408f80b3079e1a5c30e832d0da618d485b8e7918d50cb61e781870bd61a5434c819b023a047c0c68c710d2e00a401180db01ba318c0598109073e0e44214842b066e31b419687d90f423b243f845eb8336047408f8121031a31c434b863318ee17342f5866d18e918ce319863707221b4a34bc3cf030e06346388121023e00c434b85cd0bd631d433684e518ed19b601480230336061c06d80dd031a31c41ca8c69023a318c05984f7088607446328c83204a15d43a68bd48887021c733838321dd0f3e01480230336061c06d80dd031a31c41ca8c6900ce047463180870242047c059810900621cb439886d318f607741e78c7709f202f43d28ec8879f18cc22143918e5a0e7c3474187830e0634638819b075631e46418bd501d2039c6368c65087612720c3c18d18e20f3c6378391030d0f3e276839518d2019c08e8c63010e02cc00d80bd0f023a0c3d28e471d020f3c63e866d0a16140c63a8c790ba647ac27680c7092a215c2528bd503160202336c11d18c6021c05984ed072a31a403380bd0f4a0f3c63e8e831d02031c0c68c710212006c63b8ec918f614442838c7518f2174c22c8ec5092a2f5425290ef02be02021e7c1090a2a0f3a0c6c11d18c6076c0c687a51c9106360c685f3023a318c0ed839518d2019c0438121023e02cc05e866d09e213bc63a8c770bd624ca336c031023e04840c6811d18c6076c04380b3072a31a403385f3017a00a4011819b09da036c40f8c7b0fba1efc1fc802f18f240947748c6518da10b419686990cda31d427b8c7710a617346748c6b0c6e135a429c6910d2a18cc39586d2903f13cc27e8c750cdb17ac92c909a8be7008c014819b01ba0eac06d850918f1063608e8c6303b60fe41ca8c69023e02cc0848023005200bc0cd8c7d031a03741d580db18f21414283850318ea31ec63b85d30e2e4304429881f0cda21bc30e84d718d5063663e85f3031917de4938498831b047463180870166076c1ca8c6900ce2fd43c188230f022014018818d18f617dc2e98c751266127c2608c77096a31e43b08c728bef1c5c059866d0c3a17da0c6cbf500623da463a8c6f17fa06344cd4bfd872a31a42e9811d18c6021c05981db17f92fd627f84fb18ea24cc63b45f398fa0e546348067023a066c5fa86f11cb213b428085f29cb3318c0ed8087016602f43d281db1c9304240d145f7823a318c0ed83f9072a31a408f80b3005e17da5fac5cd18fa047463181db07f20e546348121023e02cc01786d30b4a17de26b8c6b045a17dc15c861f18ee33bc01884ed09c917de08490c10f95135e85682c6872b0e5426b45ef853630d45ea44d78242047c017828b09ae31d42f785f70da5135e090811f005e0a2c1838c7d023a318c0598bf524ce2f5493c84d703ba31ec2838c79186b0a5488544d7860e499c5ea8c7d09fe01a404384d718692fd693e80290046066c06d80dd0242047c017828b060e31f427f8069023a318c04380b309ae2fd461ad2571cb92fd601480230336036c0ee81d118f6319481285eda072442a26bc19b02da05a2059c2f509ae31f401780b30bda178c1454877833615742f9c58518f517b6059927318da0bec74244d7a4ee02ca1e7cec918f50cce255921a860f17b42f942ffa15a08d41f140b3815e0bd408480310036008c014802f033631a4183830505f2))) (q (q (ReplayFast.packedGroup 6 0x31d40038c690ba6194c0ad8c7b0026318c01880230052066c044808b12aa31ac63b850d0aca13ac06d85bb0c724322091c00718d2056c63d801318c60cfc63a8031033603640918089011631ac63b83170aca13ac63e85870c72174c86489548247001c634818718c201940598e830f7a048c63e83171c8231aa091c33f18ea02cc2e9827a800f056c63d8007062631ac18d8c7d011202cc1868c6d24f6061c6308065063231c40ef8783104602f406c819b0afd02f60098c63067e31d42b2886f18ed001e0ad8c7b0026318c0928123030e31840598109004600a4017819b0546001c05e8c7d060e0c0c28a828b01b60e0c74981df18e21cc40d985ba817b0aa414d8bd5067e30d463a400785520cfc63a80070bde31f2003c18718c2001c0a981550552145c0ad8c7b0546004c631812502460cfc63a8065016604240118029005e066c18383030a2a0a2c40c80bd01b61d8c6fc88770e621bcc91983a718ce0a4c14b9245020d001e93e833f18ea061c63082a902b631ec151801318c602cc084802f079e001c0e981df18ca31c42078435018e0ee40d9857c8773056c63d801318c60494091802f03361cbc36985dd0516312c1dc8220886b0cfc63a840f18fa008c01485ec881f1454616440b8a1a3b8a1e7c15b18f6004c6318031011631dc28683958aca138a003c0651cca1e0c7588383102a001c14585cd10ad0aa60ad8c7b0546004c631818718c202cc01880230052066c63c8f990a0e319406d81d301fe2f540b9857f0aca31dc0458eb1007e00f46398f6118cd0a8e0118029033603741d580db0a0e31e20adc15b04334404634415b82b631941518c6d067e31d41ca8c7d0ba6061c63080b318de086407382a8843307842a6828482b70e5463e82a318da004c631833f18ea061c63081090352056c1878c71070e103c77f855c82b70a8c6368101067e31d41ca8c7d0ba6061c63081e10a9a004c63180b30046066c20583ab079e31e41c3883518e231bc63b843710da08640b6815a88170cfc63a839518fa174c0c38c6103c215340598284872b0a8c636818718c2078419f8c750a9a004c63180b30212066c18885f30606203c749839502da0e1c6328c71087604040d482188607004c631803106050e561518c6d062217cc0c38c6103c20cfc63a854d01660424407817312f60aa61548bd485470a8c90d43918ba60a12151d27b030e31840f0833f18ea15340098c63016600c414285d318fa0a8c181c089011631ac63b850f0c6e06cc27542a3830e318405981e118de0cfc63a854d0026318c0918109101e3a4c0b6817307060e1c632870b18e210e41e682a5198d0a167d2892f0931004e19f8c75030e318403280b3010e07648808c690bd231b4181927b0b9a004c63d854d09fa1e0c40a85f680270a8c63880290bd231b41428023033649ec21a80db002631f48808c69030e067c19f8c7518c200c400d8731072a13dc278866318ee31e48128bd518ca2164354838308160e421cac5e918da49ec1ca42a38bd20a8c63645e9802631f48808c69030e31840ec8087067e31d40598109004600a40cd83110be610d406d9255020204145ea8c6518f205cc2788c6f208a399463d8383070e49846384435802631f40c38c6103b2021c19f8c7500ca02cc276850f0a2a14243c18c7718f631e440a84348607004c63e818718c20764043833f18ea01940598c6d24f617a43c188150606143c28a850918ee31ec63c843588b2153419984928607061c630819b033e004c63e8c6d050a0c0c1c1910118d20e1c6388c6f086a31ec93d81d90166021c03285e90ef61e840848ec8886b00a401180db0062006c84b8e8d086a2c343d383e08bd3061c630910118d20c0c1c38c7107060a140098c7d033e0cfc63a80310036008c014819b09da13f427b80db18f631dc39890970c6e0e46586868e860731b4142910118d20cfc63a818718c2008c014819b054631c418184ed09e2198c06d902517aa2164632430398da0a8c638927b002631f40c38c6103b2021c19f8c75016604240cd8e930a9a31ec28a87aa85470a1493d910118d20e5419f8c75030e31840118029033613b427880db18f203fc8128bd519da3192142c01318fa4404634818718c207640598109063a0c5c6388c6b050a068a009d10118d2061c63081d9067e31d405985d309fe004c1518c6d24f617a41c3869718e10a8e009833f18ea4404634818718c20764084830b061e31ac638838706060e443dd4013867e31d48808c690ba6061c6308109004600a40cd801301ba0eac06d8c790a0e140c63d8c1318ed004e19f8c7509fe440463485d3030e31840ec808700ca02cc3c087831c8e20542f485eb18da0a8c0508bd50026001424c81551cb917ae0c38c61220231a4637833f18ea13fc0ec80b3010e01943c08e470ba60a748538c668bd30cfc63a84ff030e31840ec80b3010e440463485d31ccd0f3e19f8c75030e318408480230052066c06e83ab01b631e4283850318f637ec63b4395830e318404381d9021202cc0328e5487231e840d1433f867e0e442f48c688723320c5ea833f0b9a17ac0c38c6100620e1c1c88c71015a07840ec815118f6318c28883d718d633a472b8763079d0e460188029030e31842f5838718e202cc19f85cd0cda320c5ea86970706066c637839118da) (ReplayFast.packedGroup 6 0xaa68808c69001a31e414b926305f2320c5ea927b0006066c116816b02ca0e0c0b691f6852f174c14b422d801a31e41168297801231f2116c22d0b9a320c5ea9263220231a4630800d18f20be493d819b197e13fc1c884a5004e33bc2a68c6b18f6141c6f4858520361d7a116cc6124c6440463482f919062f5493d8063045a31f42e984ff072225547218e67103200140aa8cea845b00340048c78801b120c931910118d20be46418bd524f6066c8ed800d095613c463e874d0b9a08b46358091062e036c0368c61052e0a8c045889518ee185c60042a380c6206474187db0efa1d8c3de800500fe055413a429783be0a8c638422da20231a46418bd524c60be4278927b09561d342e691db18fa120c0068003052e31c418e822d054631847b2808f18c607740e88c7b13da3192151c1d903c2318c63d8f230d4e1a941e88712845b4404634822d011213c46418bd50956498c17c927b00c6000c0cd88191d061df43b187bd00fe09d40b68155030d0a5e8808c69045a02242788c8317aa12ac93182f924f6018c001819b052e206474187630f7a01fc13a816d070e061a14bcc8317aa12ac931910118d20be493d80030336077c630829304ea395c3b1807f02da0592149c1df18c20e0c4124285900a19aa13ec4ab248109ce256882908ae490432a87631006136210fd25f18c9058e0b6816283570bf4741400d98ea31a40d58c67001a31f48ed921a83570be403483ab09da000c0cd91f118fa143c28a8c7718f6022c22c8333024a1e0440c8e831c8e1d8c740849324b60e0c2219164824b075c0f08c65024a3182006c2f9063e143c63b851518f60ccc04583ab09da03640cd84cf17aa00f400687db03ae31920ccc4bb200d056e28b927b1e7d004e2cf85ca80131e546368c6f02b60a6463482a501fe2f54633803d05f203140ae8c6524f61aa428480030336132c3858013035631d40cc80090b9a01ec34887630c3a1f147c782b718c231ac4418cd1011631da0d5c5e11e3a1a34348861b08d2191c2e5400985f249ec001819b033212347c78c6102e6220c75a8009185d066611382f924f6000c0cd82771cae1d8c75a816d02e6061e0b28c608027000c0098c7b000e3dc4630415d8206056e354850924fd0496001819b024706240b240bd897e149a059c1d72085004e27e8c75097233d2003cc6517aa05cc05880b90176001c037801318d231b463780b318e249841c18e50816702c405c806f00473114634400792a2066c00383111dd1004e0cd806f016631a2003cc6517aa31b400384ed0336036c05e8c690046048c1c78012824731c42168bd502e602c405d914d18ce178c1948dc5249d02f60cd80b399da31c439884ed0b09008e398801389da066c2c2400786360c746348ced18e1000e018833f18ea004c631800309da13f427b815d18f5000e0098c63030e31840598109004600a40cd815b18f6048c05e812518fa0c0c28a80db000631e48128ef301fe31946368bd502e61222001c0bd02b631ec0928c7d06060a8c091833f18ea061c63080b30212001c63281d30006203c7808bd4800f02f40928c7d0606056c63d82a30246001c634833f18ea061c63080650166008c0148c831a6215d45ea8c6d0efa066440988151c8e1db4260815100fd066619f8c750aea049463e815b18f6048c28a801318c600c4301815d872a31da092c0bd02b631ec011801318c604946368ef318f20cfc63a800718d2174c1518123030e3184059828503a631946418336824b0cfc63a800718d2174c0ad8c7b017a0a8c091818718c202cc0118029050a074c6328c831f322f548ed8c78817b048c0038c69067e31d40c38c61016602f40ae812518fa174c13e8c71061e0c546368c6b1c0633a463c87c3102a411c2ef8c770b0231ca0aec0d90246001c634815b18f60cfc63a818718c2042405683ab24f631e463684a306220c2c0ae8c7d18d61e5c2e98272824b048c0038c69030e31840598109063a0c5c6388c6b03be0e1c77040bd8246001c634815b18f6004c631818718c202cc084856518ee022c05e812518fa0c7463881df1d99049605e801318c6056c63d856518ee048c0038c69067e31d40c38c610166174c13e8e6918e2187c18a8c6a817b0364091815b18f6061c6308109015a0eac93d8c7918da128c188830b02ba31f46358791103602f2091c00718d2056c63d833f18ea066c09183ab24f60a8c63c8c6d01b2128c188830b0afe31f463585d317fe313405e4123867e31d40c38c61000e31a40ad8c7b0026318c08480230052048c0e981df02ae31946388c83081e2f542058c7d18ee174c22c81251f3231e48ed885718da204481c843b1bf247b40cc8c6e824b031406c8eaf1bd6106c0d5821e8247001c634833f18ea0aa46388123061e0c5418e8c6d18d631f4044822d1e79048e0918303024a31f2091c18718c2048c0aa82a918e20cfc63a806501663a0c3b38293000e31a40098c63016633bc3194293891a01fc90d4123855231c40c38c6102b631ec0598109004600a40cd8123052631f4181851524a2103c3988f451cca0a5c63286ab12f60abc08342a9867e31d40c38c61000e31a403280b3070e0a4c63e83031d061d9c3de8297091a2f8c221916518cd0a5e05980071cce31a2149c123000e31a419f8c750166174c7338125867e)) (q (ReplayFast.packedGroup 6 0x125e324911284cf3f3413381aa889f045c0da4443822e079c0da444182ee1e6c71044399efe127a21ac3bd20b9103e8c98b76881b19042879094879f30c46cc84ad1b290ee60c9909c8757192416083e905e10e9641d87e3210616da18ac14106290e563388734872319d47a0438f87e647ca19fc3ed114a016c453433782820dfa199c3f7038d0cb638081770eba21ea194c3f304b2332a18ac26500050c4e018801f02910c3e049850d206d0c36386871108910c2e6928ce502e230fa183c57317290c0e5cc8bb6855307cc8ef42a39bfa161214bc6c90da20e9a149c74522c20a54224428f8b2a16d2139c5370dae3baa10fc6550d3908661b081628357193c2e5419b8ca6053a0ccc3f51f79058e1f58162830f0fc43a3890482d7191c32782d482c73edc7c38d2b0881054e32482c10c8105460a3917d000504960f3905d022e44aa083c6cf0d8e0e9205cc4f303c6206203fc0ed035501d608583870f81008e1f8844c801b013c7b5400b83e24892004c0ef1ecd001e1f688a6800b132434a850f0c81000610c8c6f00020be41558c6c8003001400090e10002320c0068005020e001c63b800b250631d2003c00918c2320c27d84f9000d0036011800101720024630800501ba03146418bd503360414080840d18f2319463e84f3001a05cc63d8c6918de49846228c70804700041c1802318d23c1c0048c61000a320c5ea8c79204a0414632885918d9008e0058c75001a3b6463c400d801631d427984f518f631f42fa8198801700246308005190613c427f84fd18f24094003cc7d000e31ea001c35b198d000610c8c8317aa002c6338227000a037400080230ec6395c13a800d0f8a000c636902318d609dc0048c6123220f5c7c981d918c500360058c67044e008c3b18e5704ea000400280dd19062f54031800d23222062011c00b18ce320c5ea803d0012318400280dd018e01dc0b98c65204a08b413e87cd18e5002e1528c6e800700048c8800918c200140808c6503a6041463c80dd018e320c5ea8063103239743b1803f00fe31cc25587cc80030024630800501ba320c5ea8c7103be0004636810118ca05cc01192690003001406e8c8317aa018c0048c6118e2077c0008e830f7a20643b18151018e002c639800318d20e1c6228e670982058c2e6807504fa3c7463a400399062f5492b81510012318463881df19062f54031800501ba000440c8763001631cc001819b1cba497c6328c6f051e054c633400b99062f5401f816a80030544638800918c2001406080030112022c000800b18d631dc0928c67045e2284639816b0ec6395c0c6914d18d105ae00280dd19062f54001819b045a01dc812821e824b022c63b800918c231c40ef800501ba320c5ea816b18ca40948808c69070e2f8c0928e5718e61d8c2629245240905ae6418bd50002002463081731d4d05460a8821882a70014063815282b305647278eb482c7001406e8c8317aa018c63c9025020a31942278c6c82a749143838c7482a300246308c7103be001406e8c8317aa31141c1800918c231c40ef800501ba031c6418bd502e63194812810118da04946398f9f18ea12ac151800100163cdc2c84125807e08b425687db0ec6002c72b82748013000c0cd8150800b002463a8163000a14440928c7a800b058c0c38c79001231d4038910118d2498c6418bd50336001463081df03b207840e98c7118c631ec632901b011e3d146358c7d0d36054c0b6800d1e0a221a0a9c00918ea498c8808c6902c6001463081df18e2066c0ec8c63011e01c40f08c7b1e8a31f40c38c790d36406c63582f924f60a4c3b587df092e31bc1528c66800b061c63c8153001231d40389263220231a417c8c8317aa000c0cd816b02ca0e0c0b682930ec6395c720827504f631ac00285cd012224cc78e80db18ee31cc18b827318f90a4e0c38c79001231d46418bd524c649ec116807f18e6129422e849a82c7061c63c8153001231d4931910118d20be46418bd524f6058c639803f095a1f6c726808b0659058e0a9800918ea498c8808c6905f2320c5ea927b00c611740b18e83011631dc14985cd1c9a12946f84293801231d40458c770a163c720b1c00918ea0a4c24d8293030e31e40a9800918ea498c8808c6924f6144c2858c7d18ee1a6c045849f0b9a058c3338c708527320c5ea818718f21d9c1168c73001212cc63a422d807e12b49204187830e00247968c7482c7054c931910118d20be46418bd524f6018c001819b1c86399c0028383070e39740b18c60830f002425b8c7482a713b40048c7500e2066c9428c7d02a631ec27984f918f231dc25b8e6d1fc619e42964153a50a31f40048c7518ba31cc0a98c79096e056e2f0903482a7320c5ea80b9001231d4931910118d213bc2568c7702b624ca004c0030336002405c822d02a33c3c0b240098006066c004838321160aa4004829318e2066c0e98c651d9e31ba006c3830006066c0b6815124b90026154800d18f2320c5ea926324f6440463482f9052e002463e874d095231cc13d87c30fee0c0c0a98e7f18ee140c4d88ed70c3a3d720a9c16d0006066c0a9818686074404634800d18f20a5c6418bd524c60be413d87c30fee0aa493d800918fa1d342548c73094a000c0cd8f6f18ce342c632812318c2078463d85071e223abc34c87150cd5) (q (ReplayFast.packedGroup 6 0x235c00b889f0d921b343689216913f17dc46b8017076222ec46b889f123a24d410384c50a8e04a419688c8928706644a0c6d10a8d24fe3278dde9207240c49ec8d70bee005c1e2895c922b09640cc49038c121be446b855e815b02b403c45f791ae005c2fb88eb828a41722fbc5f7113e235e2ac89348bef17dc0b680168bef05b406780c1044217dc48e80d3019e01bc036806b21d6430c0a282071a02235c4b781550a9a245444e83a3217e1cbc2c248d780da081c680806b00de199442088bb074642fc1fc86d51f8521061c390288ddb05141fa85470da20df22fbd0d10c2a184446b8619123a01ac42086e3004e250c49e86ed21ba22343ad869f063e181c2fb893e8ddb01c403786530cb2195c49f86ed1281210642086192205235e30c913a908321042ad80169083185448e86192386009c4818607127e184449e8df504823fd442087e9228a23ac12c8e0511ad2ff610a8fd297f71b445008bf9858a0f825fac05d23712f5632482c11faa0f7c367836103f21c4c3938fb4977314dc6e743d987b21b4a319c3e5082e45bc3194bb3879204fa5d0c57917c10676804819c973b266c4879104973710841ca47b5811e1ed25cccb99195a03c46524b9981c603946cc4b95831624e25c9c085011632425abc08f1bae2d3c2274b5387d20f6a5a8cdcb0a8d2d3e3698a018a7e14f401a49b188d640424c8c1530a1e3ed24c4cf13245601da4bdc6490b5a0afc31e4967986e30e24a3c3e905823aca497c0911931249e20b83e507b523be71e8fad1bc1190e2d584e10c8518be366862f0ad922f627a9088914f2c347f34895819a137c2b5856d1e8a1b3432148878e6a34c439b40778076039c0ba80768d4f022417b8e828cbb197435348838e82105c01148778da214e429d91d5033121b674b8ff28cef16042fc466f9d4239c450044af8a1e138a1a0c24d04b600d20c6c2270cf2063213ecd511aa6301c69f8d5519821154025827c86373714145831b029d068608f926e827b0d9c03885590936033409885110d1a1b2c09e86770e7504f609e80710ab2126c06681311be214447e580c7093e1a34798816d06822d5c3028fcb03422d4c5a88657081e37021a0c5591be2126c2888fcb00e2156c798868d019a04c409e849f095e05b443b888301ae03647e5866f06c20da444383e506820b540da88ef10d9221e71688711ba62d9456a867d1611220e7e58b7890ef37c424d8511018e1a3479881a11be2126c288868d1e623f2c2078dc116ea195c5bb41a19f961b3c368863b0c92190c207854719ee0f4c1ec8f0d1b7a34f465c81db034112be3688483173a2ee436d8877095e2eda43bc6d10cde2ecc2a384711efa17ec5d5413d8ab2126c6f885111f961a34365813d0e762dec2b98b64895f14748c184ae90df47d45dc413d80e2156424d80cd02621a346f886cf027a0f4c321413d80e215646f8849b0a223f2c2ad86d10cee04f42a3847108fe3b4c4378b9d1736341c5c946778ab237c424d85111f96127c34686d1090601c433b90850e1e151c09e847108fe21da09ec0cd161904c6098813d006921de2ad8559090201641b083d51e56294c2078d1d095e2d02437c57317563df45dc486da2de386a2e9c1d10ba50636182818c8dc31b848b147ad87d21eb2433c3f1233d21661f78e388ff313d43fc46b98c8a1ae2402c02f1009215e1f8906a90ab13dc88a43958e7e0e52006c193001912760f4849c824707a409141818302251a429c3b31b4d08ce11989889087037c5fd48298072317a412c18512cd01863228060804300b401047f78df21fda1dcc4cd0771110e0db84428cdf19143374823810a264216cc42305b1207e1f58bf890270d948ff48098db6456a402c01b240d008600c80208fef1b5c5d047f187ca30ca3eec57b22bd1f6622e90e48f9b2d3c3dfc57316ad1eae07a8f9c834306846788d9c8553159415443a180b638aa1cdc03102ce0e6c1d08f7e8f4f0b3442a47a580b2117c24047a1862e18dc7d8479b896e3cb23cbc6c9184d1e568868db08f071b1c36784388efb26bc1038a308ef319346ef475f8da21b248d185631c1516d61d985b4865b0554196474d87e20d1410a84508e5b1c2c6aa42a383da0a8a383c3f71f2d1b0e32c86df0b211aee32783ef067244b2355c24521e119763558bcb0cba2f3a355c6570cb22f22353cbcd17a619545e846a5a02e30e234bcd591a5205cc621468f810a018c06f8c208cf31eec3b88ea08ceb165484688bd198919b6320863b062e1a522c8d0670d390a3e32c828e859f16441678c808cd70404110423f858a08fa333ceab220919966a18d1102e6306a331c2b106320a2a31cc1f108510676776819c8c67105c2dac5b52345004e32380128c3f1d041f28fc88bef1654444888b107620f4773458b910a162c42145f5808a11cc4048098874b09141d245f3848a20ec3f18ec30b6d17be2c986bb20c618f22f6c5f11e6517ae6b38d6b070e34322f4c4cb0a49177e0a185452351174e0ba86c2803b0c4c2d78e19003a05222ddc6d91d2116d63a0844b089234c439a4591812a0b3c68482d11a2d161e04a82cd194116067bf849a8aeb03d4053455d8cae4792277c6711895133e3788736898313e426a427d84fa13c487e44b9839201540e3405780b6015c0e544a387d20b047938cf92251) (ReplayFast.packedGroup 6 0x331e19e827099870f94208900a997f05fc1d14cbb8186474265cc0590399329629b86d29943013c2a34c218f3a308263ec14718f932666928173187d32461b08c4f12120bfa63bc53718ed320e1b08411216a44fa640c47d1f9d31f609a803498f725241d6406d884201b2344c68b0d12036a63cc133006931de8be8f1a98eb10441d9913c81730bec05c43a9822a0ea2639c573112531c61f491a098df0d6c1de8fec886b051421a431586b60c547ea81a912052d3619a8b4c90ef138431d4683a0ea21da052c15501491a06340868301b524161b081f703e6174617f83ac872b19c432283951df61b2c36385d107b90cd619a873f0a32241451b43bf8e7e0efa636c73f18d71de4482c3eb12090cd619a8a3698d30f2c3194c6787923eaa629cc530e693196378863298c70fcc2a380c10a7614e41328253006931862f8865098bf0cbc19d80da986f1c3c39a4c0383d205a2220c1cd00b23ff219ac441082e3ea460183348663069c1984c27842a083c6f5892f035a3b7219ac44107e21d043898c370ca20cd46138ef903990cd620b8fa907e21d043898c27110603dc7fe8f631e1a050c0d38547066a1b243428734986f110461b8339110530de2208c278426157a172c41705ca0b8c44181b91db9221e3a0843b110d082e3488738807b00f4105462d87e216d2220cb01169230dc39e8fbf07d61104328862d1686309c2ad8a9f13ae29cc5668207228e3fec6a64c279fde30da220cc370dd6309c1f5855b153e275c59f8207168206b45d0918d02522b340aa8440984f0d6c0a28c27000530de62f8b4318c230dc5a54c61a382157a62fc55f02762d045d0c1ad1f723e1c5d088d31a5931362388bed9c5e2fb248ac35b1229311657383a8986f2a7c6f78a72986b03f4040496192922582619d21512c119de36686d10ced30c60f8918e984f41d40a2826504a647645a84c038796309a35cc4171f521d0401188670d72083c1c98c030e691ae620b8fa90e82008c433820f18061d7c8e587390d8e141c35c8e9a8ebf105c3a091a3239a1cd21a2c75f1f22159a092c417077a049430f90f3217a0d1410d4c2f9f5230b61a2833497f7384c0da83691bd9049620b8c05077a04948794017802e2fea5a8c01716a124be00b892e8f6b005c3da4b57802e2d5a5a7c017169d280600b8a008c67005c31943a1802e0e8243bc01710ed221e00b88868683005c1a04131802e04c244ac0171129229e00b88a6984f005c71345ed802e17b22efc0170bbd0e3e00b838e84cf005c133430f802e0c3a4acc01712b10e4600b83909143005c4504c21802e4802609c0171ed9302e00b8fcc866b005c19a4993802e264a3c6c0170f190cc600b8330906b005c41a4c03802e3f1240fc017103d083600b820c9803005c8904bff802e480a5f8c01724252fbe00b8f4886bb005c1ae4bd5802e47e2586c01723e52b9e00b91fc92f3005c8ea496f802e2c324b6c01717e125ae00b896c92bb005c83f4943802e40e24a0c0171d7d24f600b8fa0926b005c7a240db802e036a01ac01700691e7600b8dca877f19c416083bf0e6518b6210918b0c5a1e7248ed18d121325241d349038be23ed2474c73f1fc9235e120905a8b6b1bcc00b84190b6920fe3ad883f0d3d0efe7ad83bf00c1234e1f48bd4919f0b0465d8152919b005c1f581ad1f0e13845f848c3815241dc02a854691771b448c048af8252000a0a0c01707ce06b44578fb702822fea45bc85d200522c600b8a01116e00d2457c00306b60f9c0d680571faa20c244fc3eb1fb1225e210917e90d71b4c2f8c0170be1210633f820886f7005c1bd45f7802e093c8ea85ab169d1746154863a88e7108c3438734877f16ac474437f813a251a0cdc2b303350d7e3248712853b005c6878fb7057a28020acc0e902b109ee08a816484f30d7c0b241e5895236320bdc59915cd04be1ad8fd681a71154239402788aa24ea00bc935098a009c00b83bd0dda230a067c3bf20ba064487940c192820dfa05dc145128502c66038c410b1a30fa038c4a91ac5009e44f8017028a009a037c6552005005e46b8016804f227c1f5890311ae009c458893d06b622bc1bf406d87d6333a035c3f912f1009e48e8207019e235c0608221004e227c036806f00e201ac44b8c0a80df247410388d7002e227c036806f004e0fd40678e250182088449a80d30a9a07942bf8563248501be0378027127a17dc48e83b11082242203dc4f1092501be013889f11ae247406780c100de01ac1108207180605c4661806d828a005a013c06f00da009c46b80cf018222ec1108cfc804f24741038279016202ec2e8817b004e0a74439887b0fc61d740bb803b00f61d8c3b28e571c9609ec13b800f044e4514097429d920624f46e8896a84f317440bd893d11ae17dc01380cf018201c403688bb0442340c4358cff053a33ec11388cd1ba2373413c48cd9d522472464c259000522ee103891c8ba3247410388d7019e0304036806b04422fba0bdc91d040e235c06780c100e201b40bd82211a0505ee49e86d90dfe21ec3ae817702f6174401d8129127a1bfc438893511ae009c06780c100da005c110836b099613146828547248214c43b287551c96043c09748af848209848ac88ae913f240c46789350aae234c46b801707ce235c00b889f048209848ac88cc913f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8160d48c31114d07fe32b91bf207619a446c869c83fb0bec45141798a3a087a0bbcba1170904ae04e80da80d701ac3098cfa80d704ac56d806b02562862035c06b025625e40e386fb10e620ec101847121022b5a035c12b00d6287c0358177025633ec4bc81c71412288410e86fb10e620ec840847120b6012c120884b1f5e165c37c83cd094a21f440087e30486282c2198e2f0976132c26888691aa6303c13e8c0706a6123c6eb406b82ee04ac56b812b12f22b644bc81c70df621cc41d908108e204ac3f181791c5e43641a689c515aa01ac7e0417982562a520bbcac1025733ec309817712f2071c37d8873107604ac0bc81ff03fa080a0ffc12b02f205f458541fd88e24204585417d9b962a6a0bcc12b02ee33ec4bc81c70df621c45948b2f05aa16544948b191256274c25287eb0df20fdc0bc8a17079a2aac1a791570c2e132c26885bb071a14d42998b371a4a14845f9412b82ee0b540ff817719f625e40e383f7245205e42628205094a1bec43d875d10f2211c439884b107604ac2cc88cb02fa2f540fe89c3156e3f6c10383f283fb416c8408faf00962a947ed812903fa2702095c6fb10e204ac6e58aa8840b1bec439883b040a11c48408b66840b1bec55a859917aa2a8a0ffc17703fe0b52101c6831d7507fe0bb8cfb12f2071c37d88730fc60fdc91481791556388409484c51fb62dd20bcc3f7161905de67d861319f625e40e3826702ee07fc5148b0b0df621e4423817d1196129443d875d10e6212c41d905b21023ebc025847102f226920ffc17704ce33ec4bc81c70df621ec3ae8a3b03fe28b43aa41ff838e1bec43c884702fa232c252887b0eba21cc42587e31076416c8408faf0482012c23885b3134e07f410181291fb628420bbca5712f2071c0bb8a4f14062aac13386fb10e620ec3be88b9120905de51f86f912f233ec133897102ee0f340e386fb10f2211c46584a510e6212c3f1883b20b642047d7804b0b6607fc0be821d1342132c2688d55180e49c40e7815702d234020ffc979038e1bec43987e3107642042d98a0e82ef05dc513417982aa28ac7ed8129065a05e410281ff0fb505de0e3817707f626ac37d887b0eba13141e343fb838e1bec43c884702fa096446584a510f61d74439884b1076416c8408faf0096269c101c8af03fb0554196817903fa080c3ed417d8b32197c24885d482ef096425281c714960b2437d88731076416c840804b10f2211c43e880110f61d744d48921000604a40bb83fb02f9232e2cc866111950fee2cc8fc108660fec1c3890d0caa175a4b8ca3112e22aac66a8a4f025225e40e386fb14ae3a7412382670df20f3467d84a510fa200410e877d0862131425d84cb09a20ff41fd8fdb1aa63554603897d092249c24b8c259149e1df4482c905135d099e4bc81c714ba099c5268a550df621cc41d905b048222bc4b8832d13592af63ce82bd21610f06327825d035631441e085a1028631e2095c95513de04ac55e425784c2095a5cfc73f0ef12ad655a8dcb173d06960b38169023e06925eac8730fc621c4717915682573a740958cd487e704a419642679426372c52a40c187e641f41338147018116ce74e84710b662fb2482c8af065906be01481ae862b107c482412598520c52067c0cf02490a76834829c828341a40a04b9387de2ff23d3c0df0f4d095e5ea907504ad1bb683a86ec919f0fa446748598e8a2162402c0311009177e0438b9283430e640d0440d8a86177a1dbc40d0c790a4e1db829280eb019c03a47c180ce1f026ebc063202922f617e88bc85b3035416c4587863e161a6e7c0ed24a500260eb8008982741946094d278c92396a619c0f51a4d22468b7889084cf385c133478da2de1e320bdc6e502f5285e4888c328257011c3f5834f122e04aa505ca3f1b96285c10389a2934326845054dcb8e0221cc3f1883b0b2e31348404a03940637bc52b4dc187d237025ead07517a919de36486769b8331fc8b84dbd96ea42045b84da79c4625e63048cfa870331f44bc83809b3b164c36791d30b6d0dee1de83ed0da214ec29c837a945b11c450c8a3f0dba37645214755878e26aa370c41718a509de09d8332825704ac13b459b8cae1b821e3c155145a081c52883c71fb509de3f581551c3e0e34113830504ee1eec3a7859b0a661d52135c6571589095e0a280bb0a8e09ac12b4d8d932a3ebc4c64d6b92b232926b1c169121e07a42254d3d8e82105c2674b0d828a318c23e847704b22c32698c6f70da51c9e0f8872692db06c42b641af87d200c400d878d12da0aec0d780da9a3b34ac7f341c78db2071a68bc2411a0f341c50c46ed828a0fd4376837d08fa11dc1ae463986b60f9c6fa8d170c72383268bc35b07ce37d47d883da99a303541638415882a311a571c1ad2375071e36d86dd15c5049e1fb81a9103e072c70081c7024e027421f909912b90bae66882ea84af095c3ce4d0b88f200d20cec3c90339342616a8a3697f707cc5fd419d87e204ec10981cd033a071a683ce9d14191c6e36b871a9a0b0ffc8154d0392f2000a67fc191032a112a67ec1151d5533ee37c855e99ef10849194cf5929248ca677c14f1e721a142714ced8a7233ae29d85d099d30d8430745d184c6094401a4117822a045c2e8416182c2107c1d14cd1a2720bba667cb7d0c1e2dfa665c6532125) (ReplayFast.packedGroup 6 0xf14067805d00d601ec59d8bd315f62f3c264865d179643742cc8889109603048d788b48183437444788011112212c1ff8bcf1522188c159842f07c20b2c1668a650376326a03dc04b04ae01ec02e80cf00d60d2c1e28a6680f701ec025826107ce033c02e806b06960f140ab865d018211e483e88af0492087c0358a5e84930af445a40c180ba033c035834b078a055c32e807b009609840608a5f043f24a47f9888d0eb6400c53f41578c02012a03dc0cf00ba0d2c1e2806b16250176067804b0c56098400183e70b3e0d6c47f805d1e4a04d4685404b91fa033c214806b06960f1432e83c30a5e22d4159804b179e2f2c5e18b3b15f62f4c36f8d048097033c1a583c50786236447e84290a5e22d415982c900d61974252836b080a2f445e6899d178e266459e8aff0b32479486586e7109a212c41b87ed107a21747fa88cb0baa175c10f869f009611542788227064e09243d8880b2092206403d835702ad1016067834b078a0f0c47e84290a5e22d415982c906b60f9c035865d080a24144868915124224a61ff8a2492431b7c8158a62921b2bd45e486e31a0924165df8bbb15e616648db8e4519e522d612c800306b60f9c0678dc107c2031419782e903763c22202c06b16722ccc5958ac9125a24c42028889111a20ec425875b1fea378410f8407930a1a7a202c60f1fe642344258407080a217445a821e8a5f01ac32e852f13ee2cec57d8bd3040e2a22297c06b172201ac48282d514be298c5128a07236e14bc037490580d60b54519414186b60f9c0d68d1d028123fe11f82c504fe0f6a214c35b07ce30a447e834b078a0a9414c800320fa051c2f8823f0f3a34c21edc3db085207c61ed81f107c123f630488d8859f0b3c0b88bd691b30d2c1e283c30abd22be6148c7d1a05229e7e589e88e47014c04040cb8b5a032a1a5c3e70695032e2f880cb01221a0a1a5c8eb06951c0e0d6853d09c215b2376c0d9223918d68f68eae8c570984009437b818a031c34a40cb899217c431a862b01960dea321c4e108dd0d2e09f834a8c7314745a5437d8d9a3f743ce434b8696185c1be446da2322eaa1bec35b06fa150c09a80cf0696155c3a48df50e2630a412f826104b2182437b8c610da50d2e614923b069610d630a855e86970d2c067835b1bea417431c824f04c204d463e80d501b204bc21a908f0ca21c4c3818748886b16147e543fd80d6291a1dec3fd180d0d2e6fa824f04be0d742d5879d06b61b4c382855e84770354061834a825f06d47f340cf882a0ef437680cf17660ef4097814504750fb63218f2311610e0665f844686f716ac3418df30d2908ee11d8411185204d447f825f04b2093c1de8795051a1c8a11dc43504750de69058568847710542ab8a47114e10542ab86f7026a0fb461488ff049e0ef41c0837b115e0de412c825f0476329423685670e4615c41fc88d8847721ac11d48a78c121052391c447188e229c151872311620b1a453c8a7088d236613090a5110a21cc41d8d9d17090c1e1838bac918f290c5228a47237e292245cc9671a3d22be1de82a11be9228e2198a36891f42543364415877a123a11dc8a307da08ec8268415089d229e2218c0491470d6c1f68f4d19a2113a3cad13f0822178e4a483a28b77178c158448f8b7637d41f6848f04be093c614879d06ba16ac38288fc8b671e5460d452182e2348a247cbb30abe18545d985b30abd0f1e24783c686bb0d7429047db8a3a278a3d7c51d06051e566bf84ab1b050016002863c8efb1a0c6f380050b5637ca341c63d0c7e024c2f843fd87fa35520f2c1e50d051d562f285808e47031406a821a85b70b6c8cd4683984630742538c1e83cb079425684ab1b1507960f28d8e891f2d7424746638cc611222c8c6570b2110ce3ca84330f5e30fa32fc2270cf239f22ddcbb30abd16ce637861107da19447f5452198fa0df2248d007206a4522247cb5b16c510ce87f84a718750ff62568d5087f743e46db43f385c21c4a1e3cb5916c10e2e8ae86fc82fb14dc0be845f0ad908167d391e508ae13ec84f40bb8de60812035c06b01762b6a13ec2411a5d01ae05d806b04fa286456a813b07e509f605d806b143204ec56986db15aa3f6c2388dd915ad02ee05d827d05aa290a13ec27d0176290a177c129197909f6035813b0dba09f437e88711ba602ec1778ba116e90bbe5c6867d16d509f605d8b0e84d7024404682f080571934048808d00560bba102c73f0e6d05de40f8205006902ee05d8e2300d502ee05d817700d6283409d8d93078e2a9205dc0bb02ee01ac13e838b148a156451b8a3b0dba1bf41358a4910f2211c0bd8a410de21b7437e88730fc638840948d93118e28f429b8fdb02fa11fc0d9896a84fb1b7437e88730fc6388409481771d3a09041a788710fd61be46c9838b05aa193c1fb8c51245211fc7df827d17fe1d247fb82bd0e4600921c5c60d02ef0e2c51f817705a90e2e0bb8dcb05aa28320bbc06b07f62a9c05d806b07f605dc51f415787fa055c1c5417796e21b7437e88730fc638840948e2902ed0fee36e86fd10e61f8c6ec85b3141a04ec36e8dcb1bb232f4552438f84a60e3a05dca2700d602ec09d8b0907e7364c1e3c1ad02fb14dc9048be081772c2c36e902f1bb205f41208471017509f63ce86d1157a0af413790e716a5099e0a181331815)) (q (ReplayFast.packedGroup 6 0x28da098c6f90c16157c1ae801705561be4305873f0de60d847f884212266424c18a85150afe14dc3bf8ca51fee06f42d0847f02610d7600b82ab0de63c94009859f069711fc23c8ae720090aae30982ab0c1a1c0443c875b146e2914521817982f22902098cfdb0262157a188c1b302f90aae52480130182183423d82310fee1bf443c875b05562914520865921210aae37e88790eb62c045a48a7302722d120cac183032a48ba133c21308a1061636682670a8d03060c283390556030416a42ab8c020614060801705560d2c3a084190de6312c1888c52869703041558185063e1be4463425786c20f942088ff9046a095a155c347030b0aac1a581848557005c0c2864f07de0bcc20883b3088e1eac0518c50830b005c06082ab06c20f942088ff9046a095c0c282b086af47a475583a285570ecc00b4185876a111c0c291168183180406080170b3e004c23c8f2508fe2b9c323860d07660d5c24782ab01b20a5400283e508220b14448911686af10643798c4b20ae33bc1d3814703ee24ba155c0c106ae0fc413886470c1a167c009848f01b2001479282aa86af004c30680c108f629241ab8a450cb22dca1abc7f70df621e43ad889306061f343d7869c8183005c009847908fe030213fc1f717c103061f284111ff20b146094017802e0304035834b002e0b5406040178182183400b41c78e82377200bc01308fe11e42cf8f2507d633e44b7827f058a071c00b8cee8697193c6ef905304c211e423f8127057a1aea093c96f0f3a00d42a2812686530b145ff401787d625bc00b431b8e920b2e3238fbe85570b1413fc47f08f200d42a2823f835246ea0e3c59f047e18040e342618356099c62840c18c1a291438080c110f21d6c52186010c2629040bc8a36838f191c2cf8dc5063609fc00240c18c1a004c30086f901821bdc323859f1e4a11e423f896f038d097e323908684b3105c1f2874121e60aac22640c18c8e03043a0871307ca0302127c2c1076d0926693805907550306060806b0463167c78c8d268183180430680c0838f1b4c652837d091e0b1406c80048143089c33c80a0818329140e386fb144e03044fd413588c204d20decc0b169d05de33f814e82a33c94097414781861eda030c2c100c20efa09fcc7f036904d61188f8480af015c418412f8d0e1a1406d405da0ea0514631847d08ee0e3c01a404b8e82106c91e400380ba0f9c1ad800307621bd414391511c620454097400380ba181c09f814500ba012c378813f00060d6c614805d02a204d46b540038006294a09fc14720b904be0c1920e80bb0964475805c819f02fc040405d80ba000c0678615148d033e06782591bea0f9c1ad8fed025e098432887130e121d2202ec12f04b237d412f8c29049e0174500905d07ce04d41ae824900ba09646fa825f1852093c50083e706ba13842b6813f20ba04d41ad812f069605dc12b826f04b237d4127825f20ba0b2c097800304c209045328a5b14ce06f45c3412f84b237d412f8261049e0d6c7f6905d025e0f9c165886480bb096482e8df5049e097c1ad8fed07ce017409782cb86b630a409a879d0be21b4c8bb86eb0095080e101803484b309640a2814680c31b1c0304259878a04be0018a4680df11f47ed4003819e01bc194806b04b204bc1ad80031faa06ec1d5412f80de033c194806b04b204bc163cd2700aa0eaa097c8c900dd01c63ed89d680df01bc0388261248d01be097806f0df20abe30b855e84af178c1ee42498c8a066445884e112da19cc2c2421f872218f2101ca010c8507c601a84e10bd9066634180910be221dc01a412f825e04fa0bbc3d707d9055e45688bf037901be6d38071025e23d4067817707ce37d482e824100de3dcc15987f70df621cc3e88a451456370c4fd406f825e37d4120817700e223d41ac80cf02ae01bc36c86d714c101be1f386fb10e621e4438884b0eb6374c0cc8ccf165a2ef45e28a8f00de2f020ccc6fb10e620ec8178ff514b9055e097905d185237d41278c7d04be1e7409a824102ee01c447a85f102ae22c427086d50ae21bec4388dd303322e1452a908d14b1066637d8871105e21cc41d8571113216f47fa86bf08e211bc241854f16d105de0388359025e0f9c6fa813f02ed01ee82c807a82ef1bcc8c6842119e9055e1ac8c290bed050628a866c82731964801412f876201c6067806b0df20f9c02588e900e204bc001825f049e0d6c09c8c29019e080c8eb8bfe825f05140384017872606b400b86d280e30504038813f025e29120a0c1411489051e1528002828301c41e1812f825e081c380887d100235344fd412f9346267c36e86fd018321e443e875b1002371a038c0cf144d012e025891500e1012e025860d00e20b5403880cf06960f9c1ad8c2900960f143228141033205141018241049e097c0bb847108c6118422f86d50c76194c5bc86ff10e620ec2de86ff10e2374c5c28b0921ba2ba2038c07106960f145234071819e23f435a86ff10e2374c0388653144e292486e8a1880e30d2c1e280cf0786012c30b82a5055e01c41fe405d9e9a0174227407b8be23292038c64500060f9c1ad8c2920fa051c34185f1058a18ec63e846517e2138409791cf148e087451b8071123228747148a2a80e3302462c84ad00e1017606a82c703e1012e0ab804b04c2000c1ad83e70696) (ReplayFast.packedGroup 6 0xa1c30d86ef05220a5414d828102fe0d848bb8439003a0b541f582190b5616842be85f117fe0fe41ce81430a5e151c1eb805921a61f3487481fb0a4a35741678b0916e62dec4368a7c803b0a1c30d917705220a5414d828102fe08741d382350b5e00742f7801f21d202a42c343a782fe087429282870c3645dc377836108720a4414a829b0b5628f413f83a71186107c1bc83d70b0e43a42fbccdd114517c62be852500e227a46db45ef86c2252489b45c58a121a522c3c52500e226d46cc858719590d5e379841906ae415a013cd851ae636ec6d980271b5905fe1d98795052a05fa241c6c9090505fe208817e852f37bc558417f8b8a0ecc2238297199205fc1d142978b8a0ecc22385ef052e490c2f881b7227d17c630c8291027e291a2f7c3b3088e07a40b2812102ff05fc92145ed805e006c13645e39afe13f46c245c58526157a1e3c57d09920f1c3e68dba8b7f020405b8ca08b7b1b3478c879c8b471bcc31941858b7e06122d0c36112120f722aac6ef05ca123c136890122f1153e90e877c871b1bd41c6441d866a2c121edc40d07b50dfe18987d8843f0d8419e864d128e3ecc7ea82c1013a107c2a7821e86370d847d9840d1faa10742a7831b06760dfa2a7c5ab035217c41a0809f07550a4e1b0841107ca0a4a297c14317ea151a28cd1ef0bf901be0a1806e891f1bbc241c6cd0da236fa13fc94904fe101223ed067200511ee1b08fb2865b1bcc196446f8c722e3a206c36108423eca202c53706f1016e02d826c87b71bcc2108c90871b454408a920e86c71bcc1b083eb08422472198c6d71635009615e8024865b108462742e5805e0d8c140920e8283050431d42679d4a20a2055c0030155093625d85f884931d1c3bc41ff8f3a21aa0e3c331128d061e8d58bee815707fc05581870e0221cc425883b0e8209cc37c8249067209340e38649082e220c17281fb04ce0cb482d90810482091c2af82e9094a0acc102432d93c22dac1968b750252227a133c84b10762b7456d905b04820ba415991e511de194c8e38ad8849b0fc41e48266849302ac0c3870110e607fc2f9827307e216c40e38651082e0ff453d41ff830e02ac3808873109620ec3a08273038e07fc19c86491556165c82d8241155a105c17282e90566188c4778653238e2aa20ffc2730156071c0c385b10ca20fc420b8404815702ac20682730e0221cc41d87e312ca2ac457086dd03fe11ec5c641ff8c920924160824d048246ac5f783db0b6d02ae139840d1c5a21cc438882f0fd6374c41d86d7059210ac23e81ff015611bc56d834f090612942ac89e116d631cc0aa85731c2a0e342aa86bf0a6624ec2db44838df22dd40bec1ad0a6e05f455941ff84e610ac20682c91c5a21cc43c875b08fa21c46e9883b11da23c40ff846f155511f61398187081a38b443988711ba61f8c41d86d7155a2b74237847b171111be19c83f120de192412482c108de093223dc597189a3762126c33907e2092416089471f66233c12d824d07be0da445081bb16a102ae71688711ba621e43ad887310961b5c8df902f1f5e157412181ff01561f1a237c24107f217bc2db440d88de10341fc8273110a15c47dc84630b8911be5588def1501103613983f105aa0ff420684639bde29ea206c27307e20b54202caa507fb06b4466814317ea3f6a0c3c2730e8e1de40c3827287b7164c4c8436d85820f6a139c00304e50bbe01881b484e7345c09f41958a8e016c790814882973594480413f827e030451f413f800610342028a0d027e052c1b08a4914860ff4379842107d22d4c1598519148a23bc5208897050e0aaa0a5cd2f06c21b5c716887310e2289c52187e310960bbc6e985971bb20fa4238860f1c5e2904434828706da1bd4716887b0eba28f42c58273194a0fe40ca8e6b0296269a09fc13f07fb0ff4506444f8de62e6a21bcfb31c6a09c2214c3f922e5106e8a582aa881b1014001806b141a286436e86fd10e604fc1774405818228fc1f683a5080a214c38088731076286451e8cd520aa04a452191851fb510161fe83ec874b030451f8a4907da10ac716887310f221c43ad8dd3080a291417782c90672231446081ff04e2290a177c83b147a27ec1d282ef221110161f6889b1c5a21cc41d860513f6477452043fd9bde27ea1f6c00314190f9e32c8808878b1b445ab43c3886e30ba1dfc515184d0ede099840c876b000c78d4075808e01d208bc369022d0ec62ad8ab2872341a4458438f818e225210cc06d04310b1e16087ad18b5092632482710756215c046809f06622fbc4c886cf0be206a47ea413f8582349c12482c70036007c7ed837d0d9e04fc7ea437d82a62644271435d87ae344a1a5cd2b0b090cc616088cf1dba31c42878330863719241608fb518fe1a04002426187f2194c63841318e8e31aa093d061221103063008012802f0fac8c54013802e0304098831b00260fdc914893f04c211fc23c83f723160af40934179828e24ba009c01305aa04c2009c31b0026167c00b8f2502f10c6e09880c1002e0c6c1a582d4863704c406086f90c1a0c6a1a5c64f06c200847e3826108fe11e409385a3057a48b2155c36118f60f720dec137197105e6379834a826304c4155835d002e28f421083610de632944798949245e0a641d6413182621c0443c875b06ba290c52281790ab2))) (q (q (ReplayFast.packedGroup 6 0x200c1b68d85001221546c0400981fa35e407d8d4301e632740428dcf1af6117c0218d770012040a1d2c18b1a210db607c8d8305d703ec15bc58d1a85010e31b83d30ac2176484b400980861f1404280f91b06031c17b82b718aa002430e8d351b0a159427541059d42040e1538d6681ff15042ec40f981f2361c35485e881f303fc60d80f9193a00e40818d4301ba0bac1b68d85074a41cc0828079063b05b4332817519fa334a082c3a51afe13fc1b68d85020a35e417e80ff1836018c07c8c9d010a040c6a180dd0ec60c7440c81d11a690e961b68d85020a35e417e80ff1836018c07c8c9d0072040c6a184b7074a37c46c084fb18aa34d418e8f5686db0bac0828d7905fa03fc60d806301f2327401c80850206350c06e80c30a02075c78a876709960db48398eb1074b03fc08180c7018605b479d866486db306c6a18843060705b4332817506050c763b287710ec604146bc80ff1836018c07c8c9d007202140818d4301ba0c746e78d7b012e0b341eb8d76863b13fc27d8d7f1bca3602175c4b11afe13fc0828d7905fa03fc60d806301f2327401c80850206350c06e80c305d63c543b38eb100ee05b4332830384f6334a175c1031a86075c0ea81d103a636146bd8d351a2240242108cba859f1514669428d835a0b0414642c38d46163c6ba42a185ca08820a8c69502a21a42146c8d31a1d09b60a28c62842f0fbc32482c118e2233c3d68f910a1e0dec6f382ea800b19247d982c10d9e00120f8cfe9111a1d6c815871f080e16420dec1b303e104961b68fb3063a04920b0c4570982471404c414180062a92083c0891ea9029e16a803d82c23ae41f28361208216d466180a7076631d420881bd0896111c386831f007a1fdc37e88790eb60a54083863b0ca61a7c1818893176d00f6149836107ca10447fc90410586330c63a85b50766029c0b08eb9037a112c386803d0b3e39d430981410b8a11bc4378db6807b10ac149836107ca10448208cc318ea16d41d981611d7206f4223817f10de05b42be8da51aae186c15082ad03aa12946b9803d188106f60b0821302fd05861f28361208216d466180a7076631d40018ff905860b14745913f082206f41868447042e0e941468e750c7609b49178161003627b2146c3a50766111c2ba81e70ca617141bd8695125e086c276816d0fee1bf44388dd3078e0a346d18d99195a078c17d82a70d1e30fa146cfcb0ab20b3a10bc293148d06f61498a47054204fa0b0c6cd0d8e159c64140a7814e0a5405381bd07660d84820913f08220582053c1bd051a44fc1f28361208216d428f83b31ff20b0c74584110526111c0bf82170f6a137c05383a510de35cc6cd8caf05a229fa0dec4110b4244fc0d381a907ca0d8482085871ff20ecc1628411088a30b426e8035052a1e5466481bd026e151a146c2a1051a168e20885a1915605fa146d13f07663fe41618411051a111c0bf82170f6a137c51e428d87660d84820913f08220a340b0c7950746058485584df1859161e7fc8631210d155667686d28a330fe442c423199f208c2271c73d127d123e1d985a288730f6c74e443584ba030220fc5f3116d0fee1fc847a87b7090406043d1a316108461b40cf9526091453640198032033a1e7c26904aa00d21e3c71914910ef60b98e72875301a404584f71d050e9e17c8d5e873702ac03541c787d21d0420b81c7058d0e5e7ea86cf02a50dfe32a883e86c72d3c84a43418a06149a196c0f11dde3752008c78f1016153427e801117d10c4e01f80791ce6039c6a342e583d607b48824281a3da0dec7c18694839b47b47444181a1da42b20acd08f09c502a68f687f480b7128424f80c71819009e1bf849e803b009c00e832c804f157c303801d0abe123c377802700b602a4851855f0a8e088c2df81cd038a030c1e8851880b7009c2af86ef003a016c0c0804f0626311202dc55f091e1bbc2a3836112fe483a013c17f003a157c377802700b602a60998361241d016e247805b07ee2584140405b8c2a1554158823b0a3219ac7c080f710a1009e0bf801d0abe123c0ac86150dde08741b180a90a8a0c4c02d8027068238241d440278afa0ac429285f108661f34013889d1bce035c13d405b8dde0b9430a805b056208ec13d90ce86c709fc140d24922ed02a60bf801d0abe123c05481598f0645da054c6150151007621a801d07b605fc14d815906c60a040a1879d04320a040bf82870abe0a6c14a815906c604cc0a1803507ee1494377857d0be20e9c2a2870906be13241e38433077a0f3c7bf839b072e1a9434b889d085a1c5c59343a7850204cc0a180350a4a0a1c8f684a106c20c6c2308433078d0d8e1fb896106c60e7629b821886c714942be85f10616434c167c7af0f99056614882950536149414381590626127c2fb4159843a05644999007093e0e6c7e590e90be1056610e80a904fe056451b40a9843a14942be85f101521f346208ce7050705d46ab40a98afa0874660891912460fec620401d850e05fc14d82950522186c00e833509221494219897f0a8a02a40ac8363043905662928d5d070633048748071187e36646b88d250216074c0ac40a9873a199a00ec2870c361bbc14d8283050205fc00e86cd0da214e429b879d0152050c2f882d507d646942d0896107ae43a48f68695204d02a629b8a3c803b) (ReplayFast.packedGroup 6 0x7a46c28d1101f2129425b84bf1afe178c6be854d017103e602a8d43001205b40288d830072473c10d403980aa350c0288d83028e07042a28d7d0d66132c04b8c9d0202306c01c80df00a2360c0048de90a5a361428180f8828f01546a180511b06040460d8cd302e2344424e83f10202306c66981711a22025c0b681cb0f2a4852080c0511b0605b4051c4cd0abe1854292409780aa350c04b81c300a2360c05180fd8d661492051c0510996360a04bc0551a8605b4004821b1e06306c02a8d4303d2028c688405181fa025c6bf806900a201546a1816d0012086c10e81cf03ce07b40f5842b1a6a36146bd808702021ee47ac82c903fa35e2080c0551a8600240b680fd043607a468880511836028e0b880a281fb014402a8d4302da00240df8cd301fa306c0b88d1103d208840f4816d02fe05a207ec16d00a2034e26890a2812f01440b68097097a428a04bc05100aa350c04b80a38146334a04bcc1b012e35f402a8d4302da05c468881e90402048c01884bb129205a424184ad1be23cec24f8b3f0a22403c6c2856f066a1efa04bc05100aa350c0b680a319a605c468881e9040212cc0b484831bee4442028c0511afa01546a1822300a235f460d8097193a00e492087650ee23b0204bc51700aa350c0b68009094a02dc60d85b308ba15042a28cd302e23444100809680a33274072816d0012014425284a7095a35fc60d82a701020ab46b3801f1af20b44750868d0eea361c3ef82fd0655014664e8051183608b43b287712431025e6fb849e80a3327404b801f00a2034c6b340f382463442069c04509a20ab46bc8ea10ee61ddc403882d0ff2361c34680d31afd025e0b680f280ab0154688816d02de03f4669405580aa306c0b680090202006c04b41058012040400d8081099a056c6c1410189a2002481890a31ace32741568d791a2a48346bd40fd80aa306c02780f38012025e268808080ab07ec0b6807302ea19946698115063a361404b805502ce05941c680d7094212dc0214055812e01cc0fd817519a6199408a80e702da35fc07980fd020215146be907308aa000c0a480550bea3272080c1f512d103f603981fb060503e60b08d8081e701cc0fd84070cc902e622a8edf0925025e03981fb02ea334c332816d06c22442021c58d1b05002607c8d8300863614004810501ba051c64e808501e6350c07d8101183635e403180390342080468882b71ea234d407e8267012e35ec05c876e856f0fbc3d1426787aa0022100c11f024506860218d85001207740f081e31a6a34446bd83992011056e2c68d84828f03e46c180431b0a03d415b411983aa074c6bd81a11a21017e2e98d348087010c0798d428087002436786cb018603ec60d81191afa017c0b682790086344202fc1191afa02fc06380c5128635e4061893d193a03ec60d810510861d943b880090d961b4405f90511d420b246b3805f076a11e44b74119818e0314061893d193a03ec60d80f91b06220406180c5018e24f464e80fb183602fc4a18d7900121b3c36586d102da09e4688817119a6051c08c826705920b446b383a11c121c0c16a40ff855203fa07ec0090d9e1b2c36882cd01f903fe3b08d8081fb0f646bb404382e20b3a004c4451afe010c64e80091afa115408280dd0be9002607f80fd1af2010c64e80f91b0611146bf810502b6359c7508777105a1fe40048d8682b703fc263815b020a32ec2e3833481ff010c64e8c1b020a037441480391ebd03ce07c858f1b05010e0ad810501e603d460d8d43063a3adc0ad84451afe03cc07a831d008635f43b1876b0fbe03fc07a8d4301ee35e407c8d8309e201a408280dd098a2d241808d7b085a361c1008d810c1a1e92100c2fd00d23e8c1008ef4885b1cc465d40ff82b6111407980f5063a010c6be8d4301ee35e407c8d831afe13c403481050d321a6c6c384c5060235ec07f8f2286030fe42168dcf088e246a021c0f51a8603dc6bc80f3183603e46c18d7f09e201a408280dd018e031401f8f9500f217343b1876d0ece200c41680430d321a6c6c38f230d2235ec30e81d5060249ac6bb86371b01010e07c8d8301ea350c07b8d7909e201a408280dd0a4636041548d35010e07446e7807f0d4e35ec6c380431aed0c766a1831d183511160ad80c709761d54803415b818e11146bf84bb02b6128433b8df6888b36142228d810186031406380f91b0616346a1893d193a021407d8c1b00c604046bc84f3020a112c16482d1059a359c6bb87a11f62361c30e82fd0d3622f472f85771e3e20aa225c0c3018a031c07c8d830b1a350c49e8c9d01f6306c133c10504ce39ea222c0f91b0616346a181011af2030c06280c7127a327407d8c1b09e611642228e7b0ede200c26a4445820a031416482d1059a359c6bb8fb10c3a13641f7881c880f05b44a443ef8ece20a2175c9491a6904161f784a502b60fbc0638d87020a3e7c6be4105820a361407c8d83095a0bac60d410581f2360c27a83ef094a037406380c318ba37c46be8d81093612b40458031003e306c80980fd01e642a46a18d79193a344408282fd00ca074c73143ef81f2360c06e85b31afe03f407980fb00d213c42538d79193a350c6be8085020a1dc40048d8705fa0f1e3bd836d83a2074c081cd351d463442004c0fd1af201a407c8d8309e203cc64e81050ede)) (q (ReplayFast.packedGroup 6 0x3c6c0805309f200e425280790ec6202c7a184b71afd01de0268d1100fa018e00482fb05ee0bf46bd8d771b0e024474c404d816a003c6c080551afa115c01f8cd30092014c0eb808b0072042c431875300c6306c0ad8c9d009a35e402c8076809b013414f8d670452042203bc00905fa361c2848f7880c737e43b4807680b31adc35480f880ab018c688805300aa01fc02c84a50012056c64e91670a4a149c19e850901f101fe02980631a22015401f8cd302160164252800f1b0213e40eb808b0072203c24480e11af232748b3833d0a4901562a6805480c701649108c1b00c634d40f7808f01ce00fc669803b094a003c6c0805309f2075c045803900123ac417a80db0a12361c29282fd0d6e35e2031cc1b007e2624669405980b234d4047807f03de018c9108c1a80c7003c6c0805309f200fc66980390012018c01d80e700f21d8c405880301660bd406d85090a0a361c6bf84591822198426c407f80a600fc66980391a2201fc60d803b01ce01e43b1801100a901fe25f8183167d0166029803f19a600e408685d31e26306c3d184c30f26062c6888be900ab12c46bf40539b0a003c6c0808b007e334c01c80551afe01a427b845901c6014c02c8d83020616cc0778c9d06da428c15682a7031635e46b38d11008e042c03f8d7b17d6361c17e869b1cca122472986e9091a152c1aa822b0e3a3d3a03fc00f1b02022c28e887f1b9e1f5a02cc1051b09014e6c280e3001247ec01c803f19a636140298c1b0076039c03c87630f3e1d9c07f80551afe040c64e8059020e34440e980f300fd041e6c280ff0206327402c808d01c62cfc02a8d7f001e360427b8459007200fc6698053183600ec07380790ec6202c24a86e50ece01a4045800903ee01fc0e8811903aa34d46bd811d201224d41cf8d8708c2173c01a82250e96043c08886c50aa101fe046800f1b0213dc034808b0012206417a807f01b635e428a8d87020e042681f8d7680a704140818c9d1b0603fc1b6800f1b0201546bf84f700d207ec04580531a6a07cc08485151b0e01f417e869b0659042604680ef001e360422c84f700d2022c00480db05ea1dec40d84d480a70024029803f033e3e741998e60820b002408240ff801203fc082c50701c6149a07fc00f1b0201546bf84f708b2038c6be80ff104e1d94082849500d207ec04580391b060c4c077852318360f1c34c85cd007e334c024800f1b020bd432d8d870a2a1a4434a861d066a16c423a410581c6203407fc00f1b02002407f91fb1b0503fe40d876081c7131407140f383e603ca071c4cb1afa003c6c080391b0613440808c1a80ab00fc669803918ba35f402a8d8301c612f460d8e730ec61e7c40180ff01e73c4c69a40e38a22126c233803f18ba151a02ac511096e4a22007c0551b06003c0c94065820a3442007c00f0a06132c744400f9b06003c6bf84bb1be1003e01c800f1afa038c60d8e730ece03ac0318065193a00240798d110246062405b81e902d2006c69a8087021207740ed8d851af6143418784271d5d0426278809300123a0c17a80db0a1e361c08382fd1aee40fc6bc40f389e203cc01c800f1afa038c60d8e730ec61e3c3b380eb00c600245f48d8505520c3c69a82f5010e076474140f3807e334c084810b01e5038e0cb806501a63272032c00f00ca040c05e8093028d02f60cb80a280cb021401f8cd3007202dc688810b081636140f08065106a0bd49418d7f0bc6153440780df01c6306c03ec2ad1af1019605b8d11081636140f0803f19a6042c0328085001e35f402480390012360c07280bd09e635fc2858df10f6a129425e82f510c201f205ec4a709e22fa42a68799102a3d0a007c00f193a02f408140b7823a048a007c03f19a600e405b8c1b0076003c25284bf1b0603ac03c87651c961564096810b021a0bac688400f8012003c1a08d82801f0024786845f0f4a16c401f8cd3016e306c01d81911afe0b240498039095603ac03c87651c961ea40968109001e0f3c1258d66816f002478684c7016e1e942ad86010c1a097402a801308de360a02fc03f19a607a40f7805f1a85068674a80788207360c072803f19a6010401c81031836407481041038206360c11181938b1e350a081cd83007e334c02080391afa220490c8c1b0ee61e24096803f19a6042c0868102832312cc6f8413d88ba157c2a0813d0da5051e01f8cd31a6a306c0868039001235f44408d830f3641cc42187630eca1e7c3b881a3001207740ed8d851af614344ae8941028d060e68884b11afe116c925416180123cb48fd924c82b700fc66988630f221dc471940bd8a06002405e4077807e01dc66941498a9a0e920a3cd770f4e35e207ccd8705fa35e203ecc1b007201f205cc51501b501fe004807f05f6361c49a8d7a812f064c91f403f8a8a35f404b8d83007202e425284bb1afe11542688c1b007e03e473940b98a8a35f404b8d830072002405c8d7f001a37c460d8d81020312b401f8e7308ae03e205cc5451afa025c6c184a708aa02e40c18191032634446a18c1b007e0ef407cc7b30ec902e601c89d6812f00242a2805509963cb429391fb1afe14246c28fcb077241cc59f87cd0a9a452468881830abd015600485030996149a028c0390afa27a46c24039812e32740808c1b00a2360c02a8d4302da002401c821b1bc6) (ReplayFast.packedGroup 6 0x8c8ba802105920b5455281bf87d614dc38181ad02c60526297896e821f043c7ed40ad87660422011cdef00061c0443c887d0eb620041f680231b8e31b455640238046000c54d40238e0202ac6f78003015a2ab4625865310e621e441d884b0eb61a7c0a48d5b0046456447c862d1425008e12080ab1896000c3298def10e620ec42580ad155a21e43ad869f02921a1c18f841920ae1d0409f802310ce254405c41499556441c0a440ad815637bc6258653000613bc555870110e6212c05691e4834b05b430a82ae83430ac411b8662833f088c18541918f1a0bbc1ef4033806619242d682bf0321066e01a896f1b21065e3808873107636f20c9c9430391064631e84af0c81062e71b8aa4804b009416a40b983da02e20c4cbef07b903160628eac824f049c8a3418380ce30920bcc2f306ba0ba20b0c6f307d24634210918b226607cc0bc873482bb0b9473b415b9a4a02a47c4415385ca25120a8c4170dc202cc39a80c5077e086a0a4d05b1555051e83a826c827b17cc3fd885d1b8d048e1fb835e823b000c1e641198776000c2ab801c82230904074410f87d614dc7c38fb7035a117c8d888d3237501667928058821300f412b409181220ca2083c649049d032e2d280ca82032b345a186110202040c5a58361020e0fac6b4836b018210d41288e0d0352264a083cb4b0182098c1288a39062211e482c803482072d0c5668101020628da082c25d01822d2a081c2d506c20fac6b483c11685040601e86110c8e18343a4907881ff0c8c16140779112212c03b40f98dce19641ff847c81eb1bac63440f38dfa21cc43c87d10eb603be6e1819b2005003e33f86f1001d03ae1f8874110ce11340f6868881d30ce41388293227e31d4661841110a60ecc186844716be03d40dc81e7043613242ac813f0a4a11bc32e8db880b3016411840e38e163392070d10f1076217441c8dd30cb23fcc147908d102e22ca06fc6592059034e2e880c0817b1d0419c90c6816f04bc48140b58aae2de2002c5590aae27942ac8617000a278a028c6f307a100162ac80b7000a014430980030e0221e443e875b100227046978e9d138e103401e89b91b8e2742028c701048201442ac80c113b901461208559016e01fc4e78003138221cc2f989b504e20c7c1614005816a02dc02886990ab227d471e887310fa20ec400861313e63fd41208003138217cc4df807f04e2275418f832f085e0fe400240b5800601442ac89e70de202dc2d2867f049a156405a83f90e6a1c3c143827307fa276a05ac55913821bc405b85a50cfe093413780b50db61bec43887eb07120a1c4e240b78ab227642ac86db0df621cc4258609016e277c4d389db20f6134c7c340b78ab22782028c0510dae1bec4388dd30ab217fc05a91bd13bd02d62ac89d880a315644ec80b50dae1bec4388dd30ab2166c8de80b713c215644ef85a500a202ac4e2867d139d02de2ac89da816b15644ee40b38e82431a057c8330d3902b61598ff880ff00f4055407d87d233a203cc0030b5101de0d686570aba188415984d311760f82039c1e30811019632b81f080c724448e481a480bf1a0410440598b3e054c12a82691e4e138401a405587ca0aec20983de80a700f455540518dea0d84652404d8cae30aa024c6cd0b82151a021c6d90716175a01fc1eb1a8900e625a9110805b15641d8401187ea0cda007c741223500260718009001e126c233802d007e151a007c02d1afa004460d8009001e360401c85050202360a016c009222217942ed86070279004601680090022350c25e81972146040c64e402d802202f46a140098022350c01681e90246062405b812102d200446a1800904420d5c1bc8050805b00446a1802d032e034c0088d43193a02f4081402d9a2235fc0078d81007e334c01c8c1b0076010c024802d0c050126021803f19a6306c01d8d110216003c6c08d7f08b213dc03480111a86022c01c84a50b6605746c380491b0a07845f487530f221e64112881b102a136424c861d20e2198440780e901be35e464e82dd2365012600491fa8087306c688800f1b0235fc27b80111a8615346c281ed008612942d9848d1e22487c34c871502ba016442a8d87050a2082021c03f19a600ec0078d811afe00e40828d8301d601e43b1880310a900b640888151bf21db405692108023014c021805303ae003c6c0803f19a600e402a8d7d0092004401684a5099a12dc60d8d7f01ce01e43b383a8805b00fc66980551afa012401c804d1a6a0434016812c809b14948e78055009a00fc5dc8546809b015402981fb001e00fc0268fdb0a8e1b344288c6b02622f9c386873f0d5a1d0c3cb863b00d621ba026c011007e334c02a8d7d0092003c6c0805309f2075c04580391836039c758402d99e23c4a008c011183600b42668009009a35fc798801f0102062c0b08d10809b014c2b8854d02920192008c4cb00e60154004801120e6141402c8e9e8023015401f8d7d00a600446bf90e51e61004601c803f19a6012405780790ec60bd40078d8109f200247ca80110b9a34440318d7900be013428486af0b8a054419a404d9b0e196c02c8b48805b02bc01f8cd300aa35f4024800f1b0200e40268d1100ee306c03e802d1afe41cc0d0402d85ea00242828f31094200b47b28d7b0bc20c246c3407d807e334c02a8d7d0092)))) (q (q (q (ReplayFast.packedGroup 6 0x214044801f0182254c012cc5711b5007e23887d1048200942e3801e804b1f8c1b886c1107616e200fc11111c5005e00687e3000e002c00b83e90c9221c46e9842b0106007c1468713027e09048be83710d820d3435e8fd51f6606cc1fc807b12061c84329871b1bb6263a00fc00710fa20043f1800d003e090421b86d1069a1b3c1b9810721bd007e00687e3002e25d4697800a802f08c41208371069a0164251400d92ae0034005801f1f5d003600b898b001a18344ca400d8016005c4c580c1000e00344cb8e2d10e61f4404280891f76097447240178016005c00fd0a11099005e006801712aa009400f8601131d009600b895512b617ec4a9401781160224029400d804a005c4aa800d10e6212c0058089010e23bc4ab40878c1a022c044899500a716643134025802e255400688731096002c003842b00d6022c044898b11de1664210898d199618a200bc00d10e6002c003842b00d6014c00b8361010e25d200bc00b000e10ac03580cb06c2403c06c8025002e0d84379918d05fe135c38783ad005e3aac26740258016001c215806b06c2403c00b80830bf61f440428089004a158c4c08fbb11be0af42de40258016001c215806b06c2403c041884b21aa194c08d82d5004a16f208dc34311a1005e1b0918b002e0f8c3878e13099d03662ce86f301b21a2c14490c90bfe1602065c00b000e10ac210806a80a7002c003842b00d6108402940c7835a42ba043c00d10e6212c0058007085601ac379808b011214dc652900f0b26189c4c540538016001c215806b2296002c003842b06c201aa003c00b0e02247c439884b000e021c06380031136254c42587d10016021404480ab1f5e032c62b8052818f002c4c6807f1b19021e001887310961f8c043864b001623ec08d8912810f00f466188fb132a021c120808b0112449c1b84007923e001c00580ab018e254a08dc3db2289031e0058435018d0446042808905ad031e46d88730fa2022404282d70482002c05580c112a5021e060800a800f002c439884b123e031c7d780071bde000c0294007923e21cc41d80c710963ebc0658007001600f455581111a5d001e04180870116021419f83af06b22294003825304823fd42db89550b261bd4369811b1a7232ac0dd83c482371bd408d89b10069032e005807f11c9031e43980c7019600f44ab40e984ba03a2065c00b011223bc3008954818f212c01e898b003e0d0c6c4898e803f002c04580891f3638b2006c701001723144af81c1129e06b400582d50e060fac041800d0dd61cf4389862f0a6e0524652400d80160b5404181be8017156c0ed80cb003e002c37591a7235a056416080c707aa208a005c01f001a076c06581730016071441183d5039e139c0ac89470dde412a0e7c0cb07ee48d20e2c3d7058207148f684e682e7032c0ed801f001a031c8aa81ce818f020c4a382c118e2208c28781e6803f032c042800d03b60fdc04580891946177c1eb81a71f1648d406580850116177c0448ca307ae32c40d382c103b60fdc7cb801e801b076c065808b010a02240e88ca30bbe0f5c16081a719621c1c0068f8b003f0214045808919463dec2c18cb7196a1c5c4b1400d8196177c383808b010a076c0448ca307ae06a40d382bd0582020c06391e1001a050c40f400d810a022c0448ca30106007c006895908d225542648cb3193e37141dd8caa801b022c04285df0886325c04181650afa321c65a89e902e62f7c00683b683a3076c06583f703ba07440e441e7834e317a0eec087010a022422191ed19160b0427341db81960fdc0418087010a022438381ad113e0a342ef81c919160af415d8805225e323c0ee91ed0a5640f46498c8d03b6129c2ab84e306690776106813709b637ca0edc3f703922f840f684048197020c0e880cb0e7a076c04e809f07ee1f747df829d05c615e41ef842301b5076e04183f7013e02740ea873d010e022c04491ad1a6e0b8c38941d59faa0b041b483df084a02da065c707129e07444ad809f01060a3440288f3033614f48bb891f12c6022c0448957120e1b8c1ff86248067027404f828d034e06a4160827100be00cc065854e83a306b44a741cf8a8e3f6c29c84e8838726440c3c6490582061a0e0c94f0386257c8a180030ab609fc14988f10aae1f3c0e041c381ea257a0e0c08b010a0224483895b1152252c49b85250a3a05546998c891a8234620a2c27300460e6c0a2800507d616c437c8a7b0a6e1c0c0d68ab30a5e12020a2c273000a0e6c05585b10df2048c02e8ab312fe359407b87a511420eaa07bc2c10c92233c1cb87270c7d017636685370a720df2002c0ab000a0e6c13981c1161100161cd82730156070456a827301560e6c011805d01ee374443988710fc61fac00282c1028903de1f58a790ab20b044ec83df040e2bb202ec0ab04e60e6c0e08b6504e606a436e80ab073607040118dd110e221f453d8dd31002017433e8aa501ee2dea0a2c1c107d6070c4188129028a388453541c3828632043688559234900161f583df07c20fe41a68e1f000907061f59229038103de1cd827304fa0b0432483eb04e20eac21b826b063e03dc04f83690eb202dc1fc91e2824b0d6c09241c180de024638181ad012225bc1f0402380060704011829683830b240e080ab014e070a0e0c1c1038745d41f641c18006) (ReplayFast.packedGroup 6 0x1fc420b8741019a035406b805303e60d1c10540cd8166000c00b80c90fe206d42f6813e819301fc06440b38e820f9420b82c7002e02cc3788d3d0ebe014c0f983df05b604fa059c74107ca105c16380b3002e04fc30b80cd0d960fcc49340cd8e820b6437040c9802e2942059c0b3027e0a9463240b381661be430d83470c3d02ce152813e813302ac51f40178e820f9420b801701920b5404c8c5b0e720c5c7d8813e8133005c0648099082e41941f286f90e8215e405987130abe185c32840c9882e41941f285b5015602643a080c90e6a0e4c51f40c98192005c20b906501321d040018685185a04bc43380cd0e5631dc09f40cd882e0f941ca8344819315ec0d8913481670f240598e3f21e5005e20b874107ca005c39a86cb07262d4c1f9813e802f105c83280c90ce2005a064c4170e820ce463380c900a61d0444d83450e560542064c099082e41941f285b501560ce469e80eb147d02ce1e48c2d0c3d0266060809921f61d0400183e5082e421c2e486471fb60b5466c409981821d041f28417210e172467f8fda812b0324066858481134374747850107fe0d3c40087e9047210bc21891451c1e03b40eb80b2810703c42798082808719642ca83830e02010c86280df22b21fbc43c83a7108e1d6c3de8cc5233213c4078808880e70a1c8a589491cd50166368834d1a91015e060803180ae016411786f30b3e3c9413180310ba22b9c369812119ed00c63798f2500620d840ff4057848203643e9885f01de0b241288263007a01cc15982d305ae025434d8057162a224c2b883911611015e01e824106621bf443987e306ee04a402b4095807a098c12886470482036442f869d0ca6180404a81991611025604a80d910be0cc437e88730fc60ddc09480e12332026451a40e1945e02661f5912280af00f451383eb0352015a039c24101b21f4c42f80ef007a37bc1c1814f1e72194c34f869d06420c9428b80e106621bf443987e306e20ddc1a8807305ae010404c87730f7a09d42e3810280e7090406c87d310be03bc6f78f39029e194c34e851701c21a7c19080728207184c080868d054e0a440f240e18706119422f8613054a0a9c219810280e700f413182510b3e3c9430e824101b2222c1c183310dfa21cc43c87e3108e0dc4360835105721f243e587bd0fe639042eb80e10e3601cc44940e198422cd202cc24101b2217c0a786530d3a145c79c82c902ee1bcc38a850f0b3e3c94128826301c2184c7f182a505220a9c409843304060162070c8a106ca0d8a06cc3492065006e0da91690035001e00381828197001c87a4075800e01d205fc0070f8102ce003884e8117001c0a64089800e3b42043c0070e9d02160038e828107001c3c04015800e005203dc0070ea101860038e9280a326dc53840358e2a1854012c55b13b62dec0b6800f16ee1294385802500a201845ce8607092200d458b8ac322622c7a01acb77001e12945bd870b004a0144030816d173a181c248851d040e056c03d803516c901ee6d880a91aa501860b6800f0b621294001801c80a32dec0b6800f094a02fc0668925054214b4103911e804b2dec0b685b1004a415c60a8118804b1c2c5bb8b6516f605b45ce802502aa2b52012c00f0a3a1294012403582aa1234575400f96f6003c01a8051176a155c5a4405196f6003c01a8051016a0cd2029ce3f016501463058b40806b014401a8a3d068e1ae2028c03500a602ac0288ba680a70f944c185b4806b00d45a080530c162dda028c0c10482000c02840538006014c30b8abb15162e9c8a78aee80a7000c02f8b710006014c0118a6a80a7113c6f7805280bf2aec5458def174d00d602f8035028a01ac0308ba680bf00d40608241000601ac030805195763a74577403582c21cfc5bb400f801e00d421a8b7b001e00d45b88335000a10340cb81411a5e091c002870110e6212c1f4918b056608145ba4017882e005c4208216806b00d405a8b54801f2dec01a800f00b22d543098035151a2c941918141175209140288af1069e451c79786ab0fce1f8c1fc8b870faa1d6c3fd8dc31a9a0acc02f86530b1e1a8202fc6f10e6a1c3470e805e80a32a34122832300f601441598dc30fa61f5441b87ff1fea465c5c3889713c901ee5468653083d017e16a8a5280b3003c0a08a7b00b2184c6f780ff1639016607f8b0280a70b544ff400f96f6050401a800f066a1d041f287130c8e0b5451c400f8c262dec5b8848f01562bc41a78a8d048a261c3a0914721e21f9c5c388490de2003c5d8841707ca31948d187f10e6a14540f986530786479407582b3003500d62ab8b40804b1494692401b836a006c0c8401f858206f47ea4017882e0fc43a081c70582316c638809d07be07cc097400d800e0382005c2c10b4a017c0e191e2800f002c00388730e01001e0038017001a002c00f840d1c5a1bf436d8972803f005c00586ff00161b7436d890a800f000c01a801f002e1f440058025000e1bf436d88dc800f001c04280891f7623ec122898c804b1f4401240358fa2002c06082410006009608880170fc6002c6e488d4803f005c0058e3d0c0a255200bc00311e21f440428089002e007c12082d711b5007e00f801700161f440428089018204fc01a802512e900d61f5800d01063f6c0d68703028604cc4b78bf90069007e00b800b0fa2)) (q (ReplayFast.packedGroup 6 0x21e5bc805d1c5a21c46e98003010a2a7405c80bb152e2b1440b8653010d02ee02e80b9000623dc18d8a3c817302140018a9d16f238b443e880110f21d6c36b8a3d14d60c8c09c90b3175e2ae41fc8a97011f0a1c1b086f507d63b6c155405d82822de400d8def147a2dec0258a7a803700c400d8b7b010a2c745bc8a3d00960174542401b806225dc5bc8a3d1c5a21c443e8dd3011e0c6c00d408f96f2021458e80ff150902261208b79006202140a080891a5e2c72044cb79006228f474e8d2f12ee2ba438080d910e61f4c3fe87e306e20d341f5831b150a370c80091b48063000c0428b79086a02245918a9d14e202e412080311d3a2b0a044cb7901822de4044870110e61f8c51e843500062aec0478f2504820ddc09480af87d609446c98b51047e1742044c08916f2167c0478f25086a02bc05c824104a202ec3ce80cd14de1c043798873233a1b4a066c0ff16f102ee05c824116f202bc5bd86d701e62de421a870110e61f8c1b886c10c022a0c54383e70c26005205cc0c116f102be21a800314d61c0443988790fa21d6c1ed80ee81132de421a80030dba0304120808901e63a74535408996f210e455d408784122ae200dca3d07ee2ba40428b1d16f2006c5bd8125102e022455b408596f228f405780850672021c2d180aa810b02145bc807700fe2e940098b7b1c5a21e43ad80b9174e43142c49198817301dc2a98a3c815f2de463a80ab010f2dc4042c14116f2021401e843915a902165bc8a3d010710d416a407785aa28f2032c3eb041e436a012c0250c222c7202ec00f0e0221e43ad8eca80af000c39f8273089e108405d90930de60c5433d813f0afe3f4463b4047870609ca019c06b058219241f483df075600cc09f401184ca004200ac0570c0e2d1406f80b900ee29cc041834f070601dc36f806500ae450c0428fc707d22d2451b8b3f237a2224445888d0fc61fb48a28373122e0904094804700ba00545a3405d99f20eac07b805d0f4a151a00ac84b0b3221a41bf8de10a6a14cc1148014810701dc0328057228602145a480831601021603280570e863f447f083eb13f1020e38a86590202033403380cf0806100404290f11fea0d4441c883b04ea374c42e8e47211a1a74041869e810b02bc200840300ce165432c86df048e090c5f187bb0f861ef440a8085064e1a7c42e885f10b620ec41e8dd3221e331484684551e86021c2a48353108902be2ca86590dbe038433a85d509e602ba070c4f109fa438a067c86d0b1e1b0a066c5950cb21b7c2eb8847107a223442f9265211901de38a807701c22d2432c80b9019a019402b9143017203845a48077157e0d8402b86ef0e2a04041dd824502ad033620f81008173000c54f4077817203345a1800300ca015c5cb80768173015c07c80b880ef450c54c406580062a7c51b806502d62d0a032c057017201dc2d88335019e29dc032813d0839033e0328b0100ee033c5a486451a11033e03b8a73083e196402b8607168902d632c841e80ef19245a385b1169a1c4402b8f97169228dc5a08b3f00ee166a032c065016a19245a340b5882a2a7c02b8607168a03ac5a183350e2202d40708b4900ae0f2c20a870d01da2b4406788e681db03ac5a1834f0d5629ca075c0650c8e2d1a032c0651692038630a805680cb019406fcb4d019b184402b406580ae01943088b4280cb02d406684150856015c3038acf15421b8c1a7906d00ca146453a40cd8b621a6430e842b00ae03341fc88590ca1033636f8064817318545a440b58526015e05a8b43020a015c68440b59696015c38088711ba621cc42587e3107616c419a8003168e28dc54f908108e238bc05a8b490c0a2d1486c83eb069a183c0be8b7a816b2d2c3808873107642042388a3710ea16c419a802314e60fdc59f8ab30db61b4429b8b7b0cae02da02bcb4b00ae0cd45a180b50006008c54f8d2f048202e43a4813f024629ca05cc07f168502d602b8b4b016a015c5a580b9019a2d2c0018b43153e34bc1208cc713f103365a5805701722d0c19a807f14e6008410f402b87ee00ac10f40b980462d0a02bcb4b000602e406f80570c1a2d2202bc70110f21d6c43987d100ae030412080ef0199037e05c83830b3e3c942d880df02022d2c38088730fc61bcc060824106e20d342aa40df9696000c21a8a68819b00f454c40c9902e022205ccb4b00062b3405c88730fc603041209145153d02e65a58dcd159902de426888b1fbd02d60a28b42816707842a68060811f098c060405386ce2fe200dc01b00970b041f5864900a60bc44a3833b04b6012c1cb809303a9012e16083eb0c92014c178825b128e0cec047804a80a70fac046809d013e0754025c1a9034e02da00ace870029006e009806a802f004c07a80170426291a00bc0f50026005c00d84170e82468c1df8734802f03d400b401b872602d42af4017948e004e00d843500261d0420b8fa923461cd400b82d508e6096410a80b8802f006c0098741082e1cd48d183e5002e2fec12f87f08027006c00b80030026030409482410315004e37886c90036005c3a080130a8e17246ee8a3c8037006c055801716e1006e38088790eb6312c329801b08320fc400b8741076616d478b8449063e1a7c4c1401b802e1d041f284170166014c378804b1a7a1cd433f87f103e6006a029c0b30192) (ReplayFast.packedGroup 6 0x1834028802d06c2004c09f825104c600147f884210de61e74369859f1816045c0244005802604fc120804700a21c0443c875b10e61f440028a27149229140778323237e290a023c047002627ea028c01f009b004c51f40478026007c09f825d147d00f62b4801a804b37fc00d40218a6e006a009c02100260094011c06d003500860118005004200f4023853b0a72034c03c404780460014010803d0026007c37c8ab316e2004c0128023000a008402b800301820134023403d8026018c0124023804614dc00982190049008e04180788027184c00f8b71000a004c1fb922900ba14dc10c806a8027001400f861305aa25445b8806f07d60242002c005002610d4053802c802700141f28003002600945ed83b301d200f42088ff9227e042411a80c10746094416d815f2156264c1c08fda802715640028435015a00140018d170181001600f8005026228fa002c07d067201442d18013003e2e1403e8051004a0ce41f280130df2008c837805d000a224c13088848047007c03f8023170101fe00f8b7e80a309cc00f805080fb007c51f801305aa01e47a581be80f3007c5b84057843e0c6a026c2c52461008e026801f8046007c05580570672168a02bc13f048234bc1f6402b9fb6006a00fc01f00d61c04439883b0056416c120813f073a006a015c01f00d60d84521801b00da01da00fc01f004619241f486990df205142068f0a803f008c00f805700f209cc09f8701048221cc41d905b00fa2c54583802b161d01f6011801f00f204fc120870110e620ec82d889b162201fc5c44079803e01e458880ab1d72006a03cc02300ae007c124814506c201dc5844057803e004c02b8b10803f051400f800300ae2ab4697801b048201b409f4057804616c45cf8056803f007c0a283610036292403bc53702c5007e011842b003e01ac03c807707f2006c0638a4480f310ac0358e2d10e2374c439884b0e2a008c03c8087110a02142b8807d1f9618141834087804610ac03580791c5a21c46e98873109620ec1fc90af010e416c03e8241027e18140d68b72810f006c7c38a4280f3008c38a808707f242bc28f8078810f38b4439883b004622142b885a9010a420482d84710482051c09f40859c762daa00fc023028a11ec1fc87ef0ca625ec03b801b06c22f64031801f22fa04fa03bce3b16d901ce2b3801a80bf2f8400d4023828a008c02f801b20b227ec031c06d037d017e16a870110e620ec09f88d71485005e00b80bc80bb06b4160828d1dba2e4c1c78bee80a32dc429b8219147d013632b8c7316cd010e2ee85e70da500d65258a1b172e27f2016c61300490016437800508d9009601a80250482000c6834025806a00940218f2519f604ec6c9804d19d600b2026c025006a010c67d847f1e4a04ec12e80ae808f11fc7928993026602ba021c083004900d60608025828a2b5c012804719f604ec023810f003500ce8bd83b4804b02ac5b88025006633540558ad68067105401a803302523f6c02183f115c5010e29b813f0296065201ac033033a009409f82411d3a02ac50f40338132004c0558b85049202ac5c08015015614740268b7f232a194c32c820916f900960558415154d006e012801a806310cc00a40258066003c3a28a3d07e200942ad806318d62b544ed8b650a4a055420783cb1a49009600782930037006c58b800f0c2a2c8c0188b1f006600548c380248063181c007401b80062a9400d855b001d006e00786070062276c0218207006a091402f805d0b62003c00d80511306046202fc031027a010a028c031006a2bbc05a8aea806300c4028405d869e0ffc3f2405196ca276c10380350ae6312456a4031801e10ac51e805107ee413c018811880a300c401a842b00a23bdc6248a6f11c20464007403580ba2dec01a8a7b001e1cf449f8a3c80bb017401ac00f16f600d45b8405d859228f416a800f16f61cf41658a3c808700c45b840338aae003a018c611001d006e30a800f801e18345b88003154a006c5bc8a3d001e2dec5cf84628037003c5bc8085003618340188b1d1c522ba2018cb79028a006e018836116f21c044388dd310e6212c51e83f70036183c5b98605001d006e00d803180622de40118a7a80634624007402b87f638ea00dc01b16ea000c007802b1479006e21a8b78801f2de401884350282006c5ba803316ee2de40188a3d0e2a003c1fb8085003601ac3808879108e2d940bd8b730842010a019cb77003600cc5ba4043850e1bd41b0841a8067021400d8b7900d61c0443a8a3d00620fdc5bd86d7006621c46e98873109646fc7f4832707f2010c1b0860f215e01cc5d2404380622de45bd91bf0dae1c044388dd31fd221e43ad91250cd2078c27982c910e6212c69782430aba253415a4033963a2c8432b8361016d00c603b801b96f2000c018801b00be006c4c18a3d06362de400d8031028a2e9a00dc08516f2022400d805d010e37bc0218a71011e00cc3f790b90ca6082458f4033810a249438a8b7907f200ca047ca3d010a2de400d80871bde010c53889250635010e5bc801b010e37bc02e8e2d10e2374c43e8a3d019202e45378043150e0d8404787ef07f20332047c08f07f202ec44240cd80e625a205dc7170b1502e60448a3d07ee1924135831b16f2017451e83f70112192413586d70e2a021413884290065))) (q (q (ReplayFast.packedGroup 6 0xd61c380bf08a611547038db08067156c002402d800a12440528046804f1864002401f8c22001200dc01f05063102006c0050796001400d8545001a156c3a28027092e08f46fe80f5054634b405e4027800a009c2ab80230a49009e013802d000a156c0198615137900ce00681a5140900b6013802d000a00342ad899f000a006c2a285570ab6001405380e30066300c4cd89390e5a05d40584027800a0a4c013402d85260012013c0050c22001401381a50aae105400d8471001a00b450a8a59024e288a019c00501c6067c063402d800a1c142ab84150036181c8888541001a029c6d880331ae21d5c0528035141d009e002855b001a269a00dc3e5000a156c00d82ad0e1600343a28451007e112200dc0050aae185429280050c0e1c2c0068557082a156c0138030801b00143a2870b0ab61d34006802100a1004e6d78db9016a36d2006c0050aae003438586070c2a1d143a6806b1bd2401c018400d800a0fc47f580050c2a00142e1860700721c1438583f10a8a417c2a084710aae10542ad87450e9a05fc3918d6317ee004c4e0801b00a60ce414a84410876221c016803d001a27c44f789eb13e6029c708400d848a26f44dd800d137d00f64d98245138d00b600287450bd627344e389cb11ce272200dc00507e215142e186070e0a1c2c2a0874500660b9c24b8fab00ae072a009c0050ab60fc438587450a8a05fc6b185570e9a1c8c02585c30c0e00e43828541007a43a4016830b002601345ee8be5187a03942788055003600cc24b8fab00af0f5409a4055800a042c382870b0482014c21d829512ce002403a81df060a0e1c05c806080a700143a281a0809b00142a285410e8a155c0e58c330025012e3588524807b00142ab8bf3007a348405780ab1a463494303806e807b2fcc016c0050a8a155c3038039002e03f418540258c0e0012011c6150009007e673827b1139006e60b8d0d02e2333200bc0ad0a42338a009c7a503720262008cd9f015e3682007cc39001e02ac05680d71b3e3c746d0400f9a9e30e4352817505da337a005cdab187e02bc6d8400580ae001416a895107d60214010852f07d60214005805318f220c2005c083011e0262002c00b0046002c00884250846105c1f5806b0e5248a46ef8005010a09dc0e484b906660b8c00981330abe0f842868511033611dc600400580d6002c0088087010a0fac00584172452108c3978425001e1874001804d00ca00140098943004202641c291b1211e0f4c174824120b6418402c4013811a04aa008c00b002e3bf400882bb00360b7400f801300160fac04280870325007e1f586cb010a0f72009c00b0e6e004c39d401b80220aec1598efd001e002c001804d00ca00141f5801b010a0f74368834d0d9600f404c8735010e0224269870d01b63e9c04e884d05e6072c1a4836e80370214009800f00220aec77e861d00160fac1ee86cb0e6e01dc04487130d120b8c1708d13042203ec08e85ba8027002c1f58725010a0f74368803c80230fac04283de801f002c025801e8017003c032800500aa007c2cb8085005a009489f8ae500160fe402e801b013215c404a85310da2020c03f871d1c02066c1598011205601341a7801280bb002c04280251726024c5f7850d00bd002e0128055003e021401683eb1dfa0f743688099007a002c269857122d60172012c08507d61d247e3802507be0f7417186d10392026401e850d1d5d009602a8085005a0fac1fc806d057a0b8c1e981c90396018c0f58025003602642c2808300fe01e2012c01f09a6450402e86f5211e46c4272802500f347b409b8df280db0fe400f808507d60f8436886cb0d9e0d8404c803d09a644bc0368e8d22820c642fc805c80ab02141f582c1072e048c1ef80930122003c0c38748801701545c983eb0016026401e912f0d2646c4187850d0b4e07245f7834b1dba1b2c16e85f90532111a036c3eb07c20f7c0fc8ffe80cb033c306806d019e0fac04280cd21ee0254032850d01321b44041807f07ba0f3c0cd843f087a027c0bc4065819a021402a8b93012a0fac06d807917de3abc03286d10d9e0da41b383df09720b7c04c8bf10355033e001804d19f2007c1f5808521ee033404380890e523bf41ef83dd05660aec368834d0d9e036c04c809d09a60e140e58601035604a402e824106ea16643f040cd810a0fac00d8025007a024c366846b0c9e066c1e78bf50b95006e042801a819332b46cc82d11ae1031e692816f1aa903068a986ed0a5902f60108072817712942494015890e005205cc485002902de2458014816b129c00a40b38a360052057c4a9002902b62558014815712b400a40a78a3a0052052c48d0029006e2b5801a813315b400d409189be006a047c4e1003502262bd801a810f15e400d4085835a006a041c53d003501fe29f801a80fb13f4059407987ca062203bc04918a501be2828f7680c70fa40c0405189a216fa024cc6d0c2a015a023c70b1aa5003e0018057173e01bc023802d009a0124028857307fe0d3c62480a5001e07ec03181ad04ed011e124804680df0d8403b800e80db1d2449f406b9f72006a002c0051705018e00289e480bb00145c34057800a291a028c00515bd01360028aae809300145b74047800a2c4a016c0051721007e0028b8a8027001457c8afb0cae2bfa002c01f009a) (ReplayFast.packedGroup 5 0xac01b8025006627d201bc021004a00dc57b8b69040e05b40aa8d0114c2006403540378042009456c8b69008e05546918037040e340201bc16d00a600145f980ad0015008601e8021005600cc01d402b80920172010c0210056012401b80270073029c0144021804a05540108049004e011c69180a5007200a6292800a8043055401480270042029402b8d2280bb00cc013852500e2002a000d0a300020a9c156829b199a336c0c68008800f02d46918ca91b66077c072921909e60a6c3b78007001101666cf80b51b4100460088c388073029c01c40158082005202bcdf1200e01ca006c00d0181015600681cc800b00340ae800480a700340a9800480a30034054404f801a0a02026c00d0475012e00686ec808f12440024041801a454a01fc00d23d900f60068b06807700344ea4039801a2cc201bc00d158d00d63858004805700345654029801a2cd200cc00d0c6900560068ec6801700142ab80050ab600a40158005001a00a4672800b0e0a005461f803b003247b410e9227006a34ec086812d0f0a1e2c3cf8769006e34940ec81a2806f003410e91e7244e47b4005800303d23bc44b082791b320fdc1198d611ae100d6005894903721ed46928cad01ba042c79a4019802a30fc6aa80e70052339401d800b003234ec0868ebc8033002c6aa8029002a30fc0738ce5007625243c38d24802b001401280351b6201a40148ce50032428c15382ad044632b4308829b1ae236646aa80410232002466b8939044e197c3b98d25002a042c03d4035800a37c400590070922229c6db4029800a1c1438480290016181c8038fe31b6e12842898733114d00a66d880690a8a36ac01890a3031e00dc91f82a7055a32b414d8d551a4a03746b880c91b32011400481d305f2197c05b809a801700d40138029061600e46f88545001500e600680391aaa00a401a830b02da08742a181b7013100a60068005007235540f4816d02ca300c014812106ca1bbc369821d030a046201cc035187e05b40ba8c9919ca0454755894900bd00d60028557000a05b401a8039018e33940278c351b32428c656923f01ba34942a28dab008a181c14d82a700b600246b88db1044e197c17c867908aa02dc0458274807300140b68557003224e43088118806f00142ab827b018648fa01ac00d01f605b48f69227128a20943da81ed1a4a34ec6db80352146088c25e8dab1b6211542a684fd0176407c406403582da03ec6568035006e011404084c71b5500d601a829b001100d600688251a4a05b44a281eb1b460e1c18291ed01f6489c3da8d3b022607b46db82231b5600d46b8829f20622e6425e807d1b61)) (q (ReplayFast.packedGroup 4 0xac2003c1af0099001600080271729000601e8033004e001438a8025000200fc00a84a10012001c2a2818f0061001e0058027006600fc25087150032005c011804f001a428c1118059000e488a006d0d311721c5c62140098066009c02a400180660034051800b004a00cc013800d00b6428c002871500460a6c15682a700122e640078011002600046a58d51192a34fc39180a106f63562009c033004e428c6908c851a36343439180a106f634a2000c00b09e200cc013805b214605bc0008d95194e33846b680a1012e0dec009400183a600cc013805b0a8a1c8c66d8ccd00020dec02080d1019500466918da91aa615140b78ce2801f019c05a8d231aa632a46cb8d6f03a6011417c82d10cde02cc04d400d8066009c0028715004a43a42a28c19001a002c01880ab200e128481a8c411886012c38b800e801b008c012806f0066009c8748545000a1c5429480c5001a171490f80110d2e1c5c00d4005804e00e402480050052029c0248b6c800b00140158038800b009c01c8025008e00dc0528021000a081c016400582da014c0028c3d001600c42a280168073009c01b8021004a00f40b682070072029401d802315fa029c005806f00a2354a01cc027004600e45d1403d8046017201dc16d014a05546918d01007e128201bc027006e) (q (ReplayFast.packedGroup 1 0x60118033000247240b4816701aa00bc08f800500860a2a002c00102d2035c0b3890f01860014003800102ce243c0b480d7018606bc001801f0bda) (ReplayFast.packedGroup 0 0xd4013803312a20004001801f0039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30210 : (runProg 6 (evenMask 217) (s30210,get4 s30210 0) p30210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h64 h84 h93 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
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
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z768 48),(R Z4932 u14 14),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1562,Z6776,Z1562,Z1562⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u84 Z945 84),(R (R Z5267 u38 38) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1761 u102 102),Z6905,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2863⟩,⟨⟨(R u71 Z368 71),Z4318,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z7192 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z574,(R Z4639 u45 45),Z574,Z574⟩,⟨(R Z1340 u122 122),(R (R Z5740 u38 38) u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7591 u28 28),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z809 u112 112),(R Z4961 u14 14),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u93 Z1592 93),Z6812,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z294,Z3986,Z294,Z294⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5358,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1816 u107 107),(R Z6972 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4434 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R Z5628 u45 45),Z1186,Z1186⟩,⟨(R u48 Z2050 48),(R Z7249 u28 28),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3242⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4735 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1387,(R Z5810 u107 107),Z1387,Z1387⟩,⟨(R u121 Z2541 121),(R Z7734 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R (R Z5007 u14 14) u38 38) u102 102),Z864,Z864⟩,⟨Z1644,(R Z6845 u28 28),Z1644,Z1644⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4077 u14 14) u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1058 93),(R (R Z5432 u38 38) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u116 Z1856 116),Z7061,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2946 57)⟩,⟨⟨Z483,Z4498,Z483,Z483⟩,⟨Z1223,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7406,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u126 Z3294 126)⟩,⟨⟨Z690,(R (R Z4788 u38 38) u102 102),Z690,Z690⟩,⟨Z1433,Z5859,Z1433,Z1433⟩,⟨Z2596,Z7847,Z2596,Z2596⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u84 Z905 84),(R Z5050 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1694 65),Z6884,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2838⟩,⟨⟨(R u7 Z336 7),(R Z4224 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R (R Z5463 u38 38) u102 102),Z1109,Z1109⟩,⟨Z1914,(R Z7129 u28 28),Z1914,Z1914⟩,(R u57 Z3030 57)⟩,⟨⟨Z525,(R (R Z4550 u38 38) u102 102),Z525,Z525⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5704,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2332,Z7465,Z2332,Z2332⟩,Z3341⟩,⟨⟨(R u7 Z723 7),(R (R Z4855 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6726,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u116 Z2645 116),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z778 48),(R Z4937 u14 14),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1574 u29 29),Z6785,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R Z5288 u45 45),Z961,Z961⟩,⟨Z1770,Z6912,Z1770,Z1770⟩,Z2868⟩,⟨⟨Z387,(R Z4334 u107 107),Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z7203,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨(R u108 Z579 108),(R Z4646 u45 45),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1363 u28 28),(R (R Z5747 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z7602,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R Z4982 u14 14) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1604,Z6818,Z1604,Z1604⟩,(R Z2745 u61 61)⟩,⟨⟨(R Z298 u102 102),(R (R Z4007 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1013 84),(R (R Z5368 u38 38) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,(R Z6994 u28 28),Z1822,Z1822⟩,(R u116 Z2910 116)⟩,⟨⟨Z440,Z4455,Z440,Z440⟩,⟨(R Z1203 u20 20),Z5639,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u102 102),(R Z7256 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3247⟩,⟨⟨(R u93 Z631 93),(R (R Z4742 u14 14) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1391,(R Z5826 u45 45),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5011 u14 14) u38 38) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1654,Z6853,Z1654,Z1654⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4086 u14 14) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨(R u116 Z1860 116),Z7077,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2956 121)⟩,⟨⟨Z487,(R (R (R Z4518 u38 38) u102 102) u107 107),Z487,Z487⟩,⟨Z1228,(R (R Z5660 u38 38) u102 102),Z1228,Z1228⟩,⟨Z2200,Z7420,Z2200,Z2200⟩,(R Z3315 u112 112)⟩,⟨⟨(R Z702 u110 110),Z4808,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1437 84),Z5864,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2605,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z5196,Z909,Z909⟩,⟨(R u65 Z1701 65),Z6888,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2849⟩,⟨⟨(R u7 Z340 7),Z4262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1123,(R Z5482 u45 45),Z1123,Z1123⟩,⟨(R Z1922 u102 102),Z7138,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z544 u107 107),(R Z4598 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7502 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3355⟩,⟨⟨(R u71 Z736 71),(R (R Z4868 u45 45) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6741,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u116 Z2649 116),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,(R (R Z4944 u14 14) u45 45),Z795,Z795⟩,⟨(R u93 Z1580 93),Z6790,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u116 (R u84 Z2707 84) 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3895,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5310,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1782,Z6926,Z1782,Z1782⟩,Z2874⟩,⟨⟨(R u1 Z396 1),Z4358,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R (R Z5605 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R Z7217 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u108 Z585 108),Z4702,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1373,(R (R Z5752 u38 38) u102 102),Z1373,Z1373⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z7615,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4987 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2755⟩,⟨⟨(R u7 Z306 7),Z4030,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),(R (R Z5372 u38 38) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1845,Z7003,Z1845,Z1845⟩,(R u116 Z2916 116)⟩,⟨⟨(R u106 Z470 106),Z4463,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1210,Z5644,Z1210,Z1210⟩,⟨Z2083,Z7275,Z2083,Z2083⟩,Z3257⟩,⟨⟨(R u93 Z641 93),(R Z4750 u14 14),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),(R Z5833 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2560,(R Z7749 u28 28),Z2560,Z2560⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R (R Z5030 u14 14) u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1658,Z6864,Z1658,Z1658⟩,(R Z2821 u102 102)⟩,⟨⟨(R u71 Z328 71),(R Z4107 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5453,Z1088,Z1088⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7090,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2963 121)⟩,⟨⟨Z499,(R (R (R Z4524 u38 38) u45 45) u102 102),Z499,Z499⟩,⟨(R u57 Z1244 57),(R Z5683 u45 45),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u44 44),(R Z7445 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3321⟩,⟨⟨(R u7 Z707 7),Z4832,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1476 93),Z5871,(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2629,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z5239 u45 45),Z928,Z928⟩,⟨Z1712,Z6892,Z1712,Z1712⟩,Z2853⟩,⟨⟨(R u7 Z344 7),(R (R Z4271 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1127,(R Z5486 u45 45),Z1127,Z1127⟩,⟨(R u7 Z1984 7),Z7153,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z548,(R Z4618 u107 107),Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5726 u38 38) u45 45) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z7526 u28 28),Z2401,Z2401⟩,Z3373⟩,⟨⟨(R u71 Z745 71),Z4891,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1542 126),Z6751,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2656,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z805,(R (R (R Z4955 u14 14) u38 38) u102 102),Z805,Z805⟩,⟨Z1586,Z6807,Z1586,Z1586⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z3939 u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5340,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1791,Z6941,Z1791,Z1791⟩,Z2878⟩,⟨⟨(R u65 Z421 65),Z4422,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5621 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2035 48),Z7233,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u108 Z591 108),Z4729,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1379,(R (R Z5793 u45 45) u107 107),Z1379,Z1379⟩,⟨(R u57 Z2518 57),(R Z7692 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R Z4994 u14 14) u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,(R Z6839 u28 28),Z1638,Z1638⟩,Z2764⟩,⟨⟨(R u7 Z315 7),(R Z4058 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u29 29),(R Z5392 u45 45),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1850 116),Z7028,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2928⟩,⟨⟨Z478,(R Z4478 u107 107),Z478,Z478⟩,⟨(R u84 Z1219 84),Z5648,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7356 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3261 u125 125)⟩,⟨⟨Z680,Z4778,Z680,Z680⟩,⟨(R u84 Z1428 84),(R Z5837 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7762 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z5044 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),Z6871,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2830⟩,⟨⟨(R u71 Z332 71),(R (R Z4210 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5459 u38 38) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1897 u45 45),Z7104,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z3020 57)⟩,⟨⟨Z514,(R (R Z4542 u38 38) u102 102),Z514,Z514⟩,⟨(R u121 Z1265 121),Z5698,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7452 u28 28),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3333⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4850 u38 38) u102 102) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1490 93),Z6719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u116 Z2640 116),Z3546⟩⟩,⟨⟨⟨Z163,Z3862,Z163,Z163⟩,⟨(R Z941 u20 20),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z1746 106),Z6896,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2858⟩,⟨⟨(R u71 Z364 71),Z4296,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5504,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z7183,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4630 u45 45),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1322,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1322,Z1322⟩,⟨Z2441,(R Z7578 u28 28),Z2441,Z2441⟩,Z3382⟩,⟨⟨(R u71 Z751 71),(R Z4925 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,Z6759,Z1553,Z1553⟩,Z2665,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,(R Z4933 u14 14),Z775,Z775⟩,⟨Z1563,Z6780,Z1563,Z1563⟩,(R u116 Z2697 116)⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u84 Z948 84),(R (R Z5277 u45 45) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1765,Z6906,Z1765,Z1765⟩,Z2864⟩,⟨⟨(R u71 Z369 71),Z4322,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5590 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z7195,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u108 Z3103 108)⟩,⟨⟨(R u108 Z576 108),(R Z4640 u45 45),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1341,(R (R Z5741 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2451 u112 112),(R Z7592 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u112 112),(R Z4963 u14 14),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u93 Z1594 93),Z6813,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R Z295 u102 102),Z3990,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1010 84),(R (R (R Z5364 u38 38) u102 102) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1817 u107 107),Z6976,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4438 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5629 u45 45),Z1197,Z1197⟩,⟨(R Z2053 u38 38),(R Z7250 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3244⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4736 u14 14),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1388,(R Z5815 u107 107),Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R Z7736 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,(R (R (R Z5008 u14 14) u38 38) u102 102),Z873,Z873⟩,⟨Z1651,(R Z6847 u28 28),Z1651,Z1651⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4078 u14 14) u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1064 93),(R Z5435 u45 45),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1857,Z7069,Z1857,Z1857⟩,(R u57 Z2947 57)⟩,⟨⟨(R u106 Z484 106),Z4502,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1224,(R (R Z5657 u38 38) u102 102),Z1224,Z1224⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7413 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u126 Z3301 126)⟩,⟨⟨Z692,Z4793,Z692,Z692⟩,⟨(R u84 Z1434 84),Z5860,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u116 Z2598 116),Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z5052 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1695 65),Z6885,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2842⟩,⟨⟨(R u7 Z337 7),Z4231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,(R Z5476 u107 107),Z1112,Z1112⟩,⟨(R Z1919 u102 102),(R Z7130 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3031 57)⟩,⟨⟨Z540,(R (R Z4551 u38 38) u102 102),Z540,Z540⟩,⟨(R u121 Z1276 121),Z5706,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z7469,Z2334,Z2334⟩,Z3351⟩,⟨⟨(R u7 Z725 7),(R (R Z4856 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6733,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u116 Z2646 116),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u14 14),(R Z4939 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1577 u29 29),Z6786,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u116 Z2704 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R Z5289 u45 45),Z969,Z969⟩,⟨Z1771,Z6920,Z1771,Z1771⟩,Z2869⟩,⟨⟨(R u1 Z389 1),(R Z4335 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R Z5602 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z7204,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u108 Z581 108),Z4679,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1364 u28 28),(R (R Z5748 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z7605,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z821 1),(R (R Z4983 u14 14) u45 45),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1606,Z6822,Z1606,Z1606⟩,Z2746⟩,⟨⟨(R u7 Z303 7),(R Z4014 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5369 u38 38) u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,(R Z6995 u28 28),Z1825,Z1825⟩,(R u116 Z2911 116)⟩,⟨⟨Z443,Z4456,Z443,Z443⟩,⟨(R Z1205 u20 20),Z5641,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7262,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3254⟩,⟨⟨Z632,(R Z4745 u14 14),Z632,Z632⟩,⟨Z1392,(R Z5827 u45 45),Z1392,Z1392⟩,⟨(R u121 Z2550 121),(R Z7743 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R (R Z5023 u14 14) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1655,Z6858,Z1655,Z1655⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4090 u14 14) u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,Z5442,Z1077,Z1077⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7079,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2957 121)⟩,⟨⟨Z493,(R (R (R Z4519 u38 38) u102 102) u107 107),Z493,Z493⟩,⟨Z1232,(R (R Z5661 u38 38) u102 102),Z1232,Z1232⟩,⟨Z2204,(R Z7434 u28 28),Z2204,Z2204⟩,Z3317⟩,⟨⟨(R Z703 u110 110),Z4810,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1438 84),Z5866,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2611 u122 122),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z5200 u45 45),Z910,Z910⟩,⟨(R u65 Z1703 65),Z6889,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2850⟩,⟨⟨(R u7 Z341 7),Z4266,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1124,(R Z5483 u45 45),Z1124,Z1124⟩,⟨Z1923,Z7145,Z1923,Z1923⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z545 u107 107),(R Z4602 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1288,(R (R (R Z5721 u38 38) u102 102) u107 107),Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7522 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R u71 Z739 71),(R Z4870 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6743,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2651,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z796,(R Z4947 u14 14),Z796,Z796⟩,⟨(R u93 Z1581 93),Z6794,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3923,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),Z5315,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1787,Z6927,Z1787,Z1787⟩,Z2875⟩,⟨⟨(R u1 Z398 1),Z4359,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5606 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z7222,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u108 Z587 108),Z4706,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1374,(R (R Z5790 u45 45) u107 107),Z1374,Z1374⟩,⟨Z2507,(R Z7633 u28 28),Z2507,Z2507⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4989 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6831,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2757⟩,⟨⟨(R u7 Z309 7),Z4038,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R (R Z5382 u45 45) u107 107),Z1023,Z1023⟩,⟨(R u108 Z1846 108),Z7016,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u106 Z473 106),Z4466,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1212,Z5645,Z1212,Z1212⟩,⟨(R u57 Z2097 57),Z7278,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u93 Z644 93),Z4769,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1425 84),(R Z5834 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2570,(R Z7751 u28 28),Z2570,Z2570⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,(R (R Z5034 u14 14) u45 45),Z895,Z895⟩,⟨Z1659,Z6866,Z1659,Z1659⟩,Z2825⟩,⟨⟨(R u71 Z329 71),(R Z4114 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z500,(R (R Z4531 u38 38) u102 102),Z500,Z500⟩,⟨(R u57 Z1245 57),(R Z5684 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2213 u44 44),(R Z7446 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3323⟩,⟨⟨(R u7 Z710 7),Z4834,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1484 93),Z5872,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2632,Z3530⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z935,(R (R Z5247 u38 38) u102 102),Z935,Z935⟩,⟨(R (R Z1734 u38 38) u42 42),Z6893,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2854⟩,⟨⟨(R u71 Z361 71),(R Z4278 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,Z5497,Z1128,Z1128⟩,⟨(R u7 Z1986 7),Z7155,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3057 121)⟩,⟨⟨Z551,(R Z4619 u107 107),Z551,Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5727 u38 38) u45 45) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2407 48),(R Z7528 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3375⟩,⟨⟨(R u71 Z746 71),Z4893,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),(R Z6754 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2657,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z806 u112 112),(R (R Z4957 u14 14) u107 107),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1588,(R Z6808 u28 28),Z1588,Z1588⟩,(R u116 Z2713 116)⟩,⟨⟨(R Z270 u38 38),Z3967,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5341 u38 38) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1813 u107 107),Z6958,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2888⟩,⟨⟨(R u65 Z422 65),Z4423,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5624 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2036,(R Z7238 u28 28),Z2036,Z2036⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 Z592 108),Z4730,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1381,(R (R Z5794 u45 45) u107 107),Z1381,Z1381⟩,⟨(R u57 Z2524 57),(R Z7694 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5003 u14 14) u38 38) u102 102) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,(R Z6840 u28 28),Z1640,Z1640⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z4062 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1051 93),(R Z5394 u45 45),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7043 u28 28),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u106 Z479 106),(R Z4482 u45 45),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1220 84),Z5650,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7357 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3263 u125 125)⟩,⟨⟨Z683,Z4779,Z683,Z683⟩,⟨(R u84 Z1429 84),Z5855,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7767 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z5045 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),Z6875,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2832⟩,⟨⟨(R u71 Z333 71),(R (R Z4211 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z5460 u38 38) u102 102),Z1103,Z1103⟩,⟨Z1908,(R Z7118 u28 28),Z1908,Z1908⟩,(R u57 Z3021 57)⟩,⟨⟨Z515,(R (R Z4543 u38 38) u102 102),Z515,Z515⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5699,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7458,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3335⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6720,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u116 Z2642 116),Z3547⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R (R (R Z5260 u38 38) u45 45) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 Z1752 106),Z6898,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2859⟩,⟨⟨(R u71 Z365 71),Z4303,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z7188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4634 u45 45),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1336 u122 122),(R (R (R Z5731 u38 38) u45 45) u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2443,(R Z7588 u28 28),Z2443,Z2443⟩,Z3384⟩,⟨⟨Z758,(R (R (R Z4926 u14 14) u38 38) u102 102),Z758,Z758⟩,⟨Z1558,Z6761,Z1558,Z1558⟩,(R u116 Z2693 116),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z776 48),(R Z4934 u14 14),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1571,Z6782,Z1571,Z1571⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z5286 u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1767,(R Z6907 u28 28),Z1767,Z1767⟩,Z2865⟩,⟨⟨(R u71 Z370 71),(R (R Z4326 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5597,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z7197,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨Z577,(R Z4642 u45 45),Z577,Z577⟩,⟨Z1355,(R (R Z5742 u38 38) u102 102),Z1355,Z1355⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7594 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4964 u14 14),Z811,Z811⟩,⟨(R u93 Z1595 93),Z6815,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R Z296 u102 102),Z3998,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1818,(R Z6982 u28 28),Z1818,Z1818⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z431 65),(R Z4440 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1198,(R Z5630 u45 45),Z1198,Z1198⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z7252 u28 28),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,Z3245⟩,⟨⟨Z626,(R Z4738 u14 14),Z626,Z626⟩,⟨Z1389,(R Z5823 u45 45),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R Z7738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R (R (R Z5009 u14 14) u38 38) u102 102),Z882,Z882⟩,⟨Z1652,Z6849,Z1652,Z1652⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4079 u14 14) u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1067 93),Z5439,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7072 u28 28),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u106 Z485 106),Z4506,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1225 84),(R (R Z5658 u38 38) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7416,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z700 u110 110),(R (R Z4802 u38 38) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1435 84),Z5861,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 Z2599 116),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z5054 u14 14),Z907,Z907⟩,⟨(R u65 Z1698 65),Z6886,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2847⟩,⟨⟨(R u7 Z338 7),Z4239,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R Z5477 u107 107),Z1118,Z1118⟩,⟨(R Z1920 u102 102),(R Z7132 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z541 u107 107),(R (R Z4552 u38 38) u102 102),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5717 u38 38) u45 45) u102 102) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z7471,Z2336,Z2336⟩,Z3352⟩,⟨⟨Z728,(R (R Z4857 u38 38) u102 102),Z728,Z728⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6738 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u116 Z2647 116),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z785,(R (R (R Z4941 u14 14) u38 38) u102 102),Z785,Z785⟩,⟨Z1578,Z6787,Z1578,Z1578⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R Z5290 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,Z6924,Z1773,Z1773⟩,Z2872⟩,⟨⟨(R u1 Z392 1),(R Z4338 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R Z5603 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z7205 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u108 Z582 108),Z4683,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1365 u28 28),(R (R Z5749 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2463 48),Z7607,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4985 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z6824,Z1614,Z1614⟩,Z2749⟩,⟨⟨(R u7 Z304 7),(R Z4018 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5370 u38 38) u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,(R Z6996 u28 28),Z1831,Z1831⟩,Z2912⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4461,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1207 u20 20),Z5642,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2081 u112 112),Z7267,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3255⟩,⟨⟨(R u93 Z635 93),(R Z4746 u14 14),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1393,(R Z5831 u45 45),Z1393,Z1393⟩,⟨(R u121 Z2551 121),(R Z7745 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R (R Z5024 u14 14) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1656,Z6860,Z1656,Z1656⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z326 71),(R Z4098 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,(R (R Z5443 u38 38) u102 102),Z1079,Z1079⟩,⟨(R u108 Z1862 108),(R Z7085 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2961 121)⟩,⟨⟨Z496,(R (R (R Z4521 u38 38) u45 45) u102 102),Z496,Z496⟩,⟨Z1235,(R (R Z5662 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2207,Z7437,Z2207,Z2207⟩,Z3318⟩,⟨⟨(R Z704 u110 110),Z4812,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1443,Z5868,Z1443,Z1443⟩,Z2613,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z5210,Z915,Z915⟩,⟨(R u65 Z1704 65),Z6890,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2851⟩,⟨⟨(R u7 Z342 7),(R (R Z4269 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1125,(R Z5484 u45 45),Z1125,Z1125⟩,⟨Z1977,Z7147,Z1977,Z1977⟩,(R u121 Z3046 121)⟩,⟨⟨Z546,(R Z4610 u107 107),Z546,Z546⟩,⟨Z1296,(R (R (R Z5722 u38 38) u102 102) u107 107),Z1296,Z1296⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7523 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3359⟩,⟨⟨(R u71 Z740 71),(R Z4882 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1539 126),Z6745,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2652,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R Z4949 u14 14),Z798,Z798⟩,⟨(R u93 Z1582 93),Z6795,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨Z247,Z3927,Z247,Z247⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5316 u38 38) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1788,(R Z6936 u28 28),Z1788,Z1788⟩,Z2876⟩,⟨⟨(R u65 Z415 65),Z4362,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5607 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z7224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3211⟩,⟨⟨(R u108 Z588 108),Z4711,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1375,(R (R Z5791 u45 45) u107 107),Z1375,Z1375⟩,⟨(R u57 Z2509 57),(R Z7689 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4990 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1633,Z6834,Z1633,Z1633⟩,Z2758⟩,⟨⟨(R u7 Z312 7),Z4042,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1044 u29 29),(R Z5385 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 Z1847 116),Z7024,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u106 Z476 106),(R (R Z4470 u38 38) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1213 84),Z5646,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2099 57),(R Z7322 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3259 u125 125)⟩,⟨⟨Z647,(R (R Z4773 u38 38) u102 102),Z647,Z647⟩,⟨Z1426,(R Z5835 u45 45),Z1426,Z1426⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7753 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5042 u14 14),Z897,Z897⟩,⟨(R u1 Z1663 1),Z6868,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2826⟩,⟨⟨(R u71 Z330 71),Z4191,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5456 u38 38) u45 45) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1893 u38 38) u45 45),Z7100,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3018⟩,⟨⟨Z503,(R (R Z4535 u38 38) u102 102),Z503,Z503⟩,⟨(R u57 Z1250 57),(R Z5685 u45 45),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2214 u44 44),(R Z7448 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3325⟩,⟨⟨(R u7 Z713 7),Z4837,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1485 93),Z6713,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2634 u52 52),Z3531⟩⟩,⟨⟨⟨Z156,Z3860,Z156,Z156⟩,⟨(R Z938 u20 20),Z5253,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1735 u38 38),Z6894,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2855⟩,⟨⟨(R u71 Z362 71),(R Z4282 u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z5501,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z7157,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z557,(R Z4627 u45 45),Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5728 u38 38) u45 45) u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2408 48),Z7549,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3378⟩,⟨⟨(R u71 Z748 71),Z4897,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1545 126),Z6756,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2658,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z807 u112 112),(R (R Z4958 u14 14) u45 45),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u93 Z1590 93),Z6810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2719⟩,⟨⟨Z287,Z3971,Z287,Z287⟩,⟨(R u84 Z1007 84),(R Z5344 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1814,(R Z6961 u28 28),Z1814,Z1814⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4426 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5626 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2047 48),Z7243,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z593,Z4731,Z593,Z593⟩,⟨Z1384,(R (R Z5795 u45 45) u107 107),Z1384,Z1384⟩,⟨(R u121 Z2535 121),Z7715,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1641,(R Z6841 u28 28),Z1641,Z1641⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4070 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1054 93),Z5403,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 Z1853 108),Z7048,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u106 Z481 106),Z4490,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1221 84),Z5652,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),Z7389,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3291 126)⟩,⟨⟨Z686,Z4781,Z686,Z686⟩,⟨(R u84 Z1431 84),Z5856,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7788,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z5047 u14 14),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1689 65),Z6877,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2836⟩,⟨⟨Z334,(R Z4219 u107 107),Z334,Z334⟩,⟨Z1105,(R (R Z5461 u38 38) u102 102),Z1105,Z1105⟩,⟨Z1909,Z7123,Z1909,Z1909⟩,(R u57 Z3022 57)⟩,⟨⟨Z519,(R (R Z4546 u38 38) u102 102),Z519,Z519⟩,⟨(R u121 Z1270 121),Z5701,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2288 108),Z7461,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3337⟩,⟨⟨(R u7 Z720 7),(R (R Z4853 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6721 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u116 Z2643 116),Z3548⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3864,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z943,(R (R Z5265 u38 38) u102 102),Z943,Z943⟩,⟨(R u106 Z1753 106),Z6900,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2860⟩,⟨⟨(R u71 Z366 71),Z4306,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5507,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z7189,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4635 u45 45),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1337 u122 122),(R (R Z5738 u38 38) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7589 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3385⟩,⟨⟨Z764,(R (R Z4928 u14 14) u107 107),Z764,Z764⟩,⟨Z1559,Z6772,Z1559,Z1559⟩,(R u116 Z2694 116),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z777 48),(R Z4935 u14 14),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1572,(R Z6783 u28 28),Z1572,Z1572⟩,(R u116 (R u84 Z2701 84) 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R Z5287 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1768,Z6911,Z1768,Z1768⟩,Z2866⟩,⟨⟨Z386,(R (R Z4327 u38 38) u102 102),Z386,Z386⟩,⟨(R u7 Z1148 7),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z7199,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u108 Z3107 108)⟩,⟨⟨Z578,(R Z4644 u45 45),Z578,Z578⟩,⟨Z1358,(R (R Z5745 u38 38) u102 102),Z1358,Z1358⟩,⟨(R Z2453 u107 107),(R Z7596 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,Z6817,Z1597,Z1597⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R Z297 u102 102),Z4002,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5367 u38 38) u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1819,(R Z6993 u28 28),Z1819,Z1819⟩,(R u116 Z2909 116)⟩,⟨⟨Z436,Z4450,Z436,Z436⟩,⟨Z1202,(R Z5631 u45 45),Z1202,Z1202⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7254 u28 28),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3246⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4740 u14 14) u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1390,(R Z5825 u45 45),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z7740 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R (R (R Z5010 u14 14) u38 38) u102 102),Z884,Z884⟩,⟨Z1653,Z6851,Z1653,Z1653⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4080 u14 14) u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,Z5440,Z1072,Z1072⟩,⟨(R u108 Z1859 108),Z7075,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u106 Z486 106),Z4510,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1226 84),(R (R Z5659 u38 38) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7418,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z701 u110 110),Z4807,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1436,Z5862,Z1436,Z1436⟩,(R u116 Z2602 116),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z5056 u14 14),Z908,Z908⟩,⟨(R u65 Z1700 65),Z6887,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2848⟩,⟨⟨(R u7 Z339 7),Z4254,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R Z5479 u107 107),Z1121,Z1121⟩,⟨(R Z1921 u102 102),(R Z7134 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z543 u107 107),(R (R Z4590 u45 45) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7491 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3353⟩,⟨⟨(R u71 Z733 71),(R (R Z4858 u38 38) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6740,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u116 Z2648 116),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,(R (R Z4943 u14 14) u107 107),Z787,Z787⟩,⟨(R Z1579 u29 29),Z6788,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u116 Z2706 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),Z5302,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1779,Z6925,Z1779,Z1779⟩,Z2873⟩,⟨⟨(R u1 Z395 1),Z4350,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),(R (R Z5604 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z7210,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z583,Z4691,Z583,Z583⟩,⟨Z1372,(R (R Z5750 u38 38) u102 102),Z1372,Z1372⟩,⟨(R u48 (R u46 Z2469 46) 48),Z7613,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4986 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6826,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2751⟩,⟨⟨(R u7 Z305 7),Z4026,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5371 u38 38) u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6998 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2914⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4462,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u84 Z1209 84),Z5643,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2082 u102 102) u112 112),Z7273,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3256⟩,⟨⟨(R u93 Z637 93),(R Z4747 u14 14),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1421,(R Z5832 u45 45),Z1421,Z1421⟩,⟨Z2556,(R Z7747 u28 28),Z2556,Z2556⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R (R Z5025 u14 14) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1657,Z6863,Z1657,Z1657⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z327 71),(R Z4102 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5449,Z1082,Z1082⟩,⟨(R u116 Z1863 116),Z7088,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2962 121)⟩,⟨⟨Z497,(R (R (R Z4523 u38 38) u45 45) u102 102),Z497,Z497⟩,⟨(R u57 Z1239 57),(R (R Z5672 u45 45) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),(R Z7444 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3319⟩,⟨⟨Z705,(R (R Z4827 u38 38) u102 102),Z705,Z705⟩,⟨(R u93 Z1475 93),Z5869,(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2625,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5214 u45 45),Z917,Z917⟩,⟨Z1706,(R Z6891 u28 28),Z1706,Z1706⟩,Z2852⟩,⟨⟨(R u7 Z343 7),(R (R Z4270 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1126,(R Z5485 u45 45),Z1126,Z1126⟩,⟨(R u7 Z1981 7),Z7152,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z547,(R Z4614 u107 107),Z547,Z547⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5723 u38 38) u102 102) u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R Z7524 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3372⟩,⟨⟨(R u71 Z742 71),Z4889,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),Z6749,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2655,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3658,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,(R Z4953 u14 14),Z801,Z801⟩,⟨(R u93 Z1583 93),(R Z6796 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R Z268 u14 14),(R (R Z3931 u38 38) u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1004 84),(R Z5319 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1790,Z6940,Z1790,Z1790⟩,Z2877⟩,⟨⟨(R u65 Z418 65),Z4366,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5617 u45 45) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z7227,Z2030,Z2030⟩,Z3231⟩,⟨⟨(R u108 Z590 108),Z4719,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1378,(R (R Z5792 u45 45) u107 107),Z1378,Z1378⟩,⟨(R u57 Z2512 57),(R Z7690 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u65 Z851 65),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z6836,Z1637,Z1637⟩,Z2761⟩,⟨⟨(R u7 Z314 7),Z4046,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,(R Z5391 u45 45),Z1046,Z1046⟩,⟨(R u108 Z1849 108),Z7026,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u116 Z2923 116)⟩,⟨⟨Z477,(R (R Z4471 u38 38) u102 102),Z477,Z477⟩,⟨Z1217,Z5647,Z1217,Z1217⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7337,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3260 u125 125)⟩,⟨⟨Z679,(R Z4776 u45 45),Z679,Z679⟩,⟨Z1427,(R Z5836 u45 45),Z1427,Z1427⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7760 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z5043 u14 14),Z899,Z899⟩,⟨(R u1 Z1666 1),Z6869,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2827⟩,⟨⟨(R u71 Z331 71),Z4206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5458 u38 38) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1895 u38 38) u45 45),Z7102,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u57 Z3019 57)⟩,⟨⟨Z512,(R (R Z4539 u38 38) u102 102),Z512,Z512⟩,⟨(R u57 Z1251 57),(R Z5686 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7450 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3326⟩,⟨⟨(R u7 Z714 7),(R (R Z4838 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1487 93),Z6717,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2635 u52 52),Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z5257,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1740 106),Z6895,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2856⟩,⟨⟨(R u71 Z363 71),(R Z4284 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5502,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z7164,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3069 u107 107)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4628 u45 45),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5729 u38 38) u45 45) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2411 48),(R Z7568 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3380⟩,⟨⟨(R u71 Z749 71),Z4901,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1546 126),Z6757,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2659,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z808 u112 112),(R Z4960 u14 14),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u93 Z1591 93),Z6811,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2735⟩,⟨⟨Z290,(R Z3974 u14 14),Z290,Z290⟩,⟨(R u84 Z1008 84),(R (R Z5352 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1815 u107 107),Z6965,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4427 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5627 u45 45),Z1182,Z1182⟩,⟨(R u48 Z2048 48),(R Z7248 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z599,(R Z4734 u14 14),Z599,Z599⟩,⟨Z1386,(R Z5802 u107 107),Z1386,Z1386⟩,⟨(R u121 Z2538 121),(R Z7733 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R (R (R Z5006 u14 14) u38 38) u102 102),Z859,Z859⟩,⟨Z1642,(R Z6843 u28 28),Z1642,Z1642⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4074 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z5431,Z1056,Z1056⟩,⟨(R u108 Z1855 108),Z7050,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u106 Z482 106),Z4494,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1222,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z7401 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3292 126)⟩,⟨⟨Z689,Z4783,Z689,Z689⟩,⟨Z1432,Z5858,Z1432,Z1432⟩,⟨(R u116 Z2589 116),Z7824,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z5049 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1692 65),Z6882,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2837⟩,⟨⟨(R u7 Z335 7),(R Z4223 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R (R Z5462 u38 38) u102 102),Z1108,Z1108⟩,⟨Z1911,(R Z7128 u28 28),Z1911,Z1911⟩,(R u57 Z3029 57)⟩,⟨⟨Z522,(R (R Z4547 u38 38) u102 102),Z522,Z522⟩,⟨(R u121 Z1271 121),Z5702,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z7463,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3339⟩,⟨⟨(R u7 Z722 7),(R (R Z4854 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6725,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u116 Z2644 116),Z3550⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5266 u38 38) u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u106 Z1758 106),Z6903,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2862⟩,⟨⟨(R u71 Z367 71),Z4310,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z5508,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z7191,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z573,(R Z4638 u45 45),Z573,Z573⟩,⟨(R Z1339 u122 122),(R (R Z5739 u38 38) u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7590 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3386⟩,⟨⟨(R u48 Z765 48),(R (R Z4929 u14 14) u45 45),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1560,Z6774,Z1560,Z1560⟩,(R u116 Z2695 116),Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30210 ok30210)
