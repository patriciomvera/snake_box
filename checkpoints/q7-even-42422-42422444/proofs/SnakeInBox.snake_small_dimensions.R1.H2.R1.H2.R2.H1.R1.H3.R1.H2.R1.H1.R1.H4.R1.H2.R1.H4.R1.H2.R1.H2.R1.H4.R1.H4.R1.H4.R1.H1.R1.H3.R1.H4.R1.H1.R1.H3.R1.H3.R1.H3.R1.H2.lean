import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 10805829789) (lf 954865381221662778) (lf 10805829789) (lf 10805829789)) (node (lf 57729796874311) (lf 6272613635771236352008) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 7453232287984164061210) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 131950724382792) (lf 352267) (lf 352267)) (node (lf 32438613270563) (lf 963886874932985940) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027448519) (lf 8560199052099731406856) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7674638258362913259556) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 85768349843484) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 1103478674856214536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 7453367388276404027404) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 7969903263730184568880) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 1080958476622889004) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 1103509464806129726) (lf 1548449) (lf 1548449)) (node (lf 995415378645057692) (lf 7969930269934786052116) (lf 995415378645057692) (lf 995415378645057692)) (lf 3490121))) (node (node (node (lf 1597573) (lf 954848891969896476) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1053944575440011322) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527523827993837576) (lf 7674584199774221926408) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274569) (lf 7969903251635556663322) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552868493) (lf 116556286296075) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 8855491114249139077204) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 7305577262904345001996) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 7453250308979743342630) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 918820093944234012) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1103478675661520916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881943) (lf 7674521155976508391444) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244321) (lf 7969885260326791331908) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 116554675683380) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 5534653800828964536328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 6125057705276382412822) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 94567329103916) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1053959967663112264) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 7231889363602151653384) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7453250305681208459296) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 126452897726560) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 1035947767908532314) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 7674737338654227218470) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 1035913684256079900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221098) (lf 1103509462390210586) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769431) (lf 7305631310497920057364) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522861) (lf 8191291228506517274698) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 1080966172666970166) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 6124985639985762959368) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 7305703369191469744150) (lf 15772459235) (lf 15772459235)) (lf 3490145))) (node (node (node (lf 1105927) (lf 9060679734) (lf 1105927) (lf 1105927)) (node (lf 126455045701766) (lf 954875277631717452) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724033677) (lf 7969849198544423469064) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925351) (lf 8560226086891635212320) (lf 1925351) (lf 1925351))) (node (node (lf 1695919) (lf 126452897874022) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 128650914381920) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 8560027917512914272268) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 7674755355251759988778) (lf 3244301) (lf 3244301))) (node (node (lf 14563860617) (lf 954857685445673004) (lf 14563860617) (lf 14563860617)) (node (lf 1432179319744348190) (lf 1103509463061299236) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610379350219) (lf 7305703368091958116372) (lf 122610379350219) (lf 122610379350219)) (lf 3522875)) (node (node (lf 10805829787) (lf 1035945568885194806) (lf 10805829787) (lf 10805829787)) (node (lf 56630151012419) (lf 7231799291609604079624) (lf 56630151012419) (lf 56630151012419)) (node (lf 125909316706469) (lf 8560226081394077073430) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)))) (node (node (node (node (lf 548869) (lf 85770966892555) (lf 548869) (lf 548869)) (node (lf 1319069) (lf 954865382027067450) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 7305631303900850290696) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007367) (lf 8560054946807259938842) (lf 15504007367) (lf 15504007367))) (node (node (lf 1400971) (lf 963882479503720524) (lf 1400971) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 981901273442500692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 8191327221019652587528) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7453340379872779288612) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 954848888547098652) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 1103496267042521096) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 7969885229540465754124) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 8560226095687728234544) (lf 3162395) (lf 3162395))) (node (node (lf 102815008776339) (lf 102261024309300) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 1103503967650562116) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 6051225692985136201750) (lf 53332690001951) (lf 53332690001951)) (lf 3440973))) (node (node (node (lf 1597575) (lf 1026906486007955484) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 112156629106760) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 6272640657369000624136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 6125057710773940551712) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552966797) (lf 117656804851798) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 8855419057754612645974) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 8191020978444014092300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007261) (lf 7305703377987562766374) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 8634031075386093895708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1103509461987557396) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 6272586620770541846548) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 7969930296323065118788) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 119853210615860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021443) (lf 6124949611188743929864) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 7453223278585886048278) (lf 53332689952801) (lf 53332689952801)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 8053489671) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 125351037239368) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 7010555456314998652936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630361895557480490) (lf 8191147090228696973344) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 131950455947360) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 1026940569861783642) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 6272613637970259607564) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7674755353052736733222) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 94564442865708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855786745484361882) (lf 1103489671583268896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 6125057704176870785044) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 8560262142076933308496) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615939724) (lf 6443040822) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026932878448541828) (lf 7305577260705321746440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442787) (lf 7305766419586253045782) (lf 15772442787) (lf 15772442787)) (lf 3424613))) (node (node (node (lf 581639) (lf 963872583899070522) (lf 581639) (lf 581639)) (node (lf 2617548809) (lf 963882478497087564) (lf 2617548809) (lf 2617548809)) (node (lf 936861435992506508) (lf 7674728314962298044424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1892527) (lf 7305658340891777351716) (lf 1892527) (lf 1892527))) (node (node (lf 2214731789) (lf 131949449314311) (lf 2214731789) (lf 2214731789)) (node (lf 1433767) (lf 1053967665184194660) (lf 1433767) (lf 1433767)) (node (lf 119311307530389) (lf 7453232280287582666764) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 7453340386469849055280) (lf 3162383) (lf 3162383))) (node (node (lf 1220745) (lf 963864886311043116) (lf 1220745) (lf 1220745)) (node (lf 1564859) (lf 1103490771497566246) (lf 1564859) (lf 1564859)) (node (lf 122610245001371) (lf 7305766418486741418004) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 10671579287) (lf 125351037239350) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 7969669054559328321544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003056068993060733092) (lf 6272613645666841002010) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 9060483083) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 981886981401952314) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 8191075019440519381000) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 7453340374375221149722) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 112159246712908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1035944469373648980) (lf 129204227498147) (lf 129204227498147)) (node (lf 1827023) (lf 5682263784414951669772) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 7969885242734605287460) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 837755297430192156) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1103469879031496716) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 7969903243938975268876) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293467) (lf 7674728344649111994430) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 117653516124212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 1103503967784779846) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 7453178242589612261398) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244369))) (node (node (node (lf 1335443) (lf 94567328563244) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 116554675683400) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 7305658325498614562824) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032777) (lf 7453223284083444187168) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046286980976582794) (lf 119856096346202) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 1053959967663194198) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422773452) (lf 7674521151578461880332) (lf 131955422773452) (lf 131955422773452)) (node (lf 1827007) (lf 8560081975002093977638) (lf 1827007) (lf 1827007))) (node (node (lf 46732801187861) (lf 981870487116922908) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1103489670912180246) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 972895731106496662) (lf 7453178241490100633620) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162411) (lf 7674755370644922777670) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186389) (lf 128649974775860) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 7305541231908302716936) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288929) (lf 7231871356900223533078) (lf 6510288929) (lf 6510288929)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 116557292929078) (lf 11074084997) (lf 11074084997)) (node (lf 3691372583) (lf 8053850184) (lf 3691372583) (lf 3691372583)) (node (lf 1495239061920055308) (lf 7674638242969750470664) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207784521898) (lf 7305793446681575456800) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302667) (lf 8053850123) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1035953265466703968) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 7453205258689818394636) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567))) (node (node (lf 14429708439) (lf 94566053494828) (lf 14429708439) (lf 14429708439)) (node (lf 1548461) (lf 1103509462792863776) (lf 1548461) (lf 1548461)) (node (lf 14564384981) (lf 6494001592850987663380) (lf 14564384981) (lf 14564384981)) (lf 3359031)) (node (node (lf 2214846487) (lf 112158239719478) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 8191020976244990836744) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 7674728322658879438870) (lf 57731139018789) (lf 57731139018789)) (lf 3359079))) (node (node (node (lf 1630343) (lf 102263910498362) (lf 1630343) (lf 1630343)) (node (lf 7046750217) (lf 1035940071327137868) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 7453376393276635529224) (lf 1695823) (lf 1695823)) (node (lf 16175145169) (lf 8560036937906308562980) (lf 16175145169) (lf 16175145169))) (node (node (lf 3288473609) (lf 774704901438930972) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1080992561483350122) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 7010555458514021908492) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293455) (lf 7969876242132420296752) (lf 3293455) (lf 3293455))) (node (node (lf 1777801) (lf 1035922479141093420) (lf 1777801) (lf 1777801)) (node (lf 12819325087) (lf 1103492970789290026) (lf 12819325087) (lf 12819325087)) (node (lf 990912328639266970) (lf 7969876226739257507860) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195205)) (node (node (lf 14966579351) (lf 8053850166) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 6272586614173472079880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273482311) (lf 7453205266386399789082) (lf 57731273482311) (lf 57731273482311)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 774704906874748956) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 1080966172667281466) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 6493992579054663139336) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274597) (lf 7453376403172240179226) (lf 7047274597) (lf 7047274597))) (node (node (lf 95117487743109) (lf 981901276059746388) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 8855464092651374805076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 6272559594774731063308) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 8560262117887677497380) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 1035913683047874588) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 1103489670241091596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110882003) (lf 8560226075896518934540) (lf 122610110882003) (lf 122610110882003)) (node (lf 3490077) (lf 7674755366246876266558) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 8053653556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 1103503968992739416) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 7231844335302459260950) (lf 14967070927) (lf 14967070927)) (lf 3391829))) (node (node (node (lf 1089541) (lf 94567328907308) (lf 1089541) (lf 1089541)) (node (lf 3557072901) (lf 116556286296136) (lf 3557072901) (lf 3557072901)) (node (lf 8634004080183119200394) (lf 8191102041038283653128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 7305658338692754096160) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 647185) (lf 119856096542810) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 1035945570093285462) (lf 103915460059277) (lf 103915460059277)) (node (lf 131955422773392) (lf 7010456379322219577356) (lf 131955422773392) (lf 131955422773392)) (node (lf 925793) (lf 7674728331454972461094) (lf 925793) (lf 925793))) (node (node (lf 14295408787) (lf 1053928081825988636) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 1103472078994309146) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 6125039689778361270292) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309867) (lf 8560226107782356140102) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 126451891093556) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 8559919828922833928200) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 7969741119849947774998) (lf 6913040483) (lf 6913040483)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 9328918582) (lf 13221601413) (lf 13221601413)) (node (lf 56628003266595) (lf 1080990361923141704) (lf 56628003266595) (lf 56628003266595)) (node (lf 121509793849541) (lf 7231979435594699227144) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175128783) (lf 7969885240535582031904) (lf 16175128783) (lf 16175128783))) (node (node (lf 1433735) (lf 125352379449355) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1053968763756265568) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 6272631652368769122316) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7453340383171314171946) (lf 3260681) (lf 3260681))) (node (node (lf 1237141) (lf 94564443029548) (lf 1237141) (lf 1237141)) (node (lf 34638576148527) (lf 1103489671851704356) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275530) (lf 7674593213570546450452) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391803)) (node (node (lf 4228112411) (lf 1080980466318344246) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 6051207670890045292552) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603336999258325028) (lf 8191246163922941165590) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539303))) (node (node (node (lf 79174032212100) (lf 9060483144) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046832137) (lf 1026932873280389196) (lf 7046832137) (lf 7046832137)) (node (lf 5302214727) (lf 8560181037701221892104) (lf 5302214727) (lf 5302214727)) (node (lf 132506722107568) (lf 8560054952304818077732) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5436219409) (lf 8633850931400998748188) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1103466580228128776) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 7674638245168773726220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227925) (lf 7969885249331675054128) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 8855464070661142249516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564849) (lf 1103500667773452336) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 7969885233938512265236) (lf 14832853149) (lf 14832853149)) (lf 3260743)) (node (node (lf 1297054836638056464) (lf 1080990361923141686) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 48933166964805) (lf 7674539163777948139528) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238713586106406) (lf 6272631660065350516762) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 102261024423994) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 6493974564656153624584) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 8560036932408750424090) (lf 15638257863) (lf 15638257863))) (node (node (lf 614411) (lf 9060679752) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 8412679184486756958292) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 7969930263337716285448) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7969786163542802956324) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 85769960456220) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1103489669972656136) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 7674728317161321299980) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277079) (lf 8191264192615101841456) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 6442893364) (lf 120407194837147) (lf 120407194837147)) (node (lf 1450145) (lf 1103490773510832196) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 8560226080294565445652) (lf 1826911) (lf 1826911)) (lf 3162443))) (node (node (node (lf 1138823) (lf 963856091224653852) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 1080966173204283450) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485861384) (lf 7969732104954111623176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584161893) (lf 8560199061995336056858) (lf 7584161893) (lf 7584161893))) (node (node (lf 95118293049477) (lf 116557561659476) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 1053958869091172436) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 7453151215494289850380) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 7674611237864660615206) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 7896161312436369653788) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1103489670777962516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 5903651739295679725588) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277089) (lf 8191246189211708604484) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 116556286296116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 6272631657866327261206) (lf 53332690018385) (lf 53332690018385)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 9060139060) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 117655797940296) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 7305676339897124077576) (lf 44535388921925) (lf 44535388921925)) (node (lf 199018786078794) (lf 7231916398394055458848) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 647215) (lf 128651921014880) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1080983764853325914) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 7969687071156861091852) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 7969885243834116915238) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1053928082765594652) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 1103472079396962336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426882121) (lf 7453205263087864905748) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 8560226109981379395658) (lf 3309873) (lf 3309873))) (node (node (lf 6936696433977169445004) (lf 102262634922038) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 6493920521460625080328) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7453277321781414592534) (lf 15369789635) (lf 15369789635)) (lf 3514795))) (node (node (node (lf 73735) (lf 8053506059) (lf 73735) (lf 73735)) (node (lf 126455515504774) (lf 8855392030659290234956) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510062301325) (lf 8560145008904202862600) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925327) (lf 8560262115688654241824) (lf 1925327) (lf 1925327))) (node (node (lf 7600842271574581133446) (lf 126453166309478) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 131949449314400) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 6494001588452941152268) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 7969903260431649685546) (lf 3260685) (lf 3260685))) (node (node (lf 1777815) (lf 8634031084182186917932) (lf 1777815) (lf 1777815)) (node (lf 11732412989545260630046) (lf 1103475378334548006) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350171) (lf 7453277320681902964756) (lf 122610379350171) (lf 122610379350171)) (lf 3162431)) (node (node (lf 10805829783) (lf 117655797940278) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 7305586267904576503816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 8560262110191096102934) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 9060139019) (lf 286727) (lf 286727)) (node (lf 10805813393) (lf 8412670162993851039802) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 7453205256490795139080) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 7305703371390492999706) (lf 15504007335) (lf 15504007335))) (node (node (lf 1663115) (lf 981896878281670732) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 8855419056655101018196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 8560262102494514708488) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 7305793448880598712356) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 85768349859868) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 1103500665089097736) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 8191246158425383026700) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195163) (lf 8560262124484747264048) (lf 3195163) (lf 3195163))) (node (node (lf 120407194820755) (lf 102262634922036) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 1103509465208782916) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 6493947550754970746902) (lf 52232909938767) (lf 52232909938767)) (lf 3457357))) (node (node (node (lf 1204363) (lf 85770967646236) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1026932871938015304) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 6494001586253917896712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 6272631663363885400096) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6346382602072256233604) (lf 117655797940235) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 981902374564741206) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 8559955859918876213260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007229) (lf 7453277330577507614758) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 954848890963263516) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1103472078725873686) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609976533143) (lf 7010456383720266088468) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309863) (lf 8191291225207982391364) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 119854821228596) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 6272523563778688778248) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 7674584207470803320854) (lf 6510338081) (lf 6510338081)) (lf 3342681))) (node (node (node (lf 4630683653) (lf 9060679732) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 126450683084872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104516) (lf 7231916385199915925512) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15772442827) (lf 8560081971703559094304) (lf 15772442827) (lf 15772442827))) (node (node (lf 1302673) (lf 131948912312331) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1035947769116541018) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7010483400919983849484) (lf 14295916691) (lf 14295916691)) (node (lf 3326211) (lf 7969903258232626429990) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044239291965446) (lf 1080958476085526572) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548475) (lf 1103490771094913056) (lf 1548475) (lf 1548475)) (node (lf 66526963769417) (lf 7305649324896429572116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473717) (lf 8560289168072744091736) (lf 3473717) (lf 3473717))) (node (node (lf 8117414157133615890572) (lf 126450682888246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 7453151213295266594824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8634112179769926238370) (lf 7453340372176197894166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457381))) (node (node (node (lf 1122439) (lf 102263910301754) (lf 1122439) (lf 1122439)) (node (lf 7046750245) (lf 8855419052257054507084) (lf 7046750245) (lf 7046750245)) (node (lf 990906280989769868) (lf 7969876220142187741192) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080992568866095278) (lf 7453232293481722200100) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 3288473613) (lf 131950456012912) (lf 3288473613) (lf 3288473613)) (node (lf 1564847) (lf 1080989262948466788) (lf 1564847) (lf 1564847)) (node (lf 121510330785989) (lf 7674593209172499939340) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211535) (lf 7305793455477668479024) (lf 3211535) (lf 3211535))) (node (node (lf 1777813) (lf 981879283209945132) (lf 1777813) (lf 1777813)) (node (lf 1564847) (lf 1103492970520854566) (lf 1564847) (lf 1564847)) (node (lf 999920078253867210) (lf 7453340371076686266388) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309887)) (node (node (lf 12819095707) (lf 126450683084854) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 8559964864919107715080) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099004218327990436) (lf 7010483408616565243930) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1026922976333529146) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8560009900915381501960) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243941) (lf 7305793443383040573466) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 112158239719435) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 1053958868151566420) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8560181053094384680996) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 837755300651417628) (lf 1543675923) (lf 1543675923)) (node (lf 102266595197074) (lf 1103472078054785036) (lf 102266595197074) (lf 102266595197074)) (node (lf 65426780905495) (lf 8191264172823892541452) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326235) (lf 7969876249829001691198) (lf 3326235) (lf 3326235))) (node (node (lf 8043492070650799079562) (lf 6443040820) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 1103509465343000646) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 7674539171474529533974) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260753))) (node (node (node (lf 1597587) (lf 94567328710700) (lf 1597587) (lf 1597587)) (node (lf 3557072931) (lf 1026937269984591944) (lf 3557072931) (lf 3557072931)) (node (lf 129207314784459) (lf 7453232278088559411208) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404901) (lf 7674584212968361459744) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7527046286980775231620) (lf 1035947770391609434) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 1080981565830070358) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791199888) (lf 6051225687487578062860) (lf 114912791199888) (lf 114912791199888)) (node (lf 1818814) (lf 7453340380972290916390) (lf 1818814) (lf 1818814))) (node (node (lf 10182836931262867980292) (lf 981870488727535644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559979) (lf 1103490770423824406) (lf 105016045559979) (lf 105016045559979)) (node (lf 999917878962077846) (lf 7674539170375017906196) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3195179) (lf 8191264204709729747014) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 131948912312372) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021381) (lf 7453115184498247565320) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510223393) (lf 7305658333195195957270) (lf 6510223393) (lf 6510223393)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 116557561364534) (lf 13221568645) (lf 13221568645)) (node (lf 6912598055) (lf 1035953265466703944) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082885) (lf 7969786148149640167432) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175161575) (lf 7674728328156437577760) (lf 16175161575) (lf 16175161575))) (node (node (lf 1433739) (lf 9329115232) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 1053967664244621408) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7674566187574735667212) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 8560226090190170095654) (lf 3178761) (lf 3178761))) (node (node (lf 963857191810515078) (lf 837764095133827116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548445) (lf 1103473179177041956) (lf 1548445) (lf 1548445)) (node (lf 14564376788) (lf 7231871355800711905300) (lf 14564376788) (lf 14564376788)) (lf 3408183)) (node (node (lf 4228128799) (lf 963886874261880886) (lf 4228128799) (lf 4228128799)) (node (lf 43435608825923) (lf 8559955857719852957704) (lf 43435608825923) (lf 43435608825923)) (node (lf 1603338648727339076) (lf 7969876227838769135638) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408231))) (node (node (node (lf 1122313) (lf 112155286896647) (lf 1122313) (lf 1122313)) (node (lf 3288637449) (lf 1053954470105055308) (lf 3288637449) (lf 3288637449)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (node (lf 16175145137) (lf 6494019616045590200356) (lf 16175145137) (lf 16175145137))) (node (node (lf 5435957257) (lf 774704902646890524) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 1103458883646619656) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 7231916387398939181068) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 8560172052492199690288) (lf 3326223) (lf 3326223))) (node (node (lf 972865490509791368) (lf 1053936877919010860) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564861) (lf 1103489672657010736) (lf 1564861) (lf 1564861)) (node (lf 999919527894007962) (lf 8560172037099036901396) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 14966841503) (lf 1035953265466703926) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 7231817306008113594376) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273252903) (lf 7674566195271317061658) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 85771235524636) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 102262635233338) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874249) (lf 7231862342004387381256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161895) (lf 7674737332057157451802) (lf 7584161895) (lf 7584161895))) (node (node (lf 112709673787525) (lf 116557293027412) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913991695816810634) (lf 1026937271326900308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750395977) (lf 6493920523659648335884) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 6494019617145101828134) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1053928081825792028) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1103490769752735756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748167) (lf 8560262104693537964044) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522845) (lf 8560199081786545356862) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 112156629106740) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1103509466550960216) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 7305631311597431685142) (lf 14967070879) (lf 14967070879)) (lf 3424597))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 872488965) (lf 872488965)) (node (lf 6778429477) (lf 117654187327560) (lf 6778429477) (lf 6778429477)) (node (lf 8634058124478226456714) (lf 8560036922513145774088) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638249700) (lf 7453232291282698944544) (lf 15638249700) (lf 15638249700))) (node (node (lf 385035) (lf 125353386082400) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 1053959968602800214) (lf 103915728511141) (lf 103915728511141)) (node (lf 131955422757008) (lf 7231817308207136849932) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162371) (lf 7969876236634862157862) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 1080949679992864796) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 1103478676064174106) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 6272613642368306118676) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391789) (lf 8191327255104513048646) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638221) (lf 128650914381876) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182403) (lf 5534689829625983565832) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 8560036930209727168534) (lf 7181475939) (lf 7181475939)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 126452897726518) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 126451891093576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 7305766411889671651336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175128751) (lf 8191246169420499304480) (lf 16175128751) (lf 16175128751))) (node (node (lf 1695879) (lf 125353654681700) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1080990361923141728) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369477) (lf 6493992581253686394892) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326217) (lf 7453367404769078444074) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 94566053642284) (lf 10805764233) (lf 10805764233)) (node (lf 34638576148511) (lf 1103490771363348516) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558297154224275482) (lf 7969741118750436147220) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440955)) (node (node (lf 6375596059) (lf 116556286296118) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 6124994647185017716744) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603338648727093284) (lf 8560181045397803286550) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083))) (node (node (node (lf 1138699) (lf 6443040779) (lf 1138699) (lf 1138699)) (node (lf 1333122667527847972) (lf 1035940072535146572) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6375989323) (lf 7674755336560062316552) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7231916400593078714404) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 774704905868115996) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 1103469878763061256) (lf 16174686381) (lf 16174686381)) (node (lf 9002984002601856041108) (lf 8560081960708442816524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277077) (lf 8191246178216592326704) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 1026915281094344748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564833) (lf 1103503966308384816) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 8191246162823429537812) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 10625756950164884652048) (lf 126451891093558) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259987013) (lf 8559982879317617229832) (lf 57729259987013) (lf 57729259987013)) (node (lf 13208400238163494748198) (lf 7453223280784909303834) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1319071) (lf 102262635036730) (lf 1319071) (lf 1319071)) (node (lf 57730333745223) (lf 7010483398720960593928) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 7453250302382673575962) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155211) (lf 9329115208) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 8855401042256591503444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 8191291192222633558024) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 8560081973902582349860) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 85766739247132) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1103490769484300296) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7453376395475658784780) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 8560199074089963962416) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 126450682740788) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466222547104) (lf 1103496271069052996) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332690034775) (lf 8560262109091584475156) (lf 53332690034775) (lf 53332690034775)) (lf 3195211))) (node (node (node (lf 1204359) (lf 85770967449628) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 954875276826345544) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8191093033839028895752) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 8560226083593100328986) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 981902375571374166) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 1080980466855444564) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843385361) (lf 7674512144379207122956) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 7969759143044550311974) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 954848889352650780) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1103490770289606676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 6051225691885624573972) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293473) (lf 8560181070686570725444) (lf 3293473) (lf 3293473))) (node (node (lf 1279039888305635348) (lf 117654187327540) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734143692867) (lf 5903588682303826657288) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690018337) (lf 6493992586751244533782) (lf 53332690018337) (lf 53332690018337)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 9060483124) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 119853210615880) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 7453250292487068925960) (lf 44535388921869) (lf 44535388921869)) (node (lf 199018786078762) (lf 7305703374689027883040) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 81605370723245044590002182) (lf 128652189450336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 119854821277786) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430150867) (lf 6051252709085342334988) (lf 14430150867) (lf 14430150867)) (node (lf 3285391) (lf 8191246172719034187814) (lf 3285391) (lf 3285391))) (node (node (lf 47832446984211) (lf 1080949680529866780) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844155546) (lf 1103473178908606496) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332425) (lf 7674566191972782178324) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375413) (lf 8560262138778398425162) (lf 3375413) (lf 3375413))) (node (node (lf 8117288054694580748428) (lf 116553870278710) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276964839618) (lf 7010429355525432049672) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789603) (lf 7969786155846221561878) (lf 15369789603) (lf 15369789603)) (lf 3375461))) (node (node (node (lf 188423) (lf 9329115190) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 954875279242330188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 7305793433487435923464) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925295) (lf 6272640672762163413028) (lf 1925295) (lf 1925295))) (node (node (lf 1187857) (lf 128650914381835) (lf 1187857) (lf 1187857)) (node (lf 1433771) (lf 8855473108646722584676) (lf 1433771) (lf 1433771)) (node (lf 1531272257522401300) (lf 7231871351402665394188) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293453) (lf 8560199070791429079082) (lf 3293453) (lf 3293453))) (node (node (lf 10805747849) (lf 954857687056285740) (lf 10805747849) (lf 10805747849)) (node (lf 12819325103) (lf 1103478676869480486) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 7674638249566820237332) (lf 121510733373595) (lf 121510733373595)) (lf 3211583)) (node (node (lf 12819112095) (lf 119853210615862) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 7453160220494521352200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867797004484) (lf 6051252716781923729434) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 112159246352395) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 954865383637680186) (lf 1319057) (lf 1319057)) (node (lf 57729796874309) (lf 7674566185375712411656) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 7453277323980437848090) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 112159246516300) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 981901275053113428) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 8560289124092278980616) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7674728330355460833316) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1035913683047727132) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 1103509461182251016) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 8560181039900245147660) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 7305793463174249873470) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 112155286896692) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 1103496271203270726) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 7010456384819777716246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490125))) (node (node (node (lf 1335435) (lf 85769960259595) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 112158239719496) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 7010510420318724866056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 6493992592248802672672) (lf 8121098345) (lf 8121098345))) (node (node (lf 7526974222789667537028) (lf 117657073287254) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351104630041640972) (lf 1026938369496318038) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178595533) (lf 7231799293808627335180) (lf 132505178595533) (lf 132505178595533)) (node (lf 1810621) (lf 7674638259462424887334) (lf 1810621) (lf 1810621))) (node (node (lf 29139004465171) (lf 963856088607408156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629418) (lf 1103473178237517846) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999917878962176198) (lf 7231817312605183361044) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3408169) (lf 8560226106682844512324) (lf 3408169) (lf 3408169))) (node (node (lf 88521223397517) (lf 125351037239348) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 6493884492663606050824) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288977) (lf 8560027923010472411158) (lf 6510288977) (lf 6510288977)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 8053489675) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 128649974775880) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104460) (lf 7305703361494888349704) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15772442795) (lf 7305766425083811184672) (lf 15772442795) (lf 15772442795))) (node (node (lf 1433745) (lf 131950724382816) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1053962167626055770) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 7231844329804901122060) (lf 14698602707) (lf 14698602707)) (node (lf 3350935) (lf 8191264187117543702566) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 94566053478444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107373) (lf 1103492970118201376) (lf 12685107373) (lf 12685107373)) (node (lf 12691792317210438565960) (lf 7453223277486374420500) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506485)) (node (node (lf 1302559) (lf 8053653558) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 7305793441184017317910) (lf 1876069) (lf 1876069)) (lf 3506533))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 1237127) (lf 1237127)) (node (lf 3288653833) (lf 981896877006602316) (lf 3288653833) (lf 3288653833)) (node (lf 990904631520952460) (lf 8191237149027105013768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7674593222366639472676) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 131949449314315) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1053968764695822438) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8560036924712169029644) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 7453367408067613327408) (lf 3244303) (lf 3244303))) (node (node (lf 1319049) (lf 981879284820557868) (lf 1319049) (lf 1319049)) (node (lf 1564831) (lf 1103503965637296166) (lf 1564831) (lf 1564831)) (node (lf 999920078253867162) (lf 7305793440084505690132) (lf 999920078253867162) (lf 999920078253867162)) (lf 3350935)) (node (node (lf 14966579355) (lf 128649974775862) (lf 14966579355) (lf 14966579355)) (node (lf 963883583311200390) (lf 5903651732698609958920) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1099005867796758692) (lf 7231844337501482516506) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 131950455947275) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1035930175722487866) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 7453367395972985421850) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 112159515148364) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 1080980466318442580) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523156041) (lf 6051198665889813790732) (lf 44535523156041) (lf 44535523156041)) (node (lf 134155586912434) (lf 7969930278730879074340) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1812111379) (lf 954848888547246108) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 1103473177566429196) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511432038939215151174) (lf 8560199054298754662412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375389) (lf 7674737351848366751806) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539944263818) (lf 126450682888244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235326147) (lf 1103500669920936016) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 6493974572352735019030) (lf 122610245099727) (lf 122610245099727)) (lf 3342673))) (node (node (node (lf 1597603) (lf 94567060471852) (lf 1597603) (lf 1597603)) (node (lf 3557138469) (lf 1053958868151468104) (lf 3557138469) (lf 3557138469)) (node (lf 129207314768067) (lf 7674593206973476683784) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957033582820) (lf 6494001599448057430048) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 253969) (lf 119855828107354) (lf 253969) (lf 253969)) (node (lf 103915460059301) (lf 117655798022230) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080978823360118928) (lf 6125012663782550487052) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991345) (lf 7305793449980110340134) (lf 991345) (lf 991345))) (node (node (lf 10182981046450943836164) (lf 1026906483659112476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 1103503964563554326) (lf 103916399648939) (lf 103916399648939)) (node (lf 999917328870719638) (lf 7969687075554907602964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244331) (lf 7969930297422576746566) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 8053850164) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115943860034904068) (lf 7674476113383164837896) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12986944728738332016672) (lf 7453232285785140805654) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 119856096297014) (lf 10000375941) (lf 10000375941)) (node (lf 6912663591) (lf 1080989262411497544) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301387) (lf 8191147077034557440008) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974507) (lf 8560172043696106668064) (lf 1974507) (lf 1974507))) (node (node (lf 1695883) (lf 1035953267681312868) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1080989262411497568) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 7969714092754625363980) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 8560262118987189125158) (lf 3211529) (lf 3211529))) (node (node (lf 10805764245) (lf 837764096744439852) (lf 10805764245) (lf 10805764245)) (node (lf 12684992669) (lf 1103475378200330276) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 7305658332095684329492) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 6375612447) (lf 116554675683382) (lf 6375612447) (lf 6375612447)) (node (lf 47833655337027) (lf 5682272789415183171592) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603338648727339044) (lf 8560172038198548529174) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 116557292929096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046832165) (lf 1080976068271931468) (lf 7046832165) (lf 7046832165)) (node (lf 5436465223) (lf 7969885227341442498568) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 7010528450110397169700) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288604689) (lf 7822194192156302082076) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 1103463281693196296) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 7305703363693911605260) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 7453376415266868084784) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1080958476085887020) (lf 1269787) (lf 1269787)) (node (lf 12819341489) (lf 1103490772168654896) (lf 12819341489) (lf 12819341489)) (node (lf 14832853205) (lf 7453376399873705295892) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 1318945) (lf 1080989262411497526) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 7305604282303086018568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238713586335782) (lf 7969714100451206758426) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 85770967105564) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1026922977675739194) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 7305649318299359805448) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 8191246166121964421146) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293082253) (lf 116557561462868) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 8855473099850629562452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 7010429357724455305228) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 7231889380094826070054) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 85769960620060) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 1103509461450686476) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311441748119) (lf 7305586274501646270484) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178785) (lf 8560262132181328658494) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 112158239719476) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1103509466953613406) (lf 14161633475) (lf 14161633475)) (node (lf 14967038159) (lf 7453205264187376533526) (lf 14967038159) (lf 14967038159)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 94567060668460) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1026938369496236104) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058123378647646346) (lf 6494019600652427411464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16108036326) (lf 7674593220167616217120) (lf 16108036326) (lf 16108036326))) (node (node (lf 385031) (lf 125351037239307) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 1080981566367072342) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 8560172046994641551398) (lf 3187075) (lf 3187075))) (node (node (lf 14295474325) (lf 85769960816668) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 1103490770692259866) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 7010483405318030360596) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440941) (lf 8560262136579375169606) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682637) (lf 131949449314356) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 5682263782215928414216) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 7453250300183650320406) (lf 7181492323) (lf 7181492323)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 126453166161974) (lf 13221666949) (lf 13221666949)) (node (lf 95668720124038) (lf 128650914381896) (lf 95668720124038) (lf 95668720124038)) (node (lf 121509793849485) (lf 7453340364479616499720) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974479) (lf 8560181050895361425440) (lf 1974479) (lf 1974479))) (node (node (lf 1433759) (lf 1053968765970890854) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 126451891093600) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 7453223273088327909388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 7674737340853250474026) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 918828888426643500) (lf 1319063) (lf 1319063)) (node (lf 11732412989545260630046) (lf 1103496268921569316) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224209946) (lf 8560036929110215540756) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473723)) (node (node (lf 4228112407) (lf 117654187327542) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 6272568599774962565128) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425541) (lf 7674755344256643710998) (lf 128108474425541) (lf 128108474425541)) (lf 3391851))) (node (node (node (lf 106507) (lf 9328918600) (lf 106507) (lf 106507)) (node (lf 1333122666856742920) (lf 1053954471044661324) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6375989319) (lf 7969903241739952013320) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7305703376888051138596) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 85766739230748) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 1103472077786349576) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 7453340366678639755276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 8560181059691454447664) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897477251082) (lf 1035922480349102124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819243169) (lf 1103509463866605616) (lf 12819243169) (lf 12819243169)) (node (lf 14832803997) (lf 8560181044298291658772) (lf 14832803997) (lf 14832803997)) (lf 3408201)) (node (node (lf 1297089471455674384) (lf 128650914381878) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 40136939708425) (lf 6051252706886319079432) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257891) (lf 6272640667264605274138) (lf 15638257891) (lf 15638257891)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 918836586618650682) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 7231844327605877866504) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 7969759136447480545306) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 954875280517398604) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 963886876543598676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 8560226073697495678984) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 7305766427282834440228) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940553) (lf 918820090991263772) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 1103492968507588616) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 7674737324360576057356) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 7969930285327948841008) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 8053506100) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 1103500669115629636) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 5903651740395191353366) (lf 53332690034767) (lf 53332690034767)) (lf 3342667))) (node (node (node (lf 1335431) (lf 85771235885084) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 981896874993221704) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8560027915313891016712) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032805) (lf 8560262112390119358490) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552835717) (lf 117656804655190) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 981902372954128470) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 7969660049559096819724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264484952) (lf 8560054953404329705510) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161240211) (lf 8486457122796149047324) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1103500665894404116) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 6125012668180596998164) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227943) (lf 7674755369545411149892) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635340) (lf 117655797940276) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530236715075) (lf 6051162634893771505672) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510338129) (lf 7305649325995941199894) (lf 6510338129) (lf 6510338129)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 9328918580) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 119854821228616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 7674611221371986198536) (lf 42336231399437) (lf 42336231399437)) (node (lf 199018785882154) (lf 7453277327278972731424) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1187979) (lf 131948912312327) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 8855464095949909688410) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 6125039685380314759180) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 8560181054193896308774) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 94562832252972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 1103478676466827296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769429) (lf 7969714097152671875092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391797) (lf 8191327260602071187536) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939732) (lf 117653516124214) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954875284410613892) (lf 7231790284410349322248) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 8560081966206000955414) (lf 15772442819) (lf 15772442819)) (lf 3391845))) (node (node (node (lf 319495) (lf 954865384644313146) (lf 319495) (lf 319495)) (node (lf 3288653861) (lf 963882476886474828) (lf 3288653861) (lf 3288653861)) (node (lf 990906280989769924) (lf 7453367386077380771848) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1892559) (lf 6494001601647080685604) (lf 1892559) (lf 1892559))) (node (node (lf 1140957193) (lf 128652189565034) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1035953266674679908) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 7305658327697637818380) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326221) (lf 8560262121186212380714) (lf 3326221) (lf 3326221))) (node (node (lf 1319061) (lf 963864884700430380) (lf 1319061) (lf 1319061)) (node (lf 12819325087) (lf 1103489671985922086) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 8560081965106489327636) (lf 122610245066907) (lf 122610245066907)) (lf 3244351)) (node (node (lf 14966595743) (lf 119854821228598) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 7674521149379438624776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099005867797004452) (lf 6125039693076896153626) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 117656804573195) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 963872582892437562) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 7969714090555602108424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1044962122311188646) (lf 8191147086930162090010) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 42334217805837) (lf 112159514951756) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 1026937269984690260) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695943) (lf 5534689831825006821388) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 7674737337554715590692) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 85769960472604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 1103463281961631756) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7674755338759085572108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7453367415764194721854) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 116553870278708) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 1103500669249847366) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 7231817313704694988822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178833))) (node (node (node (lf 1597579) (lf 85771236081692) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 963886874261880904) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 7231871349203642138632) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161865) (lf 7305649331493499338784) (lf 7584161865) (lf 7584161865))) (node (node (lf 7527046280383705464964) (lf 119855827910746) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510409228) (lf 1035945568885276758) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178579089) (lf 7453160222693544607756) (lf 132505178579089) (lf 132505178579089)) (node (lf 16376365244) (lf 7969786164642314584102) (lf 16376365244) (lf 16376365244))) (node (node (lf 29139004465157) (lf 963856090218020892) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371814629402) (lf 1103478675795738646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999917878962176150) (lf 7305604288900155785236) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3457321) (lf 8560262135479863541828) (lf 3457321) (lf 3457321))) (node (node (lf 121506840682651) (lf 126450683084852) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 7231754255613330292744) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 6494001593950499291158) (lf 53332287299617) (lf 53332287299617)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 9329115188) (lf 10000343173) (lf 10000343173)) (node (lf 3691307043) (lf 131948912312392) (lf 3691307043) (lf 3691307043)) (node (lf 1495237412451287052) (lf 7453277314084833198088) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15772246187) (lf 7453340377673756033056) (lf 15772246187) (lf 15772246187))) (node (node (lf 1695889) (lf 9060679776) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1080983765390327898) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 7305631306099873546252) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 8560199068592405823526) (lf 3514795) (lf 3514795))) (node (node (lf 14429642899) (lf 94564442882092) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 1103496268653133856) (lf 12685107357) (lf 12685107357)) (node (lf 12691900407449987498056) (lf 7674584206371291693076) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3522869)) (node (node (lf 2214846491) (lf 112156629106742) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839556) (lf 7969660047360073564168) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731139264581) (lf 7453367393773962166294) (lf 57731139264581) (lf 57731139264581)) (lf 3539301))) (node (node (node (lf 1368199) (lf 102262634921995) (lf 1368199) (lf 1368199)) (node (lf 7046832167) (lf 1026932871938179148) (lf 7046832167) (lf 7046832167)) (node (lf 990906280989720716) (lf 8560172030501967134728) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1657386792259289136) (lf 7969741127546529169444) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214731785) (lf 131950724448368) (lf 2214731785) (lf 2214731785)) (node (lf 7583703085) (lf 1080990362460094566) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237829) (lf 7453250294686092181516) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 7674728336952530599984) (lf 3260687) (lf 3260687))) (node (node (lf 1777825) (lf 1026915279752134700) (lf 1777825) (lf 1777825)) (node (lf 12819325103) (lf 1103509463195516966) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 7674728321559367811092) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 12819095703) (lf 131948912312374) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 6125012661583527231496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 7305631313796454940698) (lf 1892455) (lf 1892455)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1053944574500405306) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 6272631650169745866760) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 7674728324857902694426) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 963886877550231636) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 116556286394452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412365) (lf 6124985642184786214924) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 8560226089090658467876) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 85768350007324) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 1103478675124649996) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151126) (lf 7969930265536739541004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440925) (lf 8560181067388035842110) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 131948912115764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 1103509466014089296) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 7010483406417541988374) (lf 14967070935) (lf 14967070935)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 94564442800139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 1080980466318344264) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 7969741112153366380552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957033582820) (lf 7231871362397781671968) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 385041) (lf 119854821228555) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1026938370838528086) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 6272586616372495335436) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991329) (lf 7453367402570055188518) (lf 991329) (lf 991329))) (node (node (lf 10537312403) (lf 1035913683048071196) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 1103509462121775126) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 6051252713483388846100) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 8191291226307494019142) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 125352379449396) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 8190984947447971807240) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 7674593214670058078230) (lf 1859683) (lf 1859683)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 9060483126) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199971) (lf 125352379449416) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082829) (lf 8560081958509419560968) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974503) (lf 7674737335355692335136) (lf 1974503) (lf 1974503))) (node (node (lf 1302663) (lf 1035953267949748324) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 125352379449440) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 6125057699778824273932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227913) (lf 7453277332776530870314) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 954857684640268332) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1103478676735262756) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 7453232284685629177876) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 2080595991) (lf 1035944469373550646) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 5903633718300100444168) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134550210374361710628) (lf 7674737329858134196246) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457383))) (node (node (node (lf 9731907717) (lf 117656804573256) (lf 9731907717) (lf 9731907717)) (node (lf 7046733833) (lf 112158239883340) (lf 7046733833) (lf 7046733833)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (node (lf 132506789224625) (lf 7453250307880231714852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 774704904257503260) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 1103464381204840456) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406084) (lf 7453277316283856453644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 7674737344151785357360) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 94566053838892) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819341473) (lf 1103492971191943216) (lf 12819341473) (lf 12819341473)) (node (lf 14832853197) (lf 7674737328758622568468) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 53328528777233) (lf 125352379449398) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453701) (lf 7453178234893030866952) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 6125057707475405668378) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 85771235541020) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1035930176930496570) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485877828) (lf 7453223270889304653832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032807) (lf 7674755346455666966554) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479126669) (lf 116557293224020) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 1035944470581657684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 7231790286609372577804) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7305676356389798494246) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 918820092333621276) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1103472078591655956) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 7453160227091591118868) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211553) (lf 7674737355146901635140) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 963886874261880884) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 14967038111) (lf 7674566193072293806102) (lf 14967038111) (lf 14967038111)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 94566053412875) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1035945568885194824) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 7010528434717234380808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16108036324) (lf 8560036935707285307424) (lf 16108036324) (lf 16108036324))) (node (node (lf 385055) (lf 125353654517856) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 1026940568519573594) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 1026906485001322524) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 1103492969715548186) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 7231844334202947633172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457325) (lf 8560289158177139441734) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 102261024309302) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 5903624711100845686792) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 7231916392896497319958) (lf 15504023779) (lf 15504023779)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 128652189450294) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 131949449314376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 7674701293364533772296) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974447) (lf 7969930276531855818784) (lf 1974447) (lf 1974447))) (node (node (lf 1695903) (lf 126451891093511) (lf 1695903) (lf 1695903)) (node (lf 1450159) (lf 1080992560946430048) (lf 1450159) (lf 1450159)) (node (lf 1531272257522516036) (lf 7674584201973245181964) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 7969885246033140170794) (lf 3195149) (lf 3195149))) (node (node (lf 1237129) (lf 918828890037256236) (lf 1237129) (lf 1237129)) (node (lf 1432179320012783646) (lf 1103500666968145956) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558295504352788506) (lf 7453250299084138692628) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 6375596055) (lf 1026938369496236086) (lf 6375596055) (lf 6375596055)) (node (lf 47834057990211) (lf 6493929528659879837704) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108474425509) (lf 7969930271034297679894) (lf 128108474425509) (lf 128108474425509)) (lf 3441003))) (node (node (node (lf 221195) (lf 126453166161992) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1080976068808933452) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8191264170624869285896) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7453277329477995986980) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 954848888547082268) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1103473177297993736) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 7305793435686459179020) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211543) (lf 7674755358550294872112) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 1053936878858616876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548465) (lf 1103492972131467326) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 7674755343157132083220) (lf 14832738461) (lf 14832738461)) (lf 3457353)) (node (node (lf 1297089471455658000) (lf 131949449314358) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933703852103) (lf 6125039683181291503624) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 7305658335394219212826) (lf 128108608643271) (lf 128108608643271)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p33370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c1508e6b00ae090a1b1d07d06c51c9e03f819b037205e408a8d1e86c7420c16b807f03b20d8c8458ed687c3403c1f0907d1d563a846198e0119d20b44040832901e200ec15282890e721eec3728091033e068471d81671aad0f86842900f00fe07641f08eab1d4230cc6da8ce905a20ca403182a50512413c39a43e183b201fc03382d7211a313c76b8dc319ee0ca410a811701ce00ec14587350e661fcc40186c10e021c9c3758017029a096c062838707c214042f784711dea0fd603883f4a11b0b5c0ec807f21160d8e194821505161ccc401876506c5422e1368c44a1133fc43b350878b160312842ce0121072fdc1368e0ca10340bc145507f869a0d12817d02f0e1d41f618f8dc304da2f923b5c7bb0ed5403e7598ee90f0f09b462e47098eda1e1a374c8010e110936126825a8d7b03d4041900f0b5e1af437441478226051a83dc08703da41ba83cc119006d41de0a88530a03340641454f5d81123d7283ac04d00f11bbe37780c4a01f11cc807504b80ce412a839c10520e3009c00f8078a0df0434802c48301c5025680280948df71f8c37d506d863e1b12835c7730da5400603180832002415a834cfe90ee9419e81881fca0cb0434831478590061e12831c08905b2038a21dc08b0875418617e80e29fdf169c2c7400980c600223bbc0c51fde0522376c0c50dd21bb440087f30da61ddc004c07500120f8a21fc08b087d417e03782db01c5405680a81fca0bb076403f8117063e404282dc28b002605e282cc03b0129415e2398063071a100c1f246c780c600fc10986c705151bce37980c4a0ab018c0a450538dae1e42828c6e901891fae40287eb0d0d413e3f987012071413629c81fa895716a425547698fc61da2825c11703ae0204194831f02f240e4824cff10e193f9600b80c51fca1afa823c7bb0e713f9e0448fe6a08b0924821c21f05891dee3b6877a9fa73f4c8105005a00a0312820c057056e40fe10f8242a07b1bac062503b8dae1b8281cc117028d0a161948284a06f130c2c2855a9fb701bc7ed503581020a123a3c8050e8d1d664028758a067018c07781d103f2051c818cff10e4140be3f18736a05b1ce43dd86e4a057021407f82bd20151b3636687948d8f1ce400b87bb0d8d097616d825ca0531d2c397c7e70e5d1b3e367879e9fb70b6c7ed500d860e08d480647af900a1eba813cff10e691bc637880c48f3320143cc5025860e0c5a811c307065d40861838314a03f1214071500381f6400a80ec17720370c1c8065019818a3f94399473190021cc280bc7f30e4d405639086d78fe61b5a809c19d03f1404603280c51fde0532807c0f90189403618a8fc7065d1d5e40387568e8f1d1c18a46df90061b7a7c2c6871f0a1f12805c057015540264018732a00f073c0cf80c50126401637488010db9400e042804d015540063bd86cd818a1b343794fff8dda03127fec7f30eed3fee1c6850f07d13fe603286c49fef01447ba47438e8603127fac065028d3fce7f780c48d8b1b140624ff18fe61c027f7c7010fe61bb2362c6c50ddd1d0e37882f10d931b243a146fd90021bf27f6c06f04b91c0e3f1870e8d8b1b1438181469fd7075c0a34fe990061c2a7f3c21f053d1dce40087729fcb200c37546bd8d7a3f8e38e81fa9fbf03147ef871c832b021c0ca47298e061f8c3944fe18dfa200436946f790061bda7c2c8070fd11f760458f848e5720143ee424d8e56031436486f0848b091400f824c8333021c08f81989fbf20043744fdd80de0b9c7edc21d04b93f66010803504853f5e0298f6c8eab021c0cc46d18da21d527e3cfc70ead08a611382290d293eae1a9857f1f551b3e36787fc9fab05dc0d24fd38fee3f4640287469f9f1a841ee85149f9b088c01b4751900e1d427e5c207027a071a7e4c699098a15442be813d09f13f1e40387449f8b13042704fc38aee1aba7e0c30504aa0c823f6c7ed0d0d1c5e38b879b8ff21e6a7dfc55b065e3ef63da87c30ebd3eee3cb87ad900e1eb27dcc55b1f6f1a1c3d887f90fd91e8e40387a29f6b0d0c1a2830f0531172e2e586949f671c5c3a4c7f90e913ec61c282f785fe0bdc0714faf8986156a2e5c0310066172a7d6c22d05ca0a627d5c20b013e07227d4c3530d5d3e9e17182969f4b0b8414c4fa38af60ef423344bb8aee10cc23344b18962033c25d4fa18a763e7e25f84de9f3b007401983c69f37088410f83469f330d0c1a38089043e0b8c14c4f9786d20d0a7b9c3971ee53e567ca8c83080231d27cacf8f190e10146394f93869a0d1a3b1c8010ec53e461a886ae9f1f105c1ff8c789f1b14c47bd400180120014000847507fe14241f181490ef23e2e3f187028bff0fbc2ff86949f13035406d80368447088411186949f0f01c424383ec9f0b122421f4f838cf20b7c7c0c49101c53dfe08e84d69efb1a3c2974f7b83ce16827bcc36914353dde035810500f13dd603580789ee7022c24384369ee312047b7c071071e0fba7b6c06b020e01e27b5c48107d93da63458f678afe3d961aa86ae9ec71a2c7b0c3531ebf15fc3574f5d85ca0a6a7adc4270c8d1f1e40287c69eb3109c2af4f57824e064a7aacf55152a14f45594f558a82151c5424f538992132c01b4265844a0b841324f518b0a3d3e2618558938f3d3c4e3854b13b93d3e2a0854313913d3624e84a114ed) (ReplayFast.packedGroup 6 0x1d436a86f7049204d42f184dd1d6d42c601e86d30dea1c7403a81350a8a07ea857c05700c6073c5b5808106ae066c0ce8d5702b236d408b816b1d961a1c36990af000e01041438eb70e6a40242f18ff1207a09243f68471006200d4110850902823afc27685fea15f42bc03a84191d911a1e37e86871fd542be02b8b6b020202ac05682bf215b118c357504da09a05a400550ab839e1b8c39cc72303f1002e16680f519d20a940cf8045039e02046ab8739022a010c04886e10dba1b8c37c86e90e621c8c09a813302f60a1c0fd84c12042002c3a287830f5a161c2ac504d81f64132854c5e30489429e7648ebf214b178c230838f07911a1e08b86fd0e621fb414482870d4a140c195821b06421b4434350a38202118405750a18bc6427e1c783caa13b12640fd4045808a084c843c091205a0a1a826c1cf02be05a40b88db51aae3b2c08b819d209a3fdc735504d81ea0b34151821300920a1c39a87370df23fc43918135209a052283ac1350a7605221cac39507261a5282ec37b0189416e0dd9059837a1aba82ac7510e8941460d08f8ea00f057c6de5001821612ca7fdc4c10756137a7cac19b01553e3e08a8800900f073c843409580fa0252402c0e9200d17fe03885fe8d8f0204363480388f24002400c2d520b50a160408284895711dc25547f985ae41723f9c47b1ff51fc63088f94828f07440a347ef80d641d203cc07100f11fb60e890548fcf01f482c47e380b6090a3f0c4191f1d01d6031807482f301fc0bc428781020a1a0bdc07f02f505fe03f817e87cb01a41f2409180fa0242215c08308550f8e03483e287d301a41f443e780d20f9a0bec07f02f9096e033825a829b01940a6414980ca05220a5c065029510a60418428812701f4049409780fa025a145c081051510b6041842c8513020414447d58ff21fb23e4c7f90fa91e963fc87a48f871fe43e4473b900a1cea360c7f30d811be63f986f88f07200482846bb90021aea3b7c8010f051d863b787608e9f1dbc3a747418ede1d0238dc76f0e351f063e187c08f6b1f0c3da47a78f861e9a3cfc7c30f3d1e363e1878c8f031f0c3c047198f861c623edc7e70fc11f5e3f387d68f171f9c3c5477f8fce1dfa3e5c7e70f951b2e40386ca8fa3201c3ed47bd900e1f423b6c76d0f791eae3b687aa8f2b1db43ca47b98fc61ee2391c7e30e451afe40186be8ee3200c3b846878fe21a1a3f4c7ef0d0d1b2e3f48686802f1b2c00b46c38d86005a360c6c1002d1afe35f80168d771aec00b509b8652076416a835ca1330b8c32a8369053d3fae08b80651fd53f2e2be8fca8e67073c399425d80de09727d6c0891f593e960448fa49f4f02247d3509780be3dd27b5c0711ed510de04584368167021405940af810a02ba2f3c6970bcd10e60458438887b022c21e426180de098212fc06f04bd098e0378262853f022414f429781120a5a14cc08905310a6e044829a853b022414e44f98d3213e21f7c07107dd054e0368152815b021405640ab810a02aa058c0850161179634b85e48bdb1a5c2f645e98d2e17a22f5c6970bd513fe34c84fe89f71a6427d44f78d3213da27ec69909f93d5e0438f568327021c0c94191810e06420cbc087032d0fc603883f087e701c41f943ed80e20fb27c3c3971f0d42560288f769dd3041c7fb426580de09923c3c2bf0d5d0716175901e818b03140e28eb31dd2057c3c350938b860e82848c2a104851eee5e581a117651ce60408ce91aae0a9408a81a1051240bc0bc41c5818a07147068eab1dae01fc0ec832905ae085414587390f761c440ae8e470e6605646b1473380fe04540ce8178838b0714399908fa1163a82846c5c7006d420615687658e961cfe3f3873e8e6707140629081211a421410a808105a20ca4145873310061d9419481d905a20d7a846c2d11866380471d80f103b20ca484381591aad421e0ce870aa10b09b45fb508386a20b02840c15d018907160af80c48387071435681c2a0fb41f40cf819d194541f666881a11a85416e04081d9065242040bc470b83f21bae04087230e3e1f8c40187370e16416a062c0c50dd63acc7748e111db20b3c03f821502da393c07a870f19fa0a940cf82870e721eec3728091008605a46b5500f9fee3a22805c1651ad51bae3758e0d1d563b5c6e1807f06520b5c10a900e8dd71c3c80586eb1c0a36f467780eb02da39040cf904f83b20d8c81cd03103f11bae1688081042a1bac6c88caf03b20ca407582a505161ce43dd86e50e2205b46ce819f012200140bc46eb842a020416881dd063e40e465f82a5050e1bac39a5039842a02041688329201f0a2c380c7350fe61c041b1500b85a23a847008db519d202040ec8329022e0a9414487390f761c440bc819f034238ec0b28d568e1f013407d8f748dd71fcc0338701028e0f860b48d3086c70764033831f2071031680783e106c63aac7508c331c0236d416880810652076408b870f02fe05e40628e3b033a355c375873310061d941af46eb80aa0204168828b0512083c10982a1048639aa062c19b0aaa03c4031808105a203f480587350e661fcc40187010dd6413c0628ecd08e205242808f7aa09f03c403182d1209d402e040808505160a2410982a1201639aa827c7350e661fcc40187010dd6421c0a4470f86520204168870f0fc61cdc1458289041e)) (q (ReplayFast.packedGroup 6 0x2422c5c2eb1f010f7e2e08650837f1be437040c5a0a6129a000c0c5037e00047558e0d1dae33dc169821507be391c0e7819f01d2011473f858b189e00ec00582a10e72358c13882451e0a178c0b58eed1e02104c40380748e730b4c10a819f00160a8401d80e9008a39fc0e7807f00ce2ddc08a82711e0a42d437e86bb0f060e1c23887391b86058c780880700ea0f4c2098ef51dda0fb402f85e30a524132403c0e921611ce623883871d961fb22c5c16919ee3834723819f01d2358c75582d3039e045403f8067216a1bf4374878302f6162c0a4815f1b85162e2c586b11e050116153804487bf3b5c7068cf702da313c1ef81671ac50f7e16982150342045401d80e700fe019c1388f0502ba05bc6e18f0103ae0cac1ef86e11ffe3bfc04984710216110425943df883231f2195c6d70df23fc483a8074801700ec0739086800306fc062800b100e000484282cf1c0a32fc10a83e101ea068c0218eb6800309b40004097860e0cb2000c001188a401c0008cef188a025c02181691abd025e08b800119de067c62281cf01ea019c1ab82671cee3ba4770816902e2357c77185af03f61c8438f86f91fe23fa4099814702f20c148108fc70659000610a81cf00fe03d4167806704ce0f7c01c8001214a423c152819f00860a1c39b9009208e1c8c81e86e503f6025c24b81691eda35fa000c067059e0854133826f07be073c07a832b00020a940cf82870e721cda000cd1519ba05a47748d0f000a00e40e781f520fa328c0258d01212e178c06781711a2200048188d051a260e3c1f6909f079214942bd84f887bf03d48458bb319ba423c7748d0f039e01fc0fa81171fee033c0b88d110b5e0f7c0b4907d03f50f7e390871d1fe21b043c18149070e0f7c28083ed1a0942965d98be5008605645e5508f82be32ba195c11700fe03d45d982a5033e0cac143508b81ea067c75bc2a5210d201e00588071be205b4842480780163adc720816d2115002e700800b1d4106fe06280850e1e06fc7558e0d1dae313c033821505a601fc1bd8e47039e03bc4038eff020209a41388e7f1e0a42948478dc300da07bc0ac8d63033a42d43c184710501429602b80411dda11842f183c9006a0922847c11701de073c03f908f00ea1b4c37e87830d76052423883871d9714041ef8ecaa11f01fc0e781171cfe03bc8478f0102d6358c0ce90b50dfa1e0c35d8149070e14047b583d31de9423e20984071dda3bd402b90a4900f03bc0e7908f1b8605646b1803d033a09a41388e7f1e0a015c40380750db2058c3918f010b5e07ea847c07f05a60854033811704d209c473f8f0500ae201c63e80411dda178c1228249054200d4143873520123fc481e814908e211d42808ecb87da3bd263ec0750da61bf43c186bb029211c423a83870a023bd430183f4900f2ddc207840308323bb477a8f010bc6427c273822304911bc60a4872904b51b0e7c586c28d0f120425941bf8e1e423c38780c501020b348578067042a1a1c080826704da307c5838bf700ae3adc1bd80f50de2201c0df8c7d050d06fe02b880702020a8405581bf0d5d31f65fb815917ca045c02b8b070f0e02ac0cd832a900f04040e0846301591bc61668bf71796067408a80f5183e015c080808106560a1c15080ab015e118c1a981c68d0f42bc10a80670e1e031437880e501fa099c1368c1f17ee31ec60581cf18fa2f2c02b82cd01023b2c14382a10fc6091434380310336201a63ec1cf033a1a1e166808103f21c7434387828de342bc10a8067059a02043878085018a099c1368c1f17ee31ec02b8eb7039e03e485386f10f0631f438e816b20262f2a818c5a50a0e07ec8188148a167052437e86f4a15f002c700414d8a1e05327cac48d1edd1bc60428081214e16bc3788783208e1c7414381fb05423e52853c47108ee11d463f8c7103e601c41405049829241240bd432b839e1cdc80487030e4640f40bd81fb0b0e0caa765d0090d0e40f237dc6fb0d853ade0058215059a031413690a71d96334460582a501d60a1c82386e502d23ada765c26d04ce08540b382cd21660a1c82386e51d9603e407590af17663ba466e4ecb82da3b2a859c2a502da2eca857c16d18f5429e136837b0e1e302a817c179205e0a2a82ec57b0d5d4136111824a9fd7123c7b74ecd8d961d1275bccd120fa3adc6a14ecb97661eec5e58eb78086024215fc05701fa0afc0dd80aa8d0f11dc195c6b118fd0a0617580e28017031482e8e3b209a30cc07a82cd06ae0a04674800b054a067c01d8159012236d436e86871d950a068268c3304f23b3c1398e6b01ea2dac166805706560a841408d570fc609140188807037e070435748078156050405981011f450a0603181cf0102067408a803d100e07e414087210e3a1aec36b86f9070e01d409a83a509b23adc764c5e307950cae7358357215e0cac6ab81591b6a3b24765c16b1d953b260e786870da61c740fd85af0b4a3b2476681010906429c03a80411fd5429e08084131fd712cc2308eb6865739ac8578063039e020408a90a71d96058c6da90b3216e1bf437487310f063fac3f6873302f60a1c35283d90b16130c195821b0a2a1e9e3d387e8a16f073c85ac71d03f142ce01e81cf00ea42c639c86d8a14f045402b81cf21621cc4143820f2166104c2038419214e3ada859c03d022a) (ReplayFast.packedGroup 6 0x1bfc7c586df0db21bbc049807508e2110424a82891dc10ed60cf81671c81055e5b88e77050e33bc70281d905ae019c6af811503420ed41b18dbd1c0a2dc473b828719de357c0d0815d1c8207e40d08115007601fc390871f0e3a1b5c37c86df1fd21e0c03a8133026a024c0bc815720420eac225878d0e990ed601d86ff1f161b7c37b86d90122024c09a807505420eac12285e31db50a1e07f8726842700041bc8001001631141078ed91c0a076417681691a0a357c67781150086068410986df0dee3fa41438091026605e481087650555084e37f8212850f010c36f86f7012208d4099421386c6401a005c00106f2002a0abc499092a33da022c6b911dd002e0058e1102ae074c0ee80451be1055e0ab800b0002083c24b8cbf00763844169826904e237ec71183831be2084c086828700ea1b4c36c87630e4607e41b081a3063e34c40ac8d90850f387c20c8403081e388470c8e15071e017c2f183cb079213bc23542139be209c471182691bf632fc01d82d3042a084c03a86d30daa1b6439887710e460a1c15081f90336068c0478d3100b61f8c12280310b9a178c0a08e1509b20ed2109c2711c4609a46fd821305a608540ac8d91063e1b9414382a1048a178c70a816b08263882372c2d3042a0204033873520123fc480b903d0296096c238850107b217bc1f98e18842737c41388e23197e00ec169808100ce34c40d181f90e3e1c7436f8783012611c422084950426387a24bc0ff167e09a43938dfa808b05746c8400b82ae083c000849701fe042408686e519fa393c78c819f0e6e3c3c10a82d300160a840228e8904e242a478d47378076103c22480750e0340ec04946e58e020b4c10a808100ce0ca414587350e6e402436b8ff10e061c8c81e83630dca3454002811500ea2dfc0ac8d9d213a37725bfcd43213a35fa372d07d02b232bc0cf8d9c892f125c380815d1a01125e0ab820f04e209a416982150102019c00084970dca3a2478d8cfd00760e0c727819f00160a8412285e31e1e07e4390871f0e3a1b5c36f878300ea024c238840f0882084c78c46e58002083c0ab8269092e0b4c10a808100ce0ca414587350e6e402482386d71fe21c0c391903d0dca0d8c2388b7f18fe05642388caf1b3a00ec0cf81fb00ea024c24c84410966377263fd07d1a2a001408a80751946350c04981fb0882126c2598d7e96ff083c169821506520a2c39a8ff106c600040ab8269092e059c3ddc15d195e414468f4497892e2dfc7448727a0560af402b870b815e15fc375c37f0d5d125e169821506520a2c39a87371fe21c0c3918363092e05743758d15022a05640fc8d428dd7066c8158e31033a05646a64497865236a4815819b0e4e07e46ce415780020de40ab43e182da37c21e9c6fd1fc505f600d8f7482b717042f24157841e0b4c10a808100ce00040ab810501fe04240868bf718ba302c5d9870118f60ca40cf86eb205e0a2c6b181fb000a402436e903d092e024a0abc20f0002055c7088bf702fa056c65f816d1be2074c033831f07a634c40d19039028d0f4e0278f7482b705f40b68df102b642546fd415b863e056c0cd83e105a6085403381470092044c37f86f7201204cc11a828682b70b4c10a900305420a1c39a8ff102b605f60af8d9082b7019c18f814707c1055e10782d3000205f40ad815707a6317460583290e150f4e169804507a6425474443d3842a41448258dca82af02341698215033e41f46058e4f06520a2c39a8ff106c6055c6ce415b842a0f4c0ad8c5d20a2412c6e1415b85a601140ad900e8b0f0b7c339830082b70854828904b02b50f4e04682d3042a06841e98c5d0f760ca414587351fe20d8c0aa8be487a7402c169821506520a2c39a8ff106c6056e0ad81651a3d05f610782d3042a0204033800107a636d43808d5718ba2ecc605832920960214375828b17ca07ec39b900900da1c0c81e817d08e2161c63f81f105be038a6e5c15f02d2347a6dac3d3041e08546da8c5d1002412c08a8dc397ca05545e54db587a6355e10782150fde33f4400904b022a32bc0ab8ca29a0307640eb8dca87a7083c16982151b860f4c62e8c0b065206741458bcb0e6a3fc41b1815917c90f4e16982150fde0f4c67e470183b2073c72743d3a0fa0ca40ab828b0e0232ba107c00106f2083a1c3c38f0c060fba144c10d042719dc25a420f851230cc1078ce901ce3a847008eb305aa0ca41098dc30e1638ea109c20f1c0233a4000819f070638ea107c00106f238047508eb3042600041c38d57041e0f4c40046c78cee12e21c3c1151a01084e0008379000203fc0cd8e011b8638ec0ce8d5700aa02ac1508289186603bc0e7902b1cd600fc750821300c601fc75982d506520a1439a90090dae3fc481e8075070e0f4e08b8db4870f11c475086c7070e0f4c75f83ed0a021fb46dac1591b69370e1c180009ac70ca416a86e90e623454009828a857f40ac15f90589a032004107c20f042639ac02b8d009a2b0ca40ec81788513000468a8e0119d23a8414483791d650a2614481691aad0a260d0811505aa0ca40ec905102f2083c10987111cd6411c02890910511345668280009a270d9c071458b83e6162a687c5af094d1c2e0e7870a9a0b04143f74d01857a090a0e2c1ef00da071267bc1fb012631f636f871e900f0e541e54739a122))) (q (q (ReplayFast.packedGroup 6 0x3622429c65710bd20c62ad85830d6517f62fe8694904f425c413883111724294417817711a6214c0224cb986a2021400d8089005a3e443b882c690a7219418580d3010a022401686570caa097c47188e70b7a214c46e884106a20b1246ec28306621914459c7db0eb9214e044808705f6214c12a8dfc90bf0114469485da16a0112429c0d3018e210418082830caa239a418c02b01a2429c0a94827919a42ec84b90a510a632e4413835702b220c485b4855846e3c02418c0d10056054c0448087214e195c32a8673116620c442e885f10aa187c14181771c1122ce01680d301a200ac0a9865704be429c04488dd065205dc85c88b291bb00b4069865704be19546f48e0311b942de356815d0709380e043861f04aa380a6f4c0d10056054c1ab86b30a42057485b8d29050620e42a588329a5302140448087196e37a40d18d28a177214c85a88cc9973429465c8826a173187c12a8ea6a16b1ab4848c08501120bec1624cb9a12e214c65c8379212242be32a88cca12302143568089058a42bc0a1830b0d3e42443a98322a14f022c043908ea1231d6419686b710720a0c4624cb982b2057465c4d3d8d6e2312665c6b7107132e60428087199632e2429c16310a5233635b86b51199214e068802b02a642c442990b49997424469e81a1199540563ac8752997332e46f5485382ba0344015815302b238c48529097202a207c4298177216d4056068802b02a638c40a18085010e057c4138177216e1adc44e88470a9204c46488bbd214e348c01d80e700ea0d6c80a50b7810a021c69a8df50346330a85ac6b71161209e35b8826a163022c04384cd0ae142be35b8858a1531adc42350a78d3e0c2c18b90550645223e4478547110d214e429854710b14296042808702ba05640e1509d8412070a660c1a3033a330284bc8711a571adc4354cb99a56068c65c5091833a067c64e4cd583423352847c4cd0b2e15ca846c2db211519ee33d86810a293e562978f950a6108b6115822d0d29422e10e825ea10f3afc1aa80aca10b043425b507d80ce084435d5075822e1dda838c439087e15dc770506b81d603d45d250618b4a16bc642505983d60cf40c850538212079407150518212079c071504b891e0fca81dc21f052d40be036902e9c0b133470250398b761762818c4450886327a3b1c76307c540be0388532a05b0e6c30483eea04f100c1f350198aae10a2805c2a52015403e10a900b812240b481a500783ae045c0bc500589662f327f9c08905c6038a7f1c5970ea93e3e089811719213e063c382428eef01943bb4f3385f20d4405082c49e630384067907104bd3c6e0f4811f02a53b2e2438eca9e3307447f9814a9e1f0cf47d34f0581fe02ba781c57f0152072a780c5b90ba93bfe25f853909c13b963e385d49dc313342b64edb8232064276bc4c709ed3b2e1cb83ee879f1f0c3ef43c5878a00841e74ebf820202ba75bc74f06293ace2ba84c709f13a263cc87c70ba61a0426f4e4f898e13f2723c3bd09f9390626284fa9c771a3c2f385e500be0e4c1e34e31898a13e2711c3bd0bd538867e390249c2b0a4c7c94e118aee10cc2b54e0d8af238160c3856c9bf7171401b4df18b8a170c01b4dcb898e15aa17ac2f520c1371e1a686ae9b87197c0714db58e7e1d726d4c1310351367617d83849b231d5c38a4d6b82d6071a6b1c5c10bcd357e3c587b29aaf0c1c1984d4d85ca087c14c4d43810601f468a4d31810602046824d1f86d21acc1a082e5092219aa68ac49f089934162dd86489a0313042af4cfd810a03f40714cf98626334600e8242997f15fc7d5835301c602140e44caf8d5a119a63fc5770ae131f61c783ec98bb07e463e809096ff01640564b7180b609225a6c0f301ce03c467c4b3f83ce042c80248019b8e10246e047ef834602423ddc2d106b91dc634b82488ec741ac03a47378e6a3be42098eea8e6b0ff42038ef08e63013405647278b2a1b96266856a8dab07a408f8190892f159c7ab4495820a0f860298f74876b077418f8ff4857f1724846428b851611dc23e8f3085173d0423a8f32841f182434a41bd8afa1aba05bc39b07321a52005c08105aa0ca480c40018002083c00580b7037a311407780e71c8233bc5b88269057e39da0dec0b7001603940b68e4101d21fbc677415588c606f405640b78016083c000815501ce02dc24b8cbe816f002c0aa80e701de02dc1078001076a33440b3828b06fa33f2145c21506520a2c39a8ff106c61eea1dac00b02aa03bc107800104d20e0c5a682871c610a261ca83c6842712041f74155801605545fb86d5197e03a41f0415580020de40aa41658faa1ec42ac41558016084c0aa816502d22ecc0748c0a82cb084c107800b016e05940ac849482cb01540728f7482ab084c107800b016e05940aa84948427083c10a800b016e084c14483b50daa1b9408a880119fa03a472746e59a8603a465146d581ca1fba1dac20f042a002c05b821302da0a2662e8f8f1795084e10a86d504260ca414587351fe20d8c144815f07691b560ae816d092b085462e8be506520d8c813828a876b2f2c0ce8c0a851336740ce8d1e842735ac0ce8e4e801700041bc800a82af13042ac400b8016381476c81d9041e0b5c109807f16e2019c000826904e239dc772828719de055c1da828906c605646de42898076) (ReplayFast.packedGroup 6 0x1ac20083ff0806154464551058802100c03583ff191605ac5e990f7191a44140b790f4a20b07442aa8113209205245fd86ff0ad21e148868c80902701ac200806f080630ec87b83ff1916154c0b5816f17a643d408981d10cae204c3588c629027018418f82d70d8a203c1ee881290b70fdc20183ff0932128c06d80d700d6216c6358c6d220a443c2a885a0a21f131c2ba816b09f9441603583f708060ffc635855302de14048828c06a21b0e34214510580d601b45f0806f185e44043588c58984b075c83a485b90b644142a984a30932100c280802900320f2c2f18697078e05bc6128597221216cc037806d00d62ffc5eb8bed0ff2442e3588c04a213035c01281931ebe1d52809c4c109be1e5c3d690130ab530963398c24a20f15dc06b802518fe11ac0da8190a20b00a400c885b0796178c20183ff00d6315461151038d6e238262ac06f00d630dc339826718a5216e20183ff0932128c06d80d70d32315464490dd0b423acc2ba86af00de01ac61b806d17d2059c607885b06e6318242dc31f2202195c1ee885aa203018418f82d710163c6262ac4ef09e6100c8804c2580de01ac61c8c2504ce3152880c6990d5e035c064806b004a0064750838106a20d4c0558191105643fe87e8bbf173e067c5de50fda1fa2e940d08beca1fb068c0ce8ba290571adc41550fb847a176a475c6b711d506fe04981bf0269203e3bb8551101d43e6038806b17a610045e450f780e201b40358beb08022f8a87ac07100d6304c2008c08a1e71d2418a50ef80e243bc878c403081e35b2877c07100d63cfe5e483f7178d3236038806b191a3cfc20d8c76991b100c2008c8c991301c40358c8908063cea876c07100de01ac6188e699cd209cc7544ead80e201bc03583ff083230c2736c06f00d630d473682731d5943ae87585390a8a21da875c8790a76229a874cecd0629439e133826918a534a66948f00a1cb320c871ced121c309b478350df860a08ec2dc8f010d463e1286ec07100da131429850db90ae095446050d984ce315a781c3551e05435e2be857f078d43565ff826f1805434e13882791c6943461b490cf86960e12866c5790d5d432e6b38bc304e23542864d0972049431e038806f0b7e183a7e7c019004e09223d3c6a10f4e3f3a66cc0db019233622b2c0db005211542b2843680131b643bc840300111eee0e987baa18b0d341a14f899f120fba861c48f07dd4306725826d1c7d411e22d900b872210da7f1c3691fc50a161148fec800f0ca4152800702f20014009900a800f1c4438190470dc60a1400380909ebf0d3c7af50bf8aae05fa805c2cd201542ee1cf8694a15f0b4c12d47278aee10bc393504983ae045c0ce9048a15304643aa50a78916192c1cf8438a13b3d6c848c7db0f6540363e887449db31a7c75bc6b70d6a27ba2e7c7450e9e1b2c3ff85cf0d4d3a9e037825f005a038a750c34b0d5d3a6e262869486330ebc272879d0f421f2c3a785d90d060c6273ac5bb0ba519f633e867f216939ce266856b1d9614d2715c68109c137f6219846c8f1b1e343e64df986aa02a41624da380b202ca69ec61b11c534ae2dd85d51a533adc3e74cd98ce212e2665c02d1fd930fe3f4885d8f3e137a40dc85d1036332c44588cc97e31754447c7cb0e95222e1a89090910f0c1418b481b90ba206c695481f9a6e067c64a481b90ba209c4438d29005a0a8400d82431036034c0168fed018e006c0448e65103e34f4739481f810e02246fc80d3005a3fb41bc83831115206e069802d1fda0a840638089046a2fc440d881f185209dc1398ea70b0e3a6a40fc085011209a466c8bdd17560de41c18c3f18020c7c0cf881e903705b40b4888f10352fc6063801b0112021c6fe82691eea2fc269ec26d1eea305a69dc61f0c4e235a694c85d050642bc69e4cd984d2099c61e4cc98d2e1aba445cda31116207a462c237116316ec2ea488f811234a4447819f034234ea447cd29010a022464c819d1991222e042808919b2067c715488786a60a8406a80d301a2008c042801b005a021c12182090386072465f812b027a15e485490250e9a1e7c458888f110e3f1444548b18116022435b88cd1162195411a90bb1189382621386429b4739d46d1831f1cc936f631185d4915b16ec141864490cb109c2ac485f8116021c2ba900c90bb209c438886510be21744178177117236f42ba88d31146213c1858131062e1d343cf8eff214e22b26dec871104e217c42e882f02ee22e4432830b0116021c8588571115a131c451884f02620c5c3a6879f1dfe234a42ec86501a600b47508fed1c12234c6de885d108136f62bc88b90afe2254045808500360224016808705421f8c12381c307be0dec4738283084e36f476c4ea190ca034c042802d010e36244208fed1c1215f42bf85791146225445c88d31d4242fc095909ca17f1304045808909c60ec446d83df109e239c85ec23521770a0c85cc4271ced3a86185808b01121e5c3ab86b911de19544738283084e0cb46decdbd063e3a8285bc4270c9142d627090a5862e425e3a787a0a01b131c2b84e0986a602140438209039136261a98de890bf362442f900d109d362642f886501a600b40438e091fda362411a884e9c130a84701c01b005a090a42fc841197242d442f4df789863d626f4c08501120b1a6c4cdf7063e)) (q (ReplayFast.packedGroup 6 0x1ac5e8824d102214040378bc100da2eec0308cd9179a11d41ff8bcf02de2efc07b8f190d622f1210cc06b00de2f0416b82cf178a0de45e142178432085c3654e1d8d4e1b2c3fa48d5979e0ffc5e6424d80d601b45dd87e7049a2efc0b78bcf0a12229a126c06b00da07d412681728d9f1b3c353424d8a6e01b40358bbb03a201bc5e08bd115ea1f9c06d80d700c2204445385a1119e154c1ee850d0a260f642638575118213f446a8bcd21f2100407b86a70fee1f1c65e869506061ac43f58bc504320b5c18f824c997b0e8c2db85dd0ba622ea46ac0db019238723f3c0db01ae032403586e70fce396465e8bcd17a22f3c25c84b3218e154c2d0857b098e13f41de8cd911a9431e0358bcf00de2f040388bc9179a00a400c855119b22f4c1fd85f3178e0f2c863910291c31de47fe8f8b1ffe00340a448d580d601bc5e0807117922f4c32b85f311aa238265ece590fce32f4035807102d631d265ece59197944661fd8c68997b1f9c37380db019201bc035816b190630dc88c84b90be632f288cc7e700d61b9c88bcc8319b2322a883c5bf0bcd235630e862511a9436634785309b4f436461d47818f021ff25fdc63f0c7a16fc2f547e797f605ac3f3840707fa369c5fd86e701b603240378027220e12e488aced11e52443c889c2691d29441e3f3840707fa369c5fd86e700de009c88391119f1a443e2f18b70a20f33647944f8d9f1a09a41398ed10cee3aba7c6ce6f1d2a09b433b8e828fcf1f9c6d386e701b60324038806f1e6a3b0c7a5c4b90cee3b261368ef89b4f2fec3738da71d9205ac7a287e71cb53d1606d80c9080e38747a44ec9883a10240b58e5b81b603240388f351c3b195c25c4da797f6369c70e816b083a01c403782711d85387670e8e598a6e1f9a70ec07102d63cf26d3cbfb07fa10242038da702d63cba6d3c40708122fec0b58da702ce398a6d3c40717f605ac20480db01921b9c7a484b308c2346c07384531e8a11e4041806f1daa3d2c0368da700c2440c1ee8f190d623c726d3c16b1bc52fee37380db01922fec6d384091bdf360c25c806f1aba359e33a826d1acd369e5fd807100de35546bdc2711af932f632b910297f71b9c06d80c900e22fec6bb8cbd0971353e2bd8e30997b01bc0388d551aee322633b826d1ac12fee37383fd19b222466b7889117f63f3c6a74bfb80de09a46ac489180de35642f1881384d2353a3f3c54b0a8a14fc44f90dd11511cce01480191d9106c6012801903620502373c81300e201b43f386e71a3a22446ec46e78e66128c24d8813101a1f9c5fd855302de106c24c849301b6035c0388cbd21de35ec6be8d4109ce13bc2d08555191237bc00a8005022e34bc2b48d7508521c243738da7012632826f7c0711a8207440378d5500c2342c6508da780de01c46aa8019004e09a41368d4b1ac2178c15e82469a1701f401d80930dc21b747f8878304a23fd2644c69901ae01c4012819b1a1632840cf8d2f0ad20644235834b1911342e06b80c9004a006405680ab08b631fc6e38190997b1ccc251849b102620343f38bfb0aa613640b7840f01ae03240388025003200f408988911cb63c8c0e884e709de06fc6858cbd033606740568e1d08b615ac0c94cbd807a04d437c872103f106fe0d181be91232034399849b10261f9c5fd85530d3205bc24980db01ae16842ba88910d5d3226014801919920f22448cc890d6e2242644c4c70aea13f40648019191232f422d80ab069a441a65ec07108d615a44158c8d991a37bc0d08cce991b068c0ce8cbc99130d3c883856908b6070a5fdc40f0836106406d80d700e201bc014801919123cf47908ec30b423acc5fd83ca8fcf059c4068419102601c40b585b31cb11cce280880d081e106440984990936128c038806f00da00a400c8027191a23ac39983cb1e4243bc6e68eb502de044c72887ed0dfe1b7c134826d1d163bac3f3824691d7036c038806d00d615442628c8902e63acc7c6473391d600a400c8733078d23ae280840f083201c4037806d0032009c79090ef1b9a3ad40b781131ca21fb437f86df04d209b47458eeb04861f9e15082bd0fce33fa399c50108361064038806f00da006401387331d8e376c79e8d7d02de044c72e87ed0dfe1b7c134826d1d263bf412182a1057a1f9c68647338d2e1404038806f00da17742f188eb02de369c6d98ec51c72355428c81130d2a1fb437f8fe9004a009c189807100de0c9c3998dff1d4244062bb91089b4f178c038806d220209a46d3510182de1404880510d84a21e0a880c07104d238bc1368e7d06f2440474348eb80e201bc4758ec29c8f13142bd8e46a20b18cc8634c8d901a103c20d84191026323278cc31f05ae3c62646c071005200640b58f3d1e42323486e83ca991b01c40378ec317f7178c475c2691d212036409849b00e201ac40685370a9615142d7853f112222a444f8c090af6059c718480d8936204c035807118ee20340378c3100da2f8c24c84a300c231d40b5816f1792302408981d117f61b1418f88ea97f701bc038806b18620b5c475c6b118b520360358071160a020c03f880d18e22fd42b491089027128440988ea90b7131c2d0481387ee100c20084990936128c037806b0052006442d8c8d161a43dc61d8c6f1026140488683c7220a44243588bfb0ff2318a886cc8d1026) (q (ReplayFast.packedGroup 6 0x129436680f70f451b3636684a8894b129446a4bcf80fa020c5cf845b17952356035821900da2eec0ef806111aa1bca475c5a90f4705bc5df467b8b4606c40388bcf197a35dc33d85a902de350233dc07100d62f2420d8d7d1ac201b468e81df08ee03cc0378d5500c200a400c87a31ace1bcc3ca867b07921104254866d0c7d1e8e038806b1792106c6be806f1aaa00a400c816f1a8223ac038806b179201bc6aa85830aee35c4650845b0ad6131c3d14d7180e201b468e806b179235840ef847701e6018403e86ef1ad31c8c0fe4d6180de01c46aa82cf05ae35841bc8d689acf036c038807d010632848238d74997b05ac2d14c0f81ae00943aa834f0325045e0778116979f168c0b5806b00e22f240378d5501b6032425c826d1ac219dc6bd4bc38f421d3c18e48d58eda164244bced90d4d1f9e1ee8ec28b471f9c2d181b10b0640bc06d80c90966117c2bd88d5112e01c40358bcf1af20ff46b848d58b461f9c06d80c9096615fc2bd80250032050244bd0eb197a225a08bc11717851f9e2d181b10b0640bc038802711aa059c3f38f8d1cb2352c6078f35081e359c7904c0f80e201b4875841308323c7c6eb84f50a0e225a3f3c58302ce40bc03587e721d6101c1ff850507f2225c27a8c688fcf3d140378027181e0ff420191148b4706c43f3910511aa3b242d18f4b02ce303a7a5c5a30b0640bc03583ff0a0a229c0b391168b4701c40358583205e01b46398c7517c6168c7a54ec980e2438c72c8ec90832448e1368ef69d9301c47648e58a1c701bc203840321c544163f381b1220a33642c1902f224601bc893840922533c2c1368ed4a24f160c817912300e201bc77c912584da3b0a891c8a9080e01c4037806d0a0e44866e0826d1b6544766aa81671c71441688e87e70362160c817912102ce441428288a8a20b01c4036806b22094486037806b18a630dc66c826f1915447e202841118c944760d88583205e01c4036806b17922eec5e7850f1153229c2a588a891ab01c446a911d1af210646bb511d880e100c6c048d580e201ac46a8bc88fcf0dfc3f351178b4a3032888c0db0192443e33a84b8a20b2f8c60485070b4a229a7a2c07100d63cec3f88f4507fe321a863d0c71e42107479250c78826105479e47e781b6032403886af0bae1f9c86384b90cee440c5c784131705440e1fe8409080e3cba863d06108060ff42038f28a0c32e342078b829e77101c79d4c0f8b0640bc036806b181e320c5f48fcf8b52143c4534f8d8b0640bc038806d00d6302463a906117c63d2e28388a69e8b01c403587f119153cee20184091e91396e44785da9ca7175c5c34cbd8a8614ec44f4c5585da09b48764c29869a064242dcc7907f231ba3f3c07100d62c2c58283f916051dfe037806b059e0b3461445d78052006434c869707950f6e63d84471769093672884031ca506c6126816b10b61f9c46781b107b6230432b85d688470e8c30886990fee1fec3e3877f197a108c34a86570cc20c0c46488c30fd612742dd888d077a22ea1edc3dd220506c642d87e7119e01ac44d854903620f6c63583f707f6445a1edc7e7119e226c2a4806b0362216c03883db0fe2322c3998c2318aa175a1edc0db019212e466c806f00d630dc64586570be623020d8c7e7119e226c2a4885b1022093406d80c900de018401480190806102439a83cb078e1a5c2208e5b1daa3d147a488c10972118422f83db1a3619d401d86af1e16059c0d882cf1cc620147134e5b8e66175c0378f8c8e6b10241fe840301b603240378f2f1e523aec25c867704da1cd242dc7e7119e093406d80c900e201bc0358e5b10b6226c2a4816b18ea3b0c790840f082a3cd47a58f3c906b0d5441a485b849a05ac42d4eada20a232242dc07100d6216c8878c7490b7396c06d80d7019201c48878f3b1e42103c79a84b30af613dc262885a9cb71f9c467824d00e201ac01390c71cb6124c75684f3077a396445d8625221e3cf46b38c749d5b124c467807100d6009c44d854902d63f3c72c4e5b8fce233c126911d113615240b580db01923ab425c88cf00e201ac63a91111e7a396c30e88c0a22301bc0139110a23b1f9c12688cf218e0e8c27983bd11761894887841f0efa1dfc7e887fb0d4e211433f8316a21f1f9c88788ce9d5b01c4037806b004e3b04639816b1d59446e18f8f14a18f00a400c83c709e6431c887c5432207437445350c781b60324259802900320f1c2798e5900e201ac0138fcf98ea3ab66a58d67a21e09a46b34e5980e201bc7618ead1d81359e74884191d1d352e6a5841908363cf26a5cf35083a3ce22ebc6b511910936038806f00d600a400c824d1aaa2f246b38d7721de106c6be85d711d70f2433dc5e30cf5175e3f3824d00e201ac5e48d671aee106c20c88cf081e43bc0378d551a9623ac1de88a70bae22ea6a5c07100d62f2420d8d7d21de01bc6aa87a38e6619ee1348d4a8baf1a7435387f70fea1f1c3d1867b04d2175a6b3c7e7049a359c0358071179201bc6aa80db0192322425c4d6780e2036c0648d7d119e12e4448c61d0cae2302126c0db019201bc1268403081222446c18d5d1ace12e2448c24d19b20ff4201889097a3178c7e74bc589de1aba5e1c19f1a150936035806f17821f9c06d80c9119e093487c8bd3179a17cc31284b91182441445d424d8fce) (ReplayFast.packedGroup 6 0x64c2bb84670bae1aba288c19d033601c4064806f00322cf46468dff1c2602b423286eb04da382a1d2c0b5002e045c1d281a31012224403780711d8220a4136849905763bda1d2c0b5074a045c09580710a22070c6468d0711332244412482980e201bc760882184d23a3a1d2c01700e201bc0da83a519ce32f440cc6ad0d561baa1d2c1170346035c0388025101222441a98191069a0cdc40c83a51db920261a98824836b035c0648025003206d461480aa874b0a941538898816b01c403680b503a2074c0ea8dc90d623762195d1010d5d02d600b811701de00f406d80d7019201c401284b30972110405a832b117620a4357857b0afe15dc22f8193191a20244108bbd082a0e9462a86e10cf6343433b8cbd84da33d262ac03d00e201b4030826d1886376c33b8dc098873fc40898147049e1b025dec07119fe384c855867a905304ac038806d0d2e1aa42eb8b3317062c6c0e58113034606fc1d788289177036c06484b9096601c423084630d5e2e0c20a8b930cee09b45ba432b81b60324259801700e2045c0378b69065642b4673432b80da01c40378db30226036c06484b3088203bc01e81a30cf606fc37084d91fe20cac3f68ec3114b14042a940b5802e045c077807100de144405a88a519ce068c0fc48a584da09a41a888998d5a1aac03884990dd639f2288c0170d5a1aac28886eb0e3f31540388898816b005c08b80ef007a1c7c36f80710d561ab405a87ef05421bac24c8c55113343b4411c2691cf9126600c8027048502d635686ab00e201bc673826d0dd633d200bc06b00e201b45f18117002e02d460481d1022605247f887210dfe208c63980f7112207ec0cd81a309322ec2448c5a90dcd126603580710192006405582a109322244621449981ee01ac038806d17c6074408981491fe21c8437f900900de30c406b802501020b4c10a8777206a126419381fb032206745fa482380d601c460480db019212cc41188990086012c5d8846118c9226622086df00d601c40368be3022601bc61880610cf62ec42308c6508ae22446388c430716205a448c0c9003202ac037807100d630c443382b3183a21a61338c4c8cf7068c33d48678192006415b80aa9047110436f806b00e201b45f18c09022601bc6188b0502560364030802703363c0c2bf88131762118422b8c6518e2012c1c5881718860a5c1a786ae902f020410a86be9027010c33dc0e9012502d6038806b016a05bc63a40b5816a06b62a28549119d02d6035807100da14dc09580d7004a204c05a8bb10cf62fd40c981ad02e519ee03580710256204c05a8bb10a6e2c1406480190cf602b405588171046219c45281771b8e21a2433cd4f113205dc6e38866904701c4035846308ca31cc2058c64902f208c6a788208cf701ac038806d016a2ec429b812b02e601ac0388b0520b502d6035807100da2f8c08980b517ea075c859867a816b010c035807100da2f8c089806f1862035c01281930eaa066c09a86f50df21bf437083b50292316c05a81d1067a02446048c43054a0e0c62648138a6e3acc3c0c89b0a96227a33dc043034204d22d1c1a319ed144600c80271f01085e07481be802f005c66c82168a171794210c68f09f9085e00b80db019212e4038806b18f201bc618826f0cea313200bc06b00e231cc08b806d17c606c463a816f1812168c2d484770a16144407b8501022601bc618812b0aa6233c21083a3009610345e586a70fea085c00b88c9093a22342bd84fd098e18fc06d80291f4610fc1d3c6610c79005e40880610cda005c45d863321b5005e1d683a709521e5400b45a380e201ac0d88c750a02045c09580db01ae31dc37385a10aa6233c26385750d3a13f41d184218d6a232444886a70f0210820d8c53f0a86233a08bc07100d6168c08b81b1102e2ef4035867b19b201ac1fd8812902f045c0d88cbd102d3226038806b179f301c60683f718112f2e038806b17963194639840d18f12f2e46a8c6f07ee321a5e4c3f718692f1e5da83f7175d2efe62583f718a12ef60b58bc8902b0b3c40a4bbb80da01ac5f088eb87ee2f9a46ac4012231205e03590ef179920561698c3c902705ac5e9467b82d62f1a0d8c5a300e201bc0d8867b02d6355233dc8130cf610540d885a301b6032425c807102d632246be48138cf6103c0d885a300e205ac6bb47a3902a1ad440b467b8362045c2d1807102d635b2252c2cf100906c62d1811707fa100c204816b1ade33646b941178b46036c0648029003219ec08b83c709e606c42528403081212cc6c144a580d600a400c83c709e6036c06490f9200906c62d180290032045c1e384f3079219ec0d880db019201b403585e30aa205bc25984a517762efc7e78bcc894b01bc20188131ab1045e2d1816b022d0866037806b186a03dc5ff4117843206c433d847d0bae168c037806d094a10243d18cd91a4235640ef8117194a1194375826d1ac9045e2eb8cd911aa3594375806f1ab201b4690844101ae0184012857f0aee05bc0c98d45022e34ca46ac06f04da35623d1c4a501b603246f744a580d6110423e80d700de01b40308025179a2eec5e0845f08a611845e5838d19b22f4c2f987f30eea1e1421485550aae2ef4607819302de072a10cc1b10cf611f42d1806d00d6100c5dd850f11d601ac5e7821900da2eec0ef844100c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c747f8878310870f640a44809849e1cd40b78017022e01ac8888c8917960744421880917f60a8415e8bc70086068c428c0e918b9210e12791110ce62f2a415c06f00d62f24617480981b20324180425981b60324363424f849e096400b840907fa1cd40b7806f101238fc71b8bd11c5212d41398e349013093c12c801708120ff439a816f01b60324404882b0d8e3952415c5d70e16117c3754809849e1cd400b880902de09b42048e4b04d22f447164809849e005c1fe873502de09b4721424f84b2005c20483fd022e044c06d80c900c203bc0e8824f096612e4220845f08c61154404826d0cea33cc77681a308f2342a127c259002e10241fe811701b60324415826d0972093c33a86f919b23bca127c0db019212e413683fd108619d4679824f04d239ea421c0db019212cc220826d081200f42eb88430dfe1b7c33d82690dd633ec5e88cda9087036c06484b30bae1104030826d02261fb41da83d507b21cdc35786eb06e633c2415c259002e10241fe81170e6a0744077803d0a6e044c06d80c900de12cc220882b1012114c66c8ced1d9e1b8e33d81bf08f20e3437086dd0dc63fc43b78723074a404c214480980de2022415c0db019212cc03784611013336475e4739908604d212cc0170812100c1fe806f1012096439c8ed31d721bac5e88e6c8e730ff4201880904da1ce4134882a8e7309b41fe84031012102439c86eb1e111ce61fe840310122f44375826d1ddd093e0d1807d01de00f40308019004e093c37f86df0e71093e0e880ef007a044c0a387ed04a2093c1ea83d91fc9210e26c855290571bac7404259802e1cd4204840307fa05bc038806f04b2093471e8e6109de1ccc1348e3284b3005c20484030e6a045c089825909de144441588a50fd920ae0148019078e110401e806f0dfe1b7c33d8ceb1a3209a43998cde84b3005c20183fd022e035c01282590afe15dc0c98e17033a208212cc735002e0ff4201806f1d7207440778117007a044c06d8061005220ac2bc857d086e154c7938501010611e41c687ed0eee1bfc38386bf0ef609641f4482b802e0ff42018117019200640568d03034620864158824903b155c82448098bae2e123c0c1a3033a330a39ac0170e6a1e042038117080604ac036806b02e60e04404806f1da20e0c8704809880e0ff472980db019212cc357806f08be0dec75d8f13063e218239ac0170f02101c1fe8e53022e04ac06d80c900da01ac40484b30e6a05cc22f83810d5d20263c0801708060ff42038f451e52202486e806f103a3b42404c0170f02100c20383fd1e5201bc7688f45022e04ac06d80d71012143c7a385a11d662076399911290131adc4534781802e045c095806b10120ffc1fc85090f0231a445481ad805200640d690dd078d1e0608b8809002e142409580db019212cc45481ad9a9e06b43c0480b88ae2eba404c117025601b40358173002e202408b811300d6320c23a806f00d630dc030838306f6314c63082cf01f20c7c0ee880b0d8920260358b0b00de30dc08b80db019212cc1bd838118c21abc18f82090af6214440e813110851cde021807d0226074433d80e90dc21b747f886c10f06095c7fa470b81b6032425946f981b6032423084b28a2300a400c8465117512d62eb80db01b2032433b84b50602117c7c843a583be02462878148802f024400b807107060e9437c85111df2107477e807100de3aa41348bd11cf9144637c83a50122005c038806f0e16144420e871f84da3b1a385c38317a21c7a37cc16f01210e9604883a5002d1446038806f22490e961c1807100de05bc39b912500e201bc209826d1d690d761ae840f082a3ce21aecf1f08363c9215dc2bb093102d620a8b828123005c08b807100de02d471c83a51c8a02441ae82bd0df10d760388b4b0192006438580aa812301c40378e39007a333c073835d0a221b8404882a109321be61348e2e8a2301c40368d9b022601bc71c8ff1076a0de4726435d80e201b46cd811300de38e406b8025033632340c8832706f239340ee82d7063e0ed4382876b06b90e9600b80b500de01c41368e38816b005c038806f00da02d428883a50df2074489046f9802e01c40378809002e045c077803d00e201bc036840f083622440fd87210df21c7c599826d1b663ad44108ec6966701c40368eeb1dfa3704410c7330226136409a43a586f20e944108017177a103c20d8c55022e2ccc0898511185132f6448881098ab01c4037802900322da462a8eb4966701c4036802900322ccc6e68c55a1ae1aba614c0ef007a01c40e8903303f20c7c39082691e1a3c5c37c8e87026a13643994bbd8a2202d400b811700e201bc0368ec11bae044c1bc911b2065208628880b5002e03bc038806f00da208444c8ec11bae386c1bc904f1e29208600b81171132009406b8191064e01c40378ec110420b5c1698f1520b23b72410c07100de3b04077803d0032009c1348e8f04860a8415e82b11a0e403c76e4511816a005c08b807100de066c0d185111d82341c5de902b10412ef6038806f1013448c7604511822e035c0cd8025002e103c28881930832068c1d28071101233fc58d8d090d5e2cf601480190aee22ee27783c6905315dc2354809874a02d400b88090192006405680d7004a064c2bb807108b6418435748098192006405680d7004a) (ReplayFast.packedGroup 6 0xb3c23c838d0d8a075c0ee8bed180a154c28087050eea0fa42f9882a8e0b01ac03080250dbe205c0498c0103364162362c0610d7e010c046807d022601ac01286c50d920c7c36f8817180a024c600819b20b243f235fc04300fa044c0e880e90d7e19ea0bdc16f0226036c06b806f00d601840bd86f90e162ecc5d28ba90882020c23c838d03a244445d680f5059e159436485010dc3143c3c28bb70b4710a41d2c5550b4105ee2eb816f00d630345da851102f60bc63758c5082f701ac63d8479010601bc61a8113059e1594280850f190a14442eb80db01ae16842a984e70ae206d435740b98096093c39a816f022e044c00b812b01b60324037806b0052006405c82f1078e10dc21c84d909de15441d28c35181a07442d18c5102f60b3c07a8bb5015e02b41aa81c70ad2321423e850f101d0e9600b83a5111a222428786e68b470064025802905e21cd41e384ef0b450e9624d849d114e23241ee8653118105ee0218555022630340e881a3026a1bd437e86e9074a05ec642856917f10bc602585d708b21bac17846bf8dc21b7c7f886c90292030c1ea87368b47012c2eb86ea85e3012c22d87350172093c0b7806b05e201f45da8cbd17490bc6025845b08b2110439a80b9049e05bc00b81170256035c035802505e230346018ba508ea43d407c832b03be075c6088bed0ad2303c0e581928657010c035806f17fe0b3c030809505522f445fe42f18096116c22087350172093c0b781170226005c06b806f00d6018401281d101822ed45d48bad08ea03dc44882cf0aca1c7428781fb176e066c87e82b58ad2064a060c1d1049e045c089801700de01ac0308043034603a440985a30dbe22443648c35059e314205cc4530e15012e127873502de045c089801701b60324037806b00c2202415a82f10656030438281d10966110422b804b185e312c5d782cf01ea068c40986df0d91012e06d80c90966115c22081d1022601ac030838900960fec35f80c301721b2436f867b19b22ee235fc0db019212cc22b806b0f462bcc1b986be8f47036c06484b3088201bc03580610e6e202a3c3c5350aa51c160358c0707f601ac41546bf81b6032425984550d5d0306089806b00c21e1c1c483fb0d7e030c06080b907b21c740a487050ed61fbc41087a310573364609482180d6336462b47a380de01ac3d1880b99b230ea3f7c06b19b2318a3d1c0db01ae03240358025063e1eec0fc83270336068c0ce81910966115c5d147878226036c064806f00d601846178c0718960b3c0e880f50e3a07e40d1880b09650cae00b8735049e0ad4178880902de045c089806f00d60184195878708f20e3435f8c2f180e312c62c82cf03a203d483646bf822601bc035806100961e8c5ff8c03180a0b3c0ee83b5063e1b1437f906b0d7e205c1088c0120822ff23d1c04b022601bc035806103a21e8c6248c2b076a0c7c16b86ff0d8a1afc40b80e9042230f45d6904118311e8e0e8804b022604ac06d80d7019201bc035806101ea1e8c61682d10aca1c74280850f03f230e40d184b30aa616845d484631c9d1e8e07a81d100c20b3c6218ffe8f0f01ac63383fb19b23202195c0170e6a093c15a82f1101205bc08b811301b201bc0358061004e0cac6058c3318ce313c0e88389009603d416786c91fd21b7c35f88170422311460f87871e1e0a5c5fb8327033a401a3c3c2a1056e1fbc5d9432b86e60caa2b2c1d101ea1dda24cc2430bd50cae00b8735049e0ad4178880902de045c06d80c900d60cac259846d0d5215fc2bb910921fa2082195c4790226126406d80c900d612cc231878703a21e8c2b280f516020caa3d1c06f00d61abc57f82cf16011e1e0358afb0655159606d80c9096611e43bb85010aa61a64195449981b60324037806b0966118c357869915f62bfc5808af90aa6074407a82cf0a0241d2178c49905e2020c035870b08c6115c58386ae89330bc403f808300fa01ac5798ba31766159435742f180fe01f404080d901ae01ac012802705e22e8c5d58337052e0d540c842f180fe020c064806b003206d4843845717ed0ad6127801700d60bc415a807d00fe2f1c0da8bf907ee2fca15ac2f1002e093c415806b10122efc167873502de322407a81d1022e044c030871d0d92126463482b50712012c40b44998e6a05bc1278c8900d6202400b8bbf01ea074444881fc856b01ac0308c69188e0e2402586bf0422308415a849885e3005c127882b00d620245df82cf0e6a05bc64480f503a2045c08980610f0e19b41788c690712012c3d1871d0d9207e440b86bf0336068c6238211178e219c61047a380d6009c0408c470e4b42641c246c98dfe210c81e42f1802e093c415806b10122efc39a816f1912045c08983f711220b3c07a81d100d6018401381fd0e421c9438e8ff10d92020403f83b505e231045f98c5905423c3a3c3c017049e20ac0358809177e0b3c39a816f191203d45e581d1022e044c03088a5178e1e1c1fb889103fa1c740408c4120822fea3c3c82b059e05bc64480f5179605bc64481d10226018431f863d0b7e1e1c0fc87a30e391e1e0358b0901ae032401280190336067405580ad0bd62fe43c3857703251ce608987770f06140437a8738914b005c127882b00d620245df82cf0e6a05bc64480f503a2045c089806100fa068c0fc871d8e42)) (q (ReplayFast.packedGroup 6 0xd0c1a4834d1f590fa610e8260871310dc1ef432b8d22183a178cfe100e90ae608080b0852f122c172864f0cd5096610a90ae84af13342cb852c849f165c770424780b6050210cc78119aa37d210bc40306b907ee316861b14b506b60d687f083770d1c1588f98836306b464387e1191506b679d8d4a82f718bc3168a5682f32a7c1d88a7a828f03ec39841178562178c10f8246822b131c2b640ed871e3daa06dc603218503661128fa480c339a4136882280970a4c16040498d121a3c11482db04bd006602c80aa802f01bc0368117002e012c00c8049080e0ff420184091b72374c6ef8de3096a09b46e2404980da01ac0958be907f22f840d681b111510066036806b0096005c0248061003205bc5eb401981b60324014801907fa07ec06c84b301da2f141e340d987fa100c0bc806d01b201b40b7845f1b3103660b78d9e80c301240258017022e036401e83fd080610240fd814703761abc22081fb00da01bc03085772212045422f84551b6237546568d8f1b9e096403e8479094a36fa08ac57b088201bc03680ed1b6e37846588d9308b21ccc03e867b022a37740bd8daa8377051c0bc851108c603b20bcc3fd03f61aba0a3c409080601b406d80c900de00a400c84b301da36dc6f083c90bc6086206cc1f50092012c00b81170256036c064806d00d600a400c81471742068c06c84b301da2f9c1e3889909de072a06cc117009601b403581471742068c021807d00de2f6c57b81f50092005c09580d900c2009c220867b0dba1ba43b781b511322f9c0dd845f0aee11545f0910917ca0e241fd8bd508f210ac5f58115039e20140bc864104b22054193829e837701ac0368af70d5d06d62bf81ca828f01ac025806d15ee012400b814701da1444357414780d601b457b80db019242b425940498096005c036806b00920e8c1fe83fb177633645f5404982de01b4035804b002e045c06d80d9019201bc0308027042e2f6c5eb814717c201245f384b30df211042298ba117ca010c0d18479071a19ec36e86e90ede10a421585550c82303c5ea8115039e20140bc82d3064e0a7c5ee404980d6012c036806f17b6005c08b847521ee224407b8bd117b20124108881917be0b3c1278ba1036a06ec5ea8355033a2092127c891022e068c15488351131085e036806f0806102410b80ed1bc236dc5e8821984d236aa10bc409042e01b4204807100de08646dd826904da36b415d8800843301b4037825917a2086413482731b5d0866037806d1b4209b46d2421780da01bc6d88dd504b209b46df41fb80da175c59841bb828e0324036806b00c200640da80af01562f5422d81bb022a2f945eb838d039e3f920a3c0d900da01ac013808100fa01fc5ee8ba117aa0ae419b829681db01b45dd83fd0806374206bc68b0a6903061fb8c848173130426f404b8e6a045c089801700de01ac014801902de093c02585d70172035c0a3807d011a010c07681fb018213bc59e83c70e664424220857f21fa22640498bff18162ff40bdc6dd071a41f2060c117002e1cd40b7824f0172012c06b814703f603b4046807d08ea124c2eb806b0dd608642a8817b0182300c10b81df06550866014801908d60f1a10bc117002e1cd4127804b0172035c2a8880d042d07ee200806f00d6018487a8c3b1902111435f4147802e045c39a824f009602e406b84750926175c0b7806f00d6051c10c8bff18662ea444880830a2207ec3758c2a83f701ac037816f17fe0744089802504ae05243bb8ff105a21dfc3908c2d03f6066c0ce905917dd095e035806f02de2ffc2878c3904ae0b443588c2c84af074408980610e3a07f20a3c017022e1cd4127804b0172035c23a816f022600a400c81470a0215441e3844104ae074407b88910292233c38387950d6a12a212bc4750bae044c0358c0b174a020c28886eb180603e416782570eed051e00b81170e6a093c02580b901ae11d42eb816f022601ac0a38c0b174a020c28882170dce128c0ef850f0eee0b3c3758c02842f1cd4025816f049e045c00b80b901ae43d42a984e7080214dc45388cf07ba144c28686a7084623020bdc0290032110424d849d0792229c464863307ba23020a3c117002e1cd4127804b0172035c01480191122229c1ee88c1028e110424e8ead0791051e08b80170e6a093c02580b901ae2244467881100c2051c1288856828f03dc0e884750d6a1b3206bc5d702de01ac0148019028e0f2c1e484ef0aa211040bd821707d231ec60680d701ea0bc206bc11300d60bc40e8838d08f2020c06d80d700d6018416785650d92143c3c285a319090fa60b78147005200641e5855102f6085c1e484410226036c06b806b00c21be45d98ba5010611e41c6911103a22eb407a82cf0aca1b84364421780de01ac61a86f9175105ee00c8029079211041e584d9022601bc035804302f6085c5ff417b811a006401483c90882036c064806b00c21afc6068c0b097211e41c6817b0cea300c83586c504af077c0ee910b182105ee16786751805051e0b7811300de01ac0308029003205ec03e804307d231ec61a8c0d08f20e340e881a301d21afc22083c709b204d439c86f50dfa1aec12b814687d305ec1d1816f0e1611041de9111008614dc089806f00d60fa45ff8c3303a203a437143e980860234089806b00c21afc6018c0b20d6) (q (ReplayFast.packedGroup 6 0x36961828a5d12fe0eac26f87a10e9e33da4e8c4c113fa27346d98dbe8ffb1ae435b895f14fa274453f83050cae29ec35185bd0d961d1467b461d90ea336c6b0861d12ee263c5628a7715c2109c4f8830510ce160c2ac87b1046a43ca30ec6b50ffa29144f28ac312d61524182869f0cae2b0430e887d8d4e1fdc7e88cf68ffb1ad46b0834f098236946e783050d3e1ff43998549112221f443c886706d2371241ac59d1f611ff626086b51ba6109c3fe83a30756293c6e38c810b7a292a3fec34f017220d43d0879f02ea1d3c3fe8dab062a1a9c11886110bcd374e35a8a4d15be0eac32b80b915b21e7c30e87fd0d4d373e260884313da272421383ab1b93137c3cb87ad1b3d369653a8a731452273c2a483050d3e195c538861d0b7a387243accdb1ac20d3c43a88cb1992369435b88a313b62a345518a6506d20c1432b8a9f0d4616f46e384c3150e06be4338d4b0922167c0d78fb09b8f109c3ea87b11b3d36966b088cb10ea0d3c44e8a9713aa28c4182869f06d2195c548861d1b4a1fdc353873310ce371624882090b3e3ec26d2cfd11b4a0c526e0c4c1084e15143cec3ab09361e726dfc3ab0936109c3cec4df08961e2c3ce4dbd8982156a6ddc01f006a0f1a6dcc6970b7e1a52364c5970d91275e34f869b13ad36de17782aa9b6727c42a289cc9b630c1434f83209b571a442e28cc29b4b08d44b0498f958a130454b471d8e3a26644da854513451c766d2871d0a96263a6d2c9930a922682421c9d50a922722399cdab0e66210c6d24dad9af60d026d5cdb11b5a36aa6d8ca81152e150c5184dad8a7a152451d4dab94a214ec55a4da5950e14fc51c49918a822642675c867092216840688cea9b431ad44d94d9f9b321562681c4271a05367616c80ff0601366e1a18345011235ea6ccc58310cd364e04380890689363e2488f7a9afb033c2d04d7b861e0c4401b4d758b8a08ba6b9c3450112352a6b8c3570d652c1e583846c9adb0b6414c4ceb83da33aa6b3c4c313b935861a78d558afa33226a5c3691f6a0b941a24d218d3a1a7c4ee4d1d89221682686c0e10b411b161a086c50d29342e1de8d09872210e2683c697061e171434a4d0389363d0267fc20b0709313e09e8c4e99ef08d418a4cf38c1e33c624783ec99d703740f98fb499b71a5c7af4cd98446090a1cfc39f0bc933561c8843c999f1e943d84c859e563cdc1fe8c84948315042a58a4099870d1c1a182e3053132f634c857b1d4132c620b8411080a3c7a656c691068132262a18aac98f71d243e1831b18f61762640c5bf0c66179263dc3a3025613f2631cbf1063931862ba84c718bb017c02d84fc901b203414c4c57891610ea62ac30521d1217673a885d0f99313e10481ca901b17144064c4980be0f2a623c3b11d11311613f82c69887122c21f4c4180620a6261dc23d187318541828d28985b143c6544c29a14a139260fc01f04b9304611a8bf88fe316f435187f10c85303e18286a30d95261634d8984981717b42f383c11bf521d600b8874980b223c18e4c0385be19e2600c5490a8e245a5ffc69306912ff602b80b297f30c1418a4bf3873a42ea5f7c53d0a8e2ab224cc035004212625f6c08f089d2fa611e808f05592f9e182831a89330e7c1c8849897cb0f1c2f54bdd80ae02b25ebc32120aa221a5eac7cd0f9e1d3c3cf831b0d0a138a5e8c9a317971adc4d04bc9891610e25e3c5bf0c66179a5e1c47f087120160988804977f1e7c7154bbd8936112a5ddc3b11f3d2ede1cb848708712e9629e892c974714f45584ba186a2367238bc7171dfd2cf62bd845308fe13dc26484c7087d2cce067843e960f10fc23f846e95f3022c27b84f9072241e21e7c3cf20712bce3ef87c31ce928be2a585431561235600b8882919f3ef419848cb9176232635c86b5152d22ee54a86b7154922a60108248914f133c01b48a58402038a44cc5470a922932448c5470a92293a446c1e9023e064a444c7f71fa21e6418b868509c1219e1b486b290ab151427048438a82152c51741b1806e0c442688694835b06b40d84835898234047dd84de90570dc435948258b722b62411c1e1070920861648819843e205240bc2f905912056172829e9027355c408cfc72041203e3ea87df0c91203610f85ea901715dc7c84809860a1f52402c74f110d200e1e08801848217aa3f9c94502622a923f8c7d50fbd1fbe02f82c88fc3154c0b947a38aa63dd40b947858c3a2b423c0c6b515bd1dfe2a2854712391dd62a2854714ad1ce62a2854714b91cde7f382c88e6b2f0c27247338a8a151c29c8a428e63151c29c89a68e3b15142a389988c27184c694400785a2001a005c1d90015002607980088e17434c860470583da3f8a37cc0f31005108e3488422842f124c10b46f588122352376d103218d1ba60ed90be8dcf15dc6fe46e38d323a6a16ec2dd20a512ae07b84aa8dc301a43f9411780be045a15ac1ed056919ee021867a8d9b040484346c98af238120aac0fd02a901e608280788c030d2c7cb40498c02012224bc1ed092d1b163268fac8d7f01fc0408d568d77124417280e28c5f18bc60f826d1cfd18be1338269189d175e35b88ca8b470cf41c24513847a0ab2288c21d1fd912d62dd84a489531f0c252c23b1b79128e30c8854893b0b6c131442b8062007412444298dda000c00887628847) (ReplayFast.packedGroup 6 0x21c04483469cef337473f82a51ced3a1e3aa81c89c97022c7254e8183e60d0a73ec4cd0d2939ee24c843e9cdb126421c4e6985060cb26b9c0cb1ae5398602f85e49cb3187c5254dbf8d2208846df4e5383d61d52726c283102533460188cd091372aac44d8aba9c970e4401b4a03891610da500ca01140615245044a018a8e2802721c43d0b860e442f54be5803e00d45f24e3f84aa2a4271cc113029138de17d82c8851711ec1454d679ace279271ac2fb05820e144e2c2e3053d26ee4dd894c873b0e7421b48a780da07bc09188a702a5210e421854b138938ce765830d0a5938be24683ee9c5b44a46454e2b8a1e3092714c283055937ee6288eef07fa3bda6e8c3fb18e9373618685709b67060c2b649c5938a27242a389cc9b3308d413d4a018a9628026afc235204126ee4c582831375255e4ac854712ad352e02c90a29a43256c4bb854512c930fe2668c3e9a27120c2594ceb8cf212142594c559b66276a214c3130d29047603484288237046c08e8694914b081c4524c3f8af215aa5f0c307060a26fa579c21500151bee04e82c480531bec0148aa98d2e3d9a014c2930b821944245808b0d2e10dc014829306aa29a41b283450302038c17982c5036e1aba1b2c3651a252a9e12a827c95131ad47aa4a6986aa027417c82c4931f396c18a48c39ba22f842018dcc9183061c2b848b592fa08f44dc48af871e0fc244fc5bb0c85226e2138a6890c31fdc353485d898212fc554484b8762212a28bc27f0a2d215e1a7837103020d0a425c3af145921262618ecc908b13042618a86907b0dbc1728340906342447ac48258b7a1912404c68519ed1ff62a08a828f030c146fd476f9abe0c52364c6b7137512a632190910ab904ce0998fc919d50ea61048384835f0edc27e414585da0aaa099c1af069e04cc0a283a915a62a3c4d6883502ea061c55f89e909820da434f83050d6a2b5432b8ad10b7a1f543d8883087531adc0a2c133035e0d3c56b8a9b15d226dc41a8175030e2b2426081450f621ae4575865715ce27dc2de86a3101105166cc8dbc82670d3c09986c9075212a40a2883506d2219c04381750302160c2ce878112e625244b5894f0b76130434f876e8f031ff44618e170f011ff62dd87fd1c2e195c42288af10ae230411e84c10d3e0c1430a8f851e011ff635a8ac31db226cc4f784c10edf0c147dc47318d3e31520a2c13307520d3c44d889d028912a609986c907520d3c4bb8ac5131e20d443381750b0626d42ad823d0ffa27c21d4c6b702660ea41b48731129a25fc2dd8841107a1b244b6834f106a219c0ba81810b0616746de8e170f6212a44c04731875204cc1b4873109820d3c41a8867010e05d40c085830b3a156c3d887490d721dbc11e8315060a218470b89fe8edf212c70b89bc8e631b2445c88b5069e20d443381810b3a385c36ec6b9159d173e3b786dc87531adc1d4451795e637d21d4c133069e228c44f8145906a0da443381810b3a385c4654133869e20d40c381330752051469085171562259c4d289dd154e16ec11e8305098243a228bc133028a348435a83a90a7a12fc28b873113da2b7c2e7865710491cc609983a9028a1ad428b84bf0a7a34842dd85cf13de195c4f5861510ba0ebc4e445cf860a1b2c61f85cf0fea0c542e886a68a2f12fc29e89b11366195c4d7861510ba0ebc4c94145869e20d40c3813315c225dc55a898f13e216ec352814513690ea61a78835030e04cc5498a9712c22a0454489d50b76348426189a1028b08f462a4133869e20d40c3817503361adc35c814502660ea45558abb12d2278c55e84c10b7608f4182865715721a8c87443a9869e20d40c38175075225fc56689fd047a1ff481b43a9897e14e42dd83a90b0a40dc6a587b1075e37f44e643a9897e25b44f38acf0d4a0c1432b86cb15961f1425141458d6e2a1c5518a8d13b616ec26190370f6237f45e84133934e26ac42688491376261c39884bf0b0a40dc2dd86a51a96145c3d883a9076605143cd87d502663bfa70dd09709c535866b087448fd31a9418287e89c2f197c17b8e1399fe038a675c34f106a061c6754d5f911e40e228bc5170ab5112e6af844a9bf71a942618dfa814b02940da4e0582ce07226fec3050d4a1f526fdcfb71ea137d62dd86449bdf2fe444788b09bc708f46954de18b7a377e35182550be9377624886b2999f05640ae81c68a2f333c28b4ddb891216826ecd0910c85374e01a84d69a97352c6de4dcf884e112a6e4c0b707e919be177866e8ffb0c143fe4dc7860a130485a4dc5869e43326dfc5e500be090a6d5c6a11b4b12fc61f4d7381be12ca6b6c489087535ae26786949ac31eb42ad4d4b8f621e6c05c49d18b0635c243ac16f1ad506be37d81ae906b0da46b946fb8af20d3c664430d891210e2099c30d0df604ca3fed0f30f611e7632c82f68c3b087c6b645e98b7e17a20d7ccdb1ac206bc38e8bd10f3a1adc4ce861d13311e764cd8993135226c41d584c1084e372230ec9ab137613046df41af99b60d3c43a861d0d6e1ae43ce8a4713ce2b3445a8a6d11722b3c2a283ab060a0da4664865715961a8c2de8c3f097e06bc555479d8d721adc6b0834f09821ff44e8879d0e661514441888514be352c43383690412060441a479d860a130435c86b71b4a109c3ce8a5f0cae296c35185bd1b8d)))) (q (q (ReplayFast.packedGroup 6 0x1a0e34183148b5b14dc095804302e608043bf8b2b0d3216b42d888cb16a219c45a74b2b80da050c35586990d16227454b8a81134243ac0a8852d13aa0c1434f874706460d5c1c2849105ee232a3bfc5370256010c0b9814304021a643bf8b2b152e268487589d50d3e0c143a38d7106451d1e3a387528fb31b443ec4b2b8d2e16c45a88b118c7e2a0e32b863a933f1a64399477f8a6e04ac02181730d3214ac54386b715011bde07780748087010c09586a90d561c3c0e581bf8d321c74098877f127a152486d4043840214dc35486970d321a2c02186f7037e2d440af85310e1e18fc31d8b110c0e2d144cf84950cee2d245a7846f08161124512499f84ce2d1a0dfc04302be43ac2d786f7040214dc345852f0e1e04d458e8b97166e03a40838d13022611040df46f78d2e1a64541823b133d04d634b863b0d321ccc29b868b0c0614c2021d0e121de057c59581131e761bfc37b870f1626010c0d18134a1df1a5c0288249043e0914355870f212a0b12870c5370d2e1a643458b4302be09140288249043e438435580790e1e0b12876c6770c7d43ae34b8699151e08ec4d050e980be0924871c0350795384e79b8e12a1c314c439950dd882610645c250db946204c448b50d781420b2271cc46116fd21de0ee8e388cb3005c32c8876a16324f40988a969c931e7432c868b1c92038a601c6990e3a1a5c690823d0eeb2a6c3ba8ad6914b15244524a3394921dd45194a3d8d521a5c34486990112006c01780850116031c06a90b10ca20f2c58384b2914b152c54748838d2e1a6484f48278d7229423cec68b03ce078c29743eb8d1a1aac1f546598d1601b4038853087d739fc413420184020fac34b8659156e18643118ab90cae2af232cc6970a92189c51e43eb8d32435c54342018a6e437430890db0c32189c31486230256220c4cc888514b6297c098891d07d6080432c865b8cb63c4a32ccc030cb222921f5c6a90d56072c387817302a20fac3ce867887d7040487083eb0cb6038a870c6890d1614b430784830cb6332a86ed0db0d2e43742a4854515ad437634b8a5721b6151c34b8a48a1b71a5c34c90db153618c451950db8d32189c3148a38a1af1a5c34c8627150512a621384a8a1a7430c29a50c7860e43061418330a05340a46cc50bf83ce219a85dc33f092e1b1285ac3050d46095467b85f521671ef43a250af813a0b220dec69906aa06f26f7c23b1bdd42b628f8f86a15730842038e8ea14b01540594ef1881e3bc2758c57b077a13da51ac49114693a162cf86b29d0307b4740439d899a0e726d3c25506160c82613ce851b4e309a742ceb104da09a47424eb19ce209cc75850a380c6428a606c0f101ea03e460650a380ca01a45f150918d32421e2ba86ae9d0f1ab4162404d809a3a1a83ec05d09ed21962618864856b0a4c1a283410d22049415a8650852f19cc14b50798afa13f283ac08905ca3c4a836c6ab0d52071a65ac1a3033a32d282dc2e71fd937b66ee866a9a8f12041f94ccd85021aca2e9c3ad0ba532ee65d81a1033a333265dccbb034637b2697cd2f1941349e6938c969a6b329c69a819f1a8d34e6696819f1a7d34be6a0819f1a5d349e693819f1a712b96572905aa0d708d411b89b695cb187c313862d15c941860288cd8a0b7416c575861b15cd416e30c862315dd414e3148aeaa0a3236c420823d109d332e66580e2a09309b4676503d8452097a81ac353039121f62a1869d0c6221f2805c48920150896112860504bd40ce2c68111205f15540c9502b845a3e9a6c6c1d31b19404e01d80749a13048c0a9447f88fe34227e7c05f006e0eec7e7500f806a00cc1898394a01b07448338ff4a01301442f28248a00f242c12a8936a00b08941708fec9f8f121c1cb83f49a1f0ffc68746c3864a3f1c03286c29fd30ba41314fe38262221a7f0c575049d3f3e02f824a9f8f0c8419281dd02913ef6349852e9f770d2c1a2838503c23c4a7dcc05f1c953ed62cb8c3e9c932cfc240852c852b0a5414681329c8b08a41304e0f8c0e3dba705c479071a0f8a0a6c1df0299362e7058d8b0a1e383a6cace491c8a143c6ca4f978bf63e5c19241158aea04527d8c2550bf11df63cc877c9f533ea48124fad910e3ea684b8efe9f4b08ec3b74f998476184a7cbc50d0d953e360bb90369f0b0ff47964f818afa3ea243cc6b710f13dae26685970a693d2e3e3872b1e0237d47a3c23104fe0b027a2c4210bd521e600b88789e831834130400988ea0022145c583051523062bc88c080970d340254ed78aea3b5a78cc0671e31238603288e0837f010c0df4f3b83a238e23f6c40f008201d23b1c00908063e2c3f68015000a1d8a79bc2f905e6038a795c369070a0be441a4f1782624092789c10b203d3c26172883d068a04940c94dc38cba370a51ac2df20a10a061b682809133226451a854b15253be616482c705e60a7a40bc09d102d3bde042808b08d937463768c6b1ba2322a779c5311c5e14ba743c0fb015d31562e183bb0bc9081e06582071d0d001e07580069087210c62a44cb898e132c3aa4eed8b8a08fc2f34edd8ca6196c14f4ed38afe3322767c1e503852f962e28be48743133c1d04e999d32322c1348ed49d9b268405c89a89d930a0c1554ec78506357c75ed00d0c893ab63a787ff0d4d08e611c90209d130eec26484fc9cff) (ReplayFast.packedGroup 6 0x325413b82731956326c06586050b0e0994869c351058d432e03f8ff8a0ff2e7c06e827720e7144464a4fbf85620c02616cc8f043a325401680271f7e18347fe8c2d19413efe280803507e23efc650506583de054a824c2db20e6097a2d6c0f30b5940460068ff4a017040c1f046f185d6036c247802f01c5003e0ee8065063e003c7ff9011202e004c12d400f801a003c3784ffd8c0a32ac06780cb019a031c7fe8b9f1c4238127fec60504ee32aa7dfc50f0f213e4e0868ca508e611d423b8ca3194232a41cb852b19e13b267fb8c949ccf181c79883ee9c4301ac08280e285ab020416a8ffe9bb30b3c1698c9b20ca3262687c47d0f211e4e1368c9682c3382407b806908e6020c0b08c9b044a38846ec8ffe8f231ac4654416180d604140b08ca90f22074c0e78c9d1922021c2c54791892a40c428280f708e616bc6878d690f25058624a903101ee11cc2d484a70f223ff40b04e219ffa382c0b88ca70a12057c647422585960b341678c99044a325a704c3ff0a0b05c465341619c16143c2828c8f02c2329a702c275193530b62c58c2c983f307c7ba447f88a611fa6ffc273192937966bf8dd983aa074c6548db38d6232726bfc15d192535760108f6c9a7b38848114d3b86aa02740e54d379a6e31ac2018f289a6f0fdc1fe8c829a6b13148694d2f8a361a52692c52504512eb61a68bac99f715e46d94ce38afe119a665cccb1afe111c6524ccb8892110c651499f801214044cf414b83a214240a54cc78a021cca662c02107dd050602e8140985702145d382c6984f053c29a4c1984ca42341634bb980b2220a00ac77711c200541f14bad9f2607ac1a04ba9977230645d6826f17513066138827919c52ee667d904917711c2e38590d518252f4e0b8804491a7432c4698bd304da357260ac1250321234e469826f178101166138c2b008a30546138c2b008a3062615cc2704ea09dc1358c2a982b09bc60a4cb782ee3efa440c40307ee31ba41dc40d1e6920d622c85612015008e011888b0c2220d440d801b005a20ec42748538b7a382241ac02310a6194c40d888b010e18b61a588348047008c65b862d110132de3188022991b12fc29e84e0982f022c0448087068a0d2435686930ae121b6141808b010a0224043808f19de32dc213817710d9086610c8d34975715ec1de8ef6974f006c016824890a734ec011c853004515662138dd90ab1234e13882791aa121fe042802b0036021c7028140909f0d2c73f4023804600bc00d802d00563e2240fc08f08a11cf62de84c3181d0d76308840906b9183e042808905890cae40f8d24854733146f281a11a6d0116138827904ee399a011c0d501a6034401180c70112021c3088ba710fe011443881331f26222c665832b0c1d011646982a311160112151c2a3174e239c13b827910823b2439e87492042213a43fc2a304e2034c016887f10a6097a3b2cd5f0eca3b225d3c87711b6186431188e30ca623ba43fc82f10fe02140438ce71bfe067c0d0911c90ff0a8c20488849067068466342a3854621fc308883300360224016808720fe206c1ba83471077090c34885e69067206c1b490688c1f34f447742a382fa0a8a153cc8d1a5d0a8e153881b054602140448c168547006c0168243054620ec31088328647050c19142a790fe034c01686110c1d0a8e042808917560a9c5d382a317590a9e15282a71831183e2df860e982f0d3416245d1992a174464f417d818e05f243fcc1710fe221430b88daa0ff206c836c089010e30f2834c089010e41fa61ec34b06891b8637090690dd1305e46d86570c4623ba5d5cbab182e0aa461e460f9fda183a46bc4cd0ae521fe46b862910fd392601a80330625384e26184271bfa1f7c3214d4b8afa0d4c66444218af60ef42108e22969f0d547094b45806e063c6cd45a3869a168c1624a3d80660a4c18883df1f26122c0c7843690ef022404583de90030f0c400479d85260d34025877f858e03fc05643178b8a08fc7114309867e1a52096c309025a0c5a382c6970efd196e303863a82172c340858b968cb31a5c01e45ad8b5207540fe44dd8d7226d2100c40316b507fe34c8552826b1adc4c1410b88062e4a01ec6730c7d005e34686ab1cfe206a004c1ff0012080429b86990d161ccc298816d09ba2c3401e8201001207fc29b8659002e2cdc0858b9701e601d436986fd10ee0dec5c0410b966e14dc34586990e6614bc0858a3d1c92162c1748b8116de0c7c421401783fe002410085370d321a2c00b87330f3a14c4297848d02da04d4586841908262e5c5c5810b147a12e432d8f70826b07fc09a459596ba19dc5ab44dd8d2e0fae301863a83ff057400441bf8d2e18fa021c9ad046e2522004c0090d321c72004c5ad09ba04ac02186a90d5604c40df81cb07d6002478180a30d2e07fc5ac8b03057a09245b9821d04da2d9a0ffc6970d320f12004c6970d32091457e8b4316b203bc6a5805916ba427c2d78b5b03fe1c8c00443eb8a6e05cc8368f1b03d2047c35586a903960fac03686970e0a0e145a786a90d1a1aac3458f3705660d043aa85950ad6121c296470584623c6c0f4806d0a6e1a2c1bc87050a5a436c2478b44a1b71a5c5a7cb2b0a8e300a5a2c6ab102e3fcc1604b2b847608d44b747059e36047c38241bf837e16b23c6c4510f1a176a3bfc2bd0489)) (q (ReplayFast.packedGroup 6 0x11f4650820f21850b2e012802b0006039407980e3090a3292129c641193202f614f90c5053102ee05e866101760b2c018825e842300c47f640bd81760b2c01880bd04bd06ee2018e09173d02f633380bb0596009401580310006038c05e829f19320b3464d825f1ffa03667ed8c94817b00ac1658025017600cc00e8031161e35ec05e80bf84be182c34a40bd806600ac012801d1af60c9c05d82cb022200c409184d5024e323c21f8c911946097c2f7860d194202f43708790817b431406c834881770b2c019801d004a00ac0018c9705ae0b3c1698c9d1936326405d8e21173e02f46bd833d066602fc0dd8269192902fe64b82d7193a1e4464b82d31932193c651864105ae327405e833d19220c9c1678c9b005602ec01282dd19260e6465280c3017e044401985a90aae1ba438987090eda10b42c6838d0a0233c465040bd992e0b3c64d800300560b2c05d82d7193a009407182d3193200c417c8fa68177325c2458ca3091e32841c68491195200941cc8ca505a632641678c9b05ae327406180bf017a02ec16581110062198c14c829f05620c9c19e8c95192208442ab86e90e1a1c4c360876d007e163c5cf85a904a50e6600184851bb10e563268694870f122c325907086c3326c174827919561814178d08b1bfd01260798b0f0fda327c1ca80750806106c20c8ca11956329c02486071a5e0fc2135c60d1941085664e81dd191e074c6bf4079891e000c16f8e21003601e20fec08308ee03cc247816d192601ac00185071e32327417581fd1936041471086f1004632aa0fec50700ce020c0ea84770b5e03cc00182cf0d7a1bcc612877703361db48198c9083c70b7c80f406981e60df464981d51fbe16b2005c5ef0016325c16d830106a23062005c5ef08ea03cc034800309220b7c33586b10c8232740f0906301c632640438215001632420f0c2d700da323c0ee831f06c21d9c3b48ff120221bba0a8d05f0122325a0a5c8e107c505260a48021029632ac7b680f5804201e464d822502da324c07a83971946020c1c78c9f0066000c6528469199611cc0b88ca70b5e102c25388730f1e1e0c0e88c8f0a56054a0a5c149072e0e3c64f814b08d2332c0b88ca5081a05b46498ca70b5e28a20a5cd5d029338bc0a4860d192d05267178091018b180c655409184d609bc64a90951935000e0488b9f0006052c65280cb02e2329c1f0840b193d0246001814b194a024465080df081e106c64f83871955003e06d8caa8007052c652800308e6328c23b8ca90122328400790ad194d003e83f8c97029632940018477195207cc64e81f1191e0c7c0f38c9303da3e3c07985af2019000e0a58ca5039a0784649800f193a07bc0f581f3191e3e3c65485a90006329c28381490e0e1e543d584ab0d6a153a001c00302e22e7a007c14b194a03cc0a8800f03c2324c83f8c9700ce073416b86ef0e46031464781f1195216a40fe40c5a0fe325c033814b194a03cc00781cd05ae3ffc80b831f04b6004c7fc400f829632940798091194241fc64b80df010601fc05d8ca319220e5c0f481eb191e3274007850107d9000e0a58ca501e641fc64b80c500fe000c0068c9103d207ac6478c9d05e20ed2062d07f192e03141388caa818b0784649814b194a03cc0488ca120fe325c06f86031ede327c0f182d705a60b3c64e8c99193607cc14b8ca90fda332c2d480c483c7037c0488ca10c063dbc64f814b194a03cc83f8c9700ce07347ff86d70fd907860a58ca501e641fc64b81cd03c607840f286c7191d03ce07980f721d5094e0b68c9282a317bc1298b9f02da324c0488ca10296329483f8c9701be0fbc1f98ecb071e0e642808ca308d2020c8188151191e3c6464e81eb03e632442b98ca90aae289a129c5ef0122328406f825307de0e3c37e8c9e84a741fc1298c968dfb052c652907f192e019c0e687ed0da6095437e878300fe00346488ff503d2323a048c091191e0d8e0f781f10d6502460a58ca508ea41fc64b81cd06c6324c07b80910a1e32a40f981ed0d8f32746488f8f05ae0c7c8654091829632941b18c9308ea03dc3b18b9f012214121b1c14b194a11d483f8c9702da07840f381e5173e32446548c9d01e6143c3fc40918296329423a907f192e14240488c9302da07840f28b9f1922327407987f88123052c65281cd01ee16bc8338090829741fc64b80cb21fa2e7c1b18cab04d63b22048d07f192e052c04890f486c743f45cf816d192641fc64b86c719360b3c07a83628d8f037c06586c686c741fc64b836319524404881807f001a32440f481eb191e3274882831f0e510d8e1b181f1191d0d8e0f68c9103e6327483f8c97063e0d8c394c7291dd1440623e910119413ba683f8c9721fa2e7c7748c950422096c13385ef193619dc31e5103a1fa2e7c83f8c9700ce07343778f8b02be323c8818ca903e607b464e83631921440e87e8b9f02da324c83f8c97220a3e3c0f58c9d22063c62882d0fd173e07340a491038a0e1412880c47b19460e5c06d50fda0fe325c87e8cab01be032c13686c7193543f683f90f984e2325a87bc22d053d43d618f8c9ca1e703d407890eb992605b45cf4091839a07bc0f581f3191e3e3c0488ca8a0ff03747f6801f01963dd483f50e183da1aca86ac2751d9141fe06e8b9f20fe422c86a507fa0fe436e3028caaa1ab) (q (ReplayFast.packedGroup 6 0x445cf806b00de43e2035c02300060b7c03580e280f300445cf827104ee325c8468c9480d7000c011811f194a00445cf848b1946123c65090570ef61b6c20d80f300d6325c03a8011173e00fc06c406b802209c45cf401586fa324a008c0150bde004403c806b193501e603c8011802232ac0668105193603d464b827520e503d60088cab019e03340118348802b0044655802301ea325c00a80cd019e0d2200ac0151942004465580f5192e17cc035826f193501ae00a8ca1002232ac011816d192601ac001811f05be052c65280e3194603cc23a840109220e3465483e503aa16a46b4877881eb0ba4130908b003e32547ba80111956041470240919eea3cc46624015802232ac00a80cf0902121c6528ca301ea326c048909507c2327c23490310bd217442068a2a812300540088cab01223cc464b40f5802a033c03cc01121aa32aa00ac0111956008c0358025002a326c1378275192e3254028821d006e0e3c1cd9008802b00446558023000604140a84011829a32940af8c8f0022328430180db1d9600d407a8ca31e8232a464b81fd0a09004603c8c9b044a057c647814d194a05b464980f30a0a11d40e883ff0a120524008801482930ffc0a4407982fa0534652816d1926000c03c814b19420584651414d8c2201920a5c48b05be38820a4c1d10a12052a088c48d161e04441fa8d2504c1044601a8260818b00fc37b8c9304e6042464d40bf8b8217aa032c0bf020e2e7c062806481c30e3c06d40c985d2181475340c5821a02fe6558671017b121425c40bb973e02f405d8c9b0cea01c46508479194601bc64b80c908e22c3c1348c9505761abc22a84b6817b02f4001806705be41ba05ec025005a006c017808b0046328c65584791942180c7c440bb80de1e4a033cb9f00cb326c1368361192d00965878033018a32840328c91024a049c012847108fa11e46548ca30ad20ccc21f402581c232a403390f3004a0b7c64d406780ce323c0708ca9029202ec64e80e10f2102ee0338c8f017e325c05d8111063e053405e8ff8829b053404082e51931053603381c5191d02fe17480be829307746d940bf80ca3244093812500622c3c05f4025804a00ac00180e501e6038c2418ca481c303840a48c9681c3038464d8067191e077c0628ca10a1e02ec08882df05961ddc05ec065192200cc01880810106326405e8ca281c3019c64781df018a328428780bb022243cc1368b9f02da324c3bb80310102020c64c8ca301c2193c40a40e180ca32440628ca100ce323c0888327067a327418f814d21121eea05ec48b0c9e0a7c0c7843e80cb02f40a48c9700ce323c0eb807f018a328405d8111004a00ac00182df05960194071810d194a11d47158ff903b632a2032c067191e075c03f80c51942019405d84710916124424286f3194632a4652877b02fd02f60338c8f03ae01fc0628ca100ca02ec64d90f301c21bcc3bd80bd091612442428ca3195232940bfc38d0a1e06ec1f140bd993643cc0338c8f03ae02ec03f806501c21bcc3b68149192e02f418f8c9d0d6232a40628ca100ce323c28781d700662c3c2c985910aaa155c651843706f60dcc64986af0b52115465240e180ce323c0a48c97017a0c7c64e80c51a1e328205ecc9b017a43cc0a48c9703c6031465080250056000c238847501c632940838398817b43cc0a48c9700ce323c0eb80c51942044401980e105d60b9464e8c99063e0ca405e81e302fe11e42aa8ca30cca10fa107d0571945078e0338c8f00fe075c0e2c11101763fe20a4c2e9042103160f18c9702922e7c06281c483c705245cf81c50062181c12e8cab04f2326a0a4c067006600740a48f75019e0fb426881710a5d031613880c483b70c7c6d941c580660fbc0338c8f01760444238848d090e12046548ca3194a077c04180f30eee00cc28083f0824709e4655411f821a078a05ec7110ed60c7c84d406780ce0b7c64d82e9192e09b41074067805607141088c97024604840198b0f069232ac03385ff1941019e019811f0242048c0e2802b004a000c0718b0f0422325c1a48cab0bfa0b7407280bd193a019c648807f01761a543588ca903b61bbc37987b90e12094c651864b070d094e0ed838d0aae10b4320866b0ce2163c2d38ca4838b02f464e8211192e019c08f8c9100fe02ec01580cf08e20b2c0e28491091632946548ca303b6155c37787b91fdd083e0af8b9e817b084464b8067023e324403f812101760444018835703b20b2c1078703017a11c4247849109161bcc6508ca919461c242ab86e9071a0ca4129842c817b084464b8123024200ac58780bd0bfa32ac1a4c00304de09c464d8e21173d02f601982cb023e324405d81d90422325c09081230056009400180e305ba083c3b4835700620d2405e8c9906520d7a1a4c067161e190434a864d06910e1e21f84390aee15b21a4caf319310b7658782dd195211f423d8ca119460fc41c3869485bb2c3c16e8ca108ea32941a4847919450d261a484af0caa0c3216ec52b07e1083e165811f192207641088c9700ce01fc0918121017600cc58786ef05ba32a41da847508e63284651852b041e3f1a1dac0330242048c08f8c9103b201fc05d8211192e019c16586ef00560094001847101c60b746548ca520de041c64d839984da2e7a1a4c66b0667192c34a42dd961e) (ReplayFast.packedGroup 6 0x1d2283c4cd0b2e093c36a852e8a0b425c18d44e5899a165c12786b30d2a07ac60a44d99ce6148436a8ee0897713342cb8fe103721b5429a8e730cc22eda255c68d0d2643da253c6b70d6a2aca252c12120c9121e0c7857088fb1ae453f406b8b0a126c0354479827204fc01b44778802220215ac34d056911d61a98cfe88e70d4c40b400783b2001a07ac68901e90b5e08682d685670acc6ce4471820a307a0d7c57b035d1156073901283d30bec84141b98aea372a08bc1b9022d06660f481988897040471c436f86de3c22216c3511df10fd61a88e3687cf166c41543e59f0e03b423543e3848a092410f8e8687a303f45bf406f8ad201ba1dac05b1f990e6e2b487dc80db01b469b840707fe0fe4634406d80da0e6c209840b18e50e6e78f841918c901b60368f2081eb1a4407a42e785ce098a1ccc5970aea095c5db8dca863f188418f43978d26219c2b38600871b0d2c79543878d46369a1b0cfe714d10d7e36489b083fb0bec0fe8e3686931cfc157433382ea15c218fc6a507ba3ec2178c5bf1c450bae2a48ffa80db01b479a42dd8262139216cc13103490b5e242910e85ab198c071859b19990b4e090831285870b24161834d10290b4651a8678859715ec27b42bb99a2091a05bce49016d0a5e3eb85f484d716e46ef425d8c36378212dc3070635096611d8c050949094e21388310c8508a618587ea844f165c112c4cd1c2108561e88530842308f43e38fd10d061752107c2f7001907f6822824483c70ec40f0c307131d00462e08015017e1b9c10f8057056e00420edc2811d0a370a0e2c6051fd106ee30a8d28831f06440cb81ed0ad505fe634844518cd05f605b83ec82c300c401a8dbb18160f2a0a8c059100d05362378577087e11a20a5c47b203105260e48055038d048e6d387d91bbd047e32288b3065904761a89090822f03f4088c055015903d605b83f081e708ec3138c6281b31944163848b208d0326149834d058d03161d88fa481870bec33c40bb9dca1cb203cc355038d01d611d8d2a80e3181c765406f83da376a036cd37081e31d2035c42708962192033c307047a431c141851303420c6a032c4c51d6101262a88e30807f04c486484e4807314f45dd40258526194200ac4330ca1004605580cd020212ec14c400f820202aa006c3530709002e0f58ece800b0cf482c8f0f0eaa15e469d4003800a000c64b82cf05ae01e464d4003800a030c0018c9d05a2005464d4003800a030c00140058016326c0088b9f04da325c0058c9b000a00445cf800d1bfd002e00280251942002c06780cd018e043465284730072328c64b83970692003a01cc025194211dc654860d02210096008847508fa329405d8ca8801b087400580cd00222e7c12f800d193609e486d400d80160434652847504d50016002800d192e000e0018c8f001603940668011173e3fb41318fdd192a09cc13b8c9b195604340848607194a324c6508c2d0ec500360028011173e09b41bc8c9a800b000c647800b01ca033c0088b9f00c632740ee800d193604346528025192e0c7c13882691956001464a4025801a326c64e801580222e7c7ed8c95007e002c0018c8f021a32940ee80e500c60974802822719320b5436b8048801b00445cf827304da003464a821d192d004e0668fec801b002c0668011173e09b47f68c96800b00343c18fff1ff21b4c80b800500261fb403a825b193e100c2f78f6f19410036005810d194a000c64780e500222e7c040800d19323fd408b8f8b193e1b643f640038006019464b4003801600540848c9300060094650852b195207540868ca508ee148c65385af00222e7c20c803901ca018c4e4887b2219009601c8773001600540868ca5000614040728011173e100c23a8e0b07ce328c2f785f319560a5c64c82d30049019601c8773001600540868ca5000614040668011173e2c3c24e85ef050a14a46508f93204d00e600a8003161e00e464b8065194e1474114825c80cb002c0088b9f002a00e464b86d3021a329420c80c501b100e63d486d3001600540848c93021a3294001850101ca00445cf827104d232ac64a8163194e10642d786f70fda153401c8c9f09b2045c2f18c99213e0b4c6508475004b379408e40158022019a001c0250006054a005c00b002a325c0088398804f158c0c9401585d2002c0088b9f02461814005801105e22e7a005c0151936002c038800305be038c40d837920d9005664d848f001701ac0058cab0cee019425c400b80ca32840058003194a009c651806f19320224831905f192e01b46478011173e005437c82d700f30de464e401583a2077400a406f9942002c0088b9f194a009c6518079192e0b4c03786f91bca323a03cc06500d632ac00180c8804f329403280030116417c64b8ca108ea03cc0058011173e018c16f80e3004e01b4647806f1932193c14f836903c23272037c47500222e7c079806306f2327410a831f05aa405c12c406985b23efa032cca1001601ac0088b9f0706324c0328ca5092201a465487790e4616b2034c011173e0194245820f1949005600a8c9c801701ac655867300d632ac2c3806b00de325c1798065194a00445cf806300f2328423a800b195209a464a82b11932020416980690d6501e62f78003091e01c4071802f07dd01be2f7849c80d701ac2f7807880d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef42f24ccb8c62293a372c5970dc92a7656d854715392e9606e80cb06012966086830083f718c40fd861f14b10dce1b986ae8da7152c36942c39dda17b46b182c2924b2e94492430d861a219a662cbdd058932fe01186110bda179c1e18aa4996f1a446df85e6996732b433c40658aa20192290c5c30a4132b625784ad01c532ae061835108be33223c2c6250f09313e1a98c4e94a704542448ca88293080c1a985790306052405790348c4f189c3188a52948329045264ca9898e15d4243c487023215c261fcc3f0daa235a653c6b7008507f61a881fc994b082c0e34ca38d32131c34a47fd8ffa2a3a43dc057038513e627c887a877f15ec264882708f20efc27f4ca185821dec162415188ce054423544f9a0fa13e264fc1f301c5327635b8ada92771adc49d4c1f983e409264dc49115f13266334866701c5325e11890208d771ad435d4c9586ae047a282c4bf026214142704c4584623112649c7511b61324613f82311023204404b4c8f8982386c8124c6784fe07a2631c3690caa219c59f8f7b03da2e843164a57858a088c3bdc05704911b1e363877b14ae195c32a8a5d1332273437c8dee8ef71b1c32b877b0d6e27245258993060a08ec0dd4333884a0cca168c63b10960b4251dc6b71475311e80a832c901f0a0c4074c2d8d323e02529c61f14a5233e21384c302ee233c2af4c258b2e1aca60fc1771ac11f463e287d11be913662cb84d8983320541624c0b830228aa5d9c20b04063dec2e98187187911262ce80e288870df42d443db821e0a020bfc17f07b6110c2248bb2980b206c1404bbb9b1e1aca5d7ce531d0a1d525d4c8d50d292e7e80783c8947f292c2a08a3e82fb39240be4b4f85fe289a0edc65d03b52d161b4906d001a11d41018a26967f34744334b2b892e064c18886c48e4703fc058464b8e46192a2e9c7230ba51856391861489ab1c8c26a46178e46185a0d8c72303610ed639183b48b531c8c2d444798e4611e216ac72305a90b4639182d082c31c8c0b0420f8e46083a0edc72303b52c3e3918fb895f31c8c5a74af38e462d12552c7231be129563918ccc94931c8c7e74a458e4641d251ac7231b5928ae3918f3685031c8c1404a298e463c4a513c7231b8526c63918fba931f1c8c72543658e460d92470c7231c2d23563918d7a91671c8c6cd48818e46302a43dc72315f121e63918ff285eb1c8c17a48738e4633f2430c723197d212e3918b3e8b171c8c2c5483b8e4641ea418c72320dd0bde39182f690571c8c7c140e38e46038a01bc723006d209e3918f528fa71f4c6ef481786e23a0435945c78b8e35aa403c79f19191fe60b185348fdb2edc2b944d989b2141a304c6090a691f6662388608f772a0c33c42078afe027c10347b986ae408a3d5c2fb0e1237e410f865510291ea6329863a8f2b209c52f47938d6a1c0a3c8c08d03850cbe1ab832e8f1f00c46e946c78d8e1e0e3818a5e8efb291435b8a468ef71adc5244779852632b401244fd8166368c02a84fc8ee702cc6d18057017d184e11e86128edb28e44258a56857f1c8c15f476b8b2e14ba1dbc3b7059505fe0bf8bae8ed30ff475c47678d2614c23b1c26715fd0946185825106b20c823a0c3fd1cad1cb604782ae8e5342645d0472390f22352389c61921bd1c462b186b28e1b15d4727470b8e16068c5d4470986aa02a4164470784e630da1e7c231079d019e3e287cf0eae1d043a780668e071adc52746fd898632da37cc6f915ce18a452d46f98c42186452b4217842e321c7c28f388def0b8c25544778c22030c0bd4217842e11dc63c46f38d72288a378cedd0c751bbe18583071305142e1de857b0a151ba62be84fe83631a5c68381b08dcf415419246e18b8a08742f346db8caa04ca195cad30506284a021cb2b00850a8e151832a8db31b640d0819f1a891b66001819d19a50a8e15181a3033a32ca36bc6990e662e6a0bdc6d70c4e05ec3188a548daf1b5c8298a5e8daf188c0bd46d395c6224454a4091838604cc3aa40138122004c029838f1eea033c0b4817107de0fb43698d4f220e0f22369d10707951b2656080b915211b1e35a88268027014410e80128d830fec41d46bd9e5e3cf41fb8f488d771adc56a4683869a0d0233bc08100fa020c677464b9ea613f230bc47909f5185634a84d589aa134c01b460b89da3dfa2fac247028217aa0eec46516fd0766245802483af3d545718abd0a722a920e8c3dd054d073e0e781d703a207746f541cf8bea073c0ec8d968beb36346c345e9869a0a4c16240919cce181c01a8091019a097a2e9c0890d750cee0f5833b182902f633b810d017917467e986a68b971a6482e45af86d20d2c1a045218a423df22d6c5490a8e2562009c0131ee90a966738ea9054a3a7a2d4ca350d65164e0e181cb0af2394a166c081059a3ffa25cc10d097116461b4800c803311ac00c846684a7130c0bb8252883f14ec7d0877d083d163e30b85b90ba51636758868f1c45159e31e8d6289ef13142a884f68aaf05dc7ea85ab1b79049e0cb8195111a049c01980df07de14d22a7c0650e3915360f6819485b31d6c3af879b0e321ed47e282d90b4a36f2294c6571431148e75690248587112c16145219c5e436228ec1771e2e3ecc16c450f80be4282003c1a1000d03a68648fc4812b03a404a4509982a172c0c84075860e) (ReplayFast.packedGroup 6 0x38a741c44914a927be02b89ee9ceb1adc4ba4e739b82297a737c22d102920865158f3301422082733c3311a0209fc72cc42507bd1f6635b88cb15aa1f6453a4e5795ba1ae457747d38b763d2c3e94e4f8d6e2752725c6b714e138e656b8e378d722baa54ac6b515291b7636e8ac48de71bcc50d4da79b4e278c35089fa9b4f1a8c3528ab8862f369c18b4e358caa159a5d1cba3152512ce35c8adc821b0434259415382a605ca29cc93d125614e449743db87b60e12700c9450d7224f223ec47d14ed37ee12a81771c0131b6172903a86bb37ec636835c950f2a1c54f83dd14711db6532876c9a73023c3c64871957221b654f853915b921063288665207520be473882f10e2210444a886d117132ee65d8d39000517662ec90390b722bb2715c2a7081243fa6f8c19503d64382005c00b1d0933ee2cd8cfa99631e7402a80c894c702e45314bcf803600be01783cb1ded003e007846693f315d426c47418d361a7c35a89f8849b2f3c126840f0e8128ce06e82990ee9229652e8a2d084e291a3bac34103d60d1a360c53b12551af65518df11419100651988a50ee90fe62008cb107f23cb41ff8f2488031af43608f2908023c821fcc40b07f23ce23bfc77f0581389e29b90770e6529965328e27153538a654681771255389e1d583af14f129961d683af14c91fb628f87ec893f3d3424f4e058d722b126ebc59d0a6937462de81229adf2a3c1d58a6e9a830eb41d78a609a7f0a0c4894d2d895e03f42344c698bc618ea62dc3c51c0931661fe8e8e9847308c7144c4b8d6e273a42dc85b1896104c20c8eee989731442058c4a90b738ac62944178c7a056a208c6b712e50a8e15190fe881b316c206841d0822105c63446ed9ba21bb488f885a800f3c2c7138ee71e3a36140038d1a91d7316447583fd081e3c5262ccf1118b2100c786470b8e16234a643c3651389317e15390ff07fa32ec0018c5f033e34b2637d0f11ade0ff46bb4c6d881e100c7754c6b9e7e2f3262fcd3f07fa350262dc40d18b6104c2058c8698b731bc20c8f2c986b00cc1e5441b8b260e12206c41b186a10342078c8a986b320c20a8f48893f297c516849f14a12f8e314897a906717142f542a3854609a441948eb98b60fdc62f48c39186375c4758be2985f15ec2364c23984630d42098eb8984710642058c2e818331b40608c7688373cbc794841b18d51c1e38390e7184609b474147079d5e1c1c7374e3198463a542018e909c5f0f140364e2b9de23c1a714cc371d76103c7684e179c2e30d41ff8c309c2f101c20c8ec09c13382461b4dff986e3b0c2018ed08ed31da46ff4e0b8d6a1adc56f4e099d760ff47614e05842e1b1a30ec2b10c3930864c086b912ed306e60e8c2107ee306a6ffcc35185e0fdc61847698ed2103c2018eb48ed31da4760435d98960fdc626421786ba085a6ebc40f07fa375a42dc6ed10b537c61418964946f126c53f46d395e2192e35c8ae0883f0eac1ee841e884322443698a36862f10845d583bd0af63a2458380570c960c5c05580cf020210fc7d14deb975610847118139027e2a926f3c16b02b21dae266876a9bcb17ac34784fa9bb70d446f483510cba278432f82f521ae038a283c5770a0d37662a884c5059530ae0448c2a9ba7229c2994dcd829e00da5f7c4c117dd0a5e35387fb0b7a095414b4dcb807621426e1c6972199095e7da8bb704ad36fe6c482f5215e038a6dec6ad1e8936ce2a58543155d36b6387849505910efe5d58317077e3ac26d3c3bd0e1936761188d2a9b37131c6e6811489b7136c73a4d9784762fe26c7c5bf0dc52fee5fd85ec9b1b1f744334d2184aa0f742fb42298b7a08a2224c59f089133c635b89ac995309fc1564ca5891e40b20c4c02b031114862df852091030d4c65246f986d23012313c6270df1058601681608ef31bdc440460b869a1de21c9c3930c151bde2e18cf086730ce437b41af899206ba19ec33d2175048e3518122936341b44d848e186a62382002c1eb00090dbe06e836e95e70d4471a4161803e058251acc1715e5255e2d68d20924b364c51a45ad92ae16b42a58960924724942a385411245294e654843901be3b6c5294d8786d237b203cc13d0afa01e20a4c0cb0291358618590c093df0af478249d393a635844ea49d38a8e15044e949d993de151c4ec4d7f8d6a35aa49dc6b5127532360988c8c9af714f44d24d73820233126b5c6b71365217642e84de93bf1a7434f89de93830c144e04d6989a214d24f9c69f0d3627ca6b0c53d13b9349e0c685710ade22ce3498e808ae306342b84189869a00cc00e8a3511660a340c480e2996b16f446e48339a4e32d44198de697df109c40747fd97de1ff24f0c3711d09261634f898483e71a6c4f041ef83e607bc2994d5d884a235a6a2c6810bb134ee35b890a901f0c2c4074d379ae628a24f0c69d0d3e2782697c73f1c5134a60a785209a4b0bec5a24cc5998a0b0268ec131185118c635b89ae8c5718ac31886b71cb1343e07e82c49a1b1bd46754c7399523aca595c1ed16551bd608082c486bb0d7437a8c65081a31ca677c10117b9332e21387038506023c677462b8d6a18ac32b87028c57195c35b862b1995341e80783c6900f3c5c09888070e9933fe06e8d0c99fb0d546644cf187721792088c0ff0221339e1ef8663086d334e5528d6a999b)) (q (ReplayFast.packedGroup 6 0x1a3c34885c50b7e2054216881b058206dc0e085ad05e604a41918dec90131adc46580b91585190e1aa8643074617ac34885bf1a3d190e315869f0d4e1fdc39587af0f32202441c8aa11516109c6cf86810c8520e61b4906910ba219c74282090b3a28ac2c8480994c629aa3e4c229055d1cee1018e888e4b151c08b85f986aa370a2d6c5c5154a028c21645478d6a08a40ae862b1cea108422744df8d6a39d2114c1171a96045c5f282290caa0b7617d81e905ca2d1414f42978a8e113a114c697022e19541a990cd0266206c5e3815d0c560a5c11485ad18221d143ab87331402076c14182ff1de211d2114c69f0d4e113c3fb86b712c225c44b5822912a50a5e32a815d0c56104444c844e84531304114415d822e0d4c6aa871d0c56045c1a98697219a1a7c35387f70f321adc0a9c9a11336264c1d58ecc822f045c14b8e4f02a60b7426f85f9022e2f9434b85371f22102c0ae87330ed6160216ec4df052e045c2fc82dd02a62f1c4eb862b0e4a24a449388ff11ea09542de874b046a1cbc3eb827d0bee101c48a4725822e0a5c2fc8725144a152c5304725822e054c5e382970bf20b743158957182208d43a586b70e5e1e2c5188e3f063e09f2317c25519ad17e60a985f907ea051c26f8bc7022e2f9417d862e8bf30b740a98bc7022e0a5c4eb862b0d4e1fdc7e88c110d6e258216ec11717960a5e16e8117052e210a16ec4df022e054c5e38be504c20b7417d83f5028e17e21e8c1310c610b761e8829702a62f1c31582dd0c6204c448383ab120918c633e88890d4d137e32a815285bb0b743fb86a70cfe1a6c68e890c85bb3f443cc82dd09be202447843d1826a0a5e0a98655022e054c5e383d10e3a0a5a317c2610bf31c1c0b7840b95e60da45d0429786be18c4315869f052d0f460a98655022e054c5e38be504c20f445f2862b08160d4417d83f503d21c3c383816f0e49102e227869f0d4e1fdc7e88fe31d210f460a98bc7022e18ac2a485471132245c5258fe308161d2a0a9c11702a6232a171c5bd0e6108ce260812e82a71ad408b862b1ad62244774412f8262386c7f14117825e0d441e883f505f61c3c1198537022e0e1432a81e906720b8c34b8f9106d20db414f80310b8a20cc74d84f502a508ce09783d107ea1c3c119432386ae0c8a119c1e9200a0bec1a886970e0e3e44119816f09de0e14419836910290f4609783510d6a1adc34b88cd17f63e441dd83c309de13ac3bf83d11dca08b401b814f0a423e5429886030bcd0f46172900517f60d4431585f90c8236b4317411787a2045c6f2462f81122fec1e183bb0d2e3e4427784eb1d3217745d490f68bf32b7c157c3a71ac508ce34b8bc5017d04be11982ed0c5604bc35b85f9178e0bfc317873b055e256441c854303b6259a39dc6b7138e21640ed42af846a30443a5872f0e7e36641578255200e023c538462f8d6e264442381da8bf31ad435b8eb7127617e44ba8a75182208d4047834986921d2a2fcc6b5132d12ee35b894e889f1a7c1cccead182108ce34b844f178e04bc29b86b70466253c4ac895d12e2150c12a8967098a197432a83991cda39144b9896b084e39ac7558273186605a40af83d79f2a3902119c62b089e2f1c11986b707ae292c4e48655149a16f485a43d7846618ac2278bc70d6e0f5c4e78a71182219543a58a7308171f5c6f043d7825e150c11982350c56113c5e386b70a6e1a5c1eb89c712161314047865d0caa39144f68e6d073227942138cdd1cd6400c31743d7846a14dc5e38c110e961cbc39f878b07ae401c496865504fa24e41cc84130832373c49843d7978e1a5c04782ad063e09f412a8aaf0caa2b641418a1506963bbc316431f8826106440f4233825e113c5e3862b132a26344c889470d6e260c480899304661e243e483d68467023c29b865506be0e644d48427081504be2278bc70c5612ec36186b711ee253c41b895912e217e418286a70fee3f44096888717f204bc119831e8d871adc4a444bb889e2f1c31584bb046a1adc2fc85d10d4e1fdc39d8fd1182233dc4e7890b137e0c0c047834b06d232a41a045f98d361a7c4f544bb889e2f1c31586b7130626bc34f86a70ff61f5c1ebc6551bc20d7a18fc2550fea1d443fd87d70bf20c7c1eb86c2889f18ac35b86b512763b6475b8a4f14ea26cc4ba808f18220c1411a874b0e9e21f439f878b0ffe2acc15686a7097609fc5618f050817102c2274f05884a109c1ef8e0a928f251c2a589489def0d446644ef186ae025a777c36910ce165c5954ee99d6e225c3fb893b1fa23f8c46549979366152c4cb440b881611324c6c99b0a9626324cac9950a9626ba773c5971cfa219c18944bb8aea12ec768c59710cd2646768854b13213b9635b86b5094e150c5274ee1840a083475d40d9869a0a4c06c4edb8f3a01640644ed1934a150c4c9490983da038a47fc8ff11ea30444844ecf8d6a10823c3c1630f0d3abe1388eae82a312bc0a84ec98dda19c40364ea78ce63a9a117c22f0d293b060508a26845f08bc41343f9878a18ec1fc86c69d7721dc7444eb999de3a1a6bec0cb1af9182634786089c831544720488d9eae22342974dd39ba614b275ac6b514e921a6030886918613a9e338810f144d3a5653c8ac9084e2ba23e8c7d111612eb65d681929d231adc47b4e8f87722fea744c6650cc6) (q (ReplayFast.packedGroup 6 0x1d143a682270f5a1d4438c8ac3098214740bb8c8f183e09440ea855f1b520ecc23d809489c708c463344cb88220d7a251c3690569104632a8d7e85b310442518e0b0d6e198416c44a3882235fa227c8f907a2258a208c44f0caa104411e86b70cae2172227c65506bd02ee2e680ba837700cc0c940bb8c5602ec0dd83658d6e3ad20ddc365017600e4118844f060a06ec72586530d6e34ac539444f8176312a033c06711610d9605d86b7133502ee315844f007208c405d86b70d6a212412282310d6e128c08e84cb06ca195c4f544cb8bde06ec7808685060a2f843e289e50caa1eb46cf842710b9128e35b84cb13aa210c1e8427d860e270205dc03904621adc4c18d7f09461a7c2dc8f0104aa02ec3e287cb04fa1ef43fd85f70d4e101c363444f889e1894363444f889e00e41188d3b060a138c69586b71271138e32a893a89972fe43a587cb05aa176a227c6b712010fe66bd89a087930ec427143b78aaa3dca1b2cd970e961f2c40485da867b1a642628e6e8657112443342d98d6a3adc4ba8c3b15b50b562e6880884d71864135429d9c161b4a115c22b10290a6e2ba8d9a850f13241db425789222eca108c337067906e62df8d28829304c416c413d8e0a0a1a03cc6b70f91012e1fe8b868073012c1bc804b04ae18ac01c83530c1e01e43338473050101e602586b1022e18ac01c835304ae183c1b48149027a11cc52a848506da123c31b80790422316c0af81710a6504f631b86b106d60a6c335848b090a123c0dc8c5b02e20fe203cc37b053a04f403c80a31ca6132c01983c920f10a6e2bc847319720b52025c2570292045c315803907520be4179804b0d6606f43158211052f206c224404b822e18ac01c814904ae0ea417c82f300960a5c836829b0d66199c22184490b42060403c8210853718ac01c814904ae0ea4179804b1bd90a5e14b8ded0d66199c2cd881b15f10a5e1cb81871c1a0f9c2e98c3c8097095c08b862b00720ea417c8149009630b440d8e891d0a084212bc149022e18ac01c8297185a18ac0998256852f045c0a4862b0072198c33086371fd20a5c37c8379008a082c1b48353009a05a40b88107053a164c1fc803321850a5e3308fe902921994315803907520c0407f829d022e18dc6bf829704761ad435b8eb71ce2095456d42978d6a2b544fa8979052e2a6212bcd7f0a461aea108c6b51db23d543ec41498c5600e40a482fb111611cc1d481e186da289a0a4c1170c5600e432a8657029218ac0f082108293195408b862b007204cc32f829b0cba0cac32a81331036197431581490af2289c47086b106ae0d9437284cd04ae2edc3fc41e1826608ec29186b717c21f3469589ed142e113c0f085370746190a291c23b0d6e2f843e68cf71a561d2c5398a930f962162195c43b0d6e010c4b78a6f157e2b4c19590b886cb04cc1a989df19e20d940ba88811f9604ac3fe86310a46282a108c62b026a1b0c35b8211135d0d9635b80432036284a01cc7d306ca00e4448823b0d6a1adc75b8def17c214f2448c7d31afd00e601c87d306ca0da415a8eb71afe37bc705488f94560762439c54907a10ad615a86b28fa700e40f4827f0fa621cc11d86550cae1f4435b885c90e700e40f483f5022e061432a8657102a007c056820d17420d5c35b8a1313d22b446e88ad28fa700e417d811706a233c435b89830caa195c1af87d3135d06161b4828d174242fc32e88728073061401c8d7f04761ad435b88499d6e37bc182853d9c1606ec3308ada8073061401c853d04761adc5f08d2b0cae195442e453d830a1b0c35b89830422128e32b89ae8423128c3e287bd04d500e601c86550c5a05d432b82bf03e608ec35b87cd04221fdc35388490a7a21744588def0f8a359c4f287ad1eb2273a42ec9ed18722b62424cba31bde274a3e6c94f1bde25ca01cc65506be18b40ba82bf007214f436188c50f8a1adc3d6899b134a37dc4d440398d8623143e686b70f3e266c4d2803913410d9608b86ba830b045c1b286bb022e195435b896f008629bc49a885d065606121b2c6bb0caa195c4f982bf109214f41b2484993e633c435b8ad313d22b4455f8aad10ba0c142de88488a7b1a641a5908686cb1ff435387f71fa21adc42e42bf86d241b41a5865d03b6278417b81d9841a0e120c2c08f2101032629e84bf1c39012e02580c908e60214051860b06ca076434882bf030a3852444cb0b16f209cc5af479d85261e7476d8cb1003a008438688890d222eb470a4889804a076421b460b8526182c61e848b181521a611d894a90bb010c4d68bf913d1216635b83b10086176a41cc88f21f520261d686c687530d4c1d447c99a8235ba392cb6116de09a458646e99c922fca321c13d0dd117d676889f88b5b28bc520454788f21c3226fc4c50aa2185a030c06110d23072210c6ad07090b766398eb31dae0e44529429d8afa313a114c11b0be906de1a990cc82bb3f244c84117822e352c0ae8eb7022e06dc5f282dd036e057434b811706a643347218be502660a7435b898313da273c4f2894f217a26fa0dbc15d0caa3ada0aec117045206dc0ae8fc91dc905760db81170452057431581bd089e137a0dbc6b5045210840db43238cce3a0a0dbc6b5022e1f242a3869702ba1c94315869f0d4e1fd43a887f70f320d5411483050c863e4440483a30bd6) (ReplayFast.packedGroup 6 0x1abc7ae824516a903ce4be828313720c1426385bb116a31ec3ad87df01e6358201fc32f034900464a0801107460ef454f886d007d00464a080bf002208c4565902102ee130c3a288130f5a173e13f8e590abd06960d281a903ea023c5d0897c812b011c04a438b9c5e1b1a0bfc90f0262276a0a5c26d02fd024e1c584470296173c04948f98906327a094c68f0d2204a22acc4c30ab123d670b8dfe91e327fc05289f48a6714cc4a648e1841e082c07148cd848a22bc5b048c7847622a2457c8a920d608ec4a64823974a208a454d06b12f52246019803502661ee2444ce8f022d22061a98ed282bb057438e40d98b8200a414980bf01b2005476d46e7860a09543738c10824721641ab812290ff186c177825520523042434ca3b148521861418ebd204921761778765846a1d921ffce31215610641ff8c1c90b308345d0471f848208fc01b4539924614e2169c22105a515862b0871f18f209bc618471f84f21c7a2b0cefd189a09c4754439f978611fc1cf44898caa1a5c35984891ada39b42b08f9090932e841a886c29077017c02c8ef8904f2b2c12a89e68427103410986ec8fa71f4c1fd841518110cce1b483330569208670a8691004906c626283bb078606c21f6cf871a8e22bc233417d82fa0fb212ec25d2166221a366c0570d9a433467748098c06412a3fccfc91a9e2dfa3ecc78f044507960f281e70d651f4e7288409180d1f466be8d128f9b09bc62947c9803a30d23dcca330326330a3d1c82709f51b661ff8c50854f43fc36c8403054d015602a800e800b00140e147558e121d5220fc49b083d1de665d82a707ee1b6636c8df30db233046994755817e3be2060c0c119091c9e1a8837d0d8510b6776803704821de2053c01f04820f0405380bf085903060608403081e3c8a384c5c5047e17aa382c68f1002209a361cd0f1989190e38481168ab316142ac4505846a1412285c50b0b8a3332285c6f708f2142a31acdeb022d18c634e869b155d03d607a88af0bc918964c7846a8c171c3454b45e9928604c455145db953e04c44a0453d82ea1ee2299c965026223ea26ec4dd1379148e050810e846f08dc43444db82ee26aa265c177204512ee25d825b04620b24160808d04fe06ac6c8809689771d143a687570e32025c0d5827f011a0b12251cc6f18d5019e11e8066893f12c41e28553093d0f967c383e508d9127e3b6873304963ca216cce8b1d1a100c60d424b893e2b8c51b8a5e801f15ec0078c2e844f016c12541e38c6a085a0e9cdb3147d071e3468f66826f194c31340c982de05ac78140a58192029207bc57f06a606d481a81371ca5029605d8c2d0176078c2bf80a51f2232e43468199038e1eac07b41c7841202a62bf8cb906a63e4434681991ed202a478190350232071c25d8384838f394c3588e1083330d4c1b48857107a326c43340f78afe32e47c880a9038e0be42218f03206a03dc08c8199050212ea0e3cdf910321c2207bc5cd1e062a240e9837905b1029605d820903c6173407b836b06da0da440d84a3014a32b43dd40a58176078c2bf83530d5e128c2e6824501ee0da440d836d06d6071c05281990df2027c0da81371bce1d520ccc59d0e4e123c0cc80d6814b02ec0f180f706d60db41b4881b0b9a091425183530afe1abc0e380a515123c6c11381b5013e1be406787a2838f0d4c2bf81c71f56218466782271512112424780d6844f05a411344a386f203de05d81e30afe0d4c0cd83850946021404f86af0d66124416f85870602038c32b8fe916a22dbc5c0867503e207b45cb8b37168203dc82744a381760d4c0f183850afe06d481a887f026e128c09984bb8d6607b416f88310eaa15a423544a38d5e1a3416f86550d662e9441d846b0866193c2d7875487f309441da43338c1617a20e9cf0301520a840cd863f03a50b666fc8709043e2dc20e9c16902d6398c78e8d1b1916074c6e5422782d62222052c13b0149012e0258b8e83c702ec61680bb0072173409a82d90462089c6bf86b50d6e0d9446581e314310b661a98369075241a417c82f305621acc1a281ed0892061c59f4251806a22a2113c0bb0b9a00e409a8ba705f60ea45a2836d0caa289c40c8a68826b091401c40bb8176032631285cd0d8d02ee05d80c90d3215ec7c880c9017632f416c40f386663412064c2270192094409a80f30d6e232c4ea8185060a3672079cdef01e504d612880c9044e04d46bf869f030a08c445887cb0ff61c74353418583d206141fa4251844e09441fc8e4f060a1adc6f1896087f303cc25d84a281e716ec0798d3a84a3032411381350d3e35fc35b8251057e0fe2128c5cd0d4e1fdc3e380431161032611380c91bde094225dc3050d3e16ec7f183d10e961d143e584db0d95094606482271a76393c2dd80f3826203ca064c2d90176089c2dd8641026a1a7c1a886b71afe211c4d089890dde032412889a485b3089c16c84cb1bde12ea265cde30d6e2f82251cd3b060a378c74842d9844e173435b894913120a0c02187d0844f02ec16c822707671a642bd8f90844f0b6405d84cb044e0ecc70586b70cae2a4c49c885d07a208c46ed8ba287670b64265822706a202ec70586b711162a4c49c8a17100e2ac4128c1db0cba032c4104227894602ec32a82a108821ad435b8eb71276232c76c88c714320f440988f171eaa)))) (q (q (ReplayFast.packedGroup 6 0xd4417d8d0d018515c6586856997260ff45c545058c7a179216fc67505be296225bce5d1caa0ff4609447f896a2b5a237ce23022d10ce00c8d8c8863121425b442f8cba289c2cd8a54873b40147ee82c08737131c71d4389928624cc2138920869b1acc2528694868f39842f34337928624bc48189331242384c487433589321f720bfc17f130d0a3e5028a5d12b614744cc418d82de3b220a8cbc308fe03f62e185ea81e724745028999203a291a06ecfd9207e0e22055c39d00c100be1b390ce803315dc00c86971d4100662bb80ab0caa00644338431073605447504019815600bc2bb801901e612bc06e818d051e23e42b7402f8aee00ba079c0190cbe32b200cc0f30caa04cc2bb846b003203f407f90d085331abc3468340805f006c42f802e851f06345ff857082a31aac3468346815702ac219815101e618b20a8c56910cd02ae0798577051e1abc19b8c7f098e134c055846d05320f2a055c0f3051e37140a880ab0533007c17286550531054614785770d5e0cdc63f84c7066a0542147c0890aee1a2c355868d0ae20a3c1a68828851f1a2c2bb85710d1a1aac044828f069b20f4656428f8d16230407985770032119c06680ff013619e43d4869921c60a62079c577069a219c1478d2705f603cc16482c10142174a079c28f0aee0d343578cc91856349c433842f051a0adc079442f85f61a341a68c2b058a1a0c050858a851f219c1a685770ad210bc23786af069a1a3417d8e81218a0d1c43c80a1095e0a3a237c867086210bc2b4808b069a00c400e8311146a3a041a3887905ea02841648577199210aa147c34d058a0b24237828f161d10d63d8875b1ccd00962e08025047e090451e8435006d003e58380ab1666003a116cfd704590e7649783dd123908861ce822089233fa47384123824619544654123952e27542828961113a2a4c31584911412232c32b8a910b7a149c09181e08a4f2e841068205144d124654b83690a0a25841a880a5151e332444e88670922149c2cd8563145630f41c2820d0ba5149e2938a9710ce12446318a948a4f2a5c15f8a948a0b232c32a8a931342141432b8a910a3b16f47634505952e18ac5498a090cae2a442de89d5152e195c548869b134208d46088e3f0dce1cc415f874b15021f5c28685f689c7149c68444b38c7e2c345b0827316f90c0616f830089570fc47248dc888ab329c45743f99c8a01121e9c1ed10550cbe61b87cd191504a606881ed025200da116c679212a179a049c19f012508867b9852c81cf115407387008357124407141a5974e0fe20cec1a307a63cea0bccb290d5d03ce6568828814702a465c820b0e75025605182c880cf1fcc4de403f91aa12aa008c03f143e0da40088e571742081410688e3144e395a01fc4b315de03cc008806712821a5c1a889fb11c626e401f8a9f0b96424456e8acb02ee02543ad875f0e921ed444390211f1a04ac1188ab91c8207a4262855107860eec7ca822d1b99025617d8d5702f2408a01fc9fb09662bbc079801100ce26e434b8f9112820c2c0988fe30e961d143a6878b0eae1c6404a8acb0aee2b7453d8fa9007e2ae40ba859711ae296c21283ab17790256079894113f612cc57780111fc61d3438c87450eae1eb4098830b0542237c0bb851d0982323c01f8d010ab6408c0d481d508f60d6404a40f38022019c6168a9f15ba17e4565888114f612cc5778a5b1b820692033c32f1cae26e45738aed00ce2a7c07987df13f60c2c573801114b60ebc3b784e31be903ce4dc87491b2e27ea033ce5715ce019c4dc8011023a2b2c17d89fb061630b44a0817701e6408c198817986ae09fc42440f393f61d6c3a48d9680cf0ecc008c97d02f22504282819d14f632f450f89b900222b9c1978aed0c4e019a008c011011a141472b819d14f615ec1de846f01e619c40ad40f3833a29ec008808d0a0a15ec1de846f185e05e418b816b167900464dc8505033a29ec65e8a1f02f225f44fd80f315ce01946f58ab904623044008874b1a5e2bb2079c9b90a0a395c0ce8a7b197a287c4be8179128227ec0798acb02ee06941418d611b6a144a079c57b01e6069632a8aec833b26e44be89fb182205e44a0897d15ba023c0d28ae714b61764282874b0e8a1d343c587ad0e321f04226881f084a0e8c0d585ab033a088472087c2844325f40bc89410bb21d2c3c5881f07461cfc0478e57034a2b9c28288e3027e04e455285eb04620ab4121903f044219542d785db15d91f0e4be8941011e110456e80030e1a1dcc05882b915962bb46be8d02833b04ac0ce870d1c822b2c81b8ab8835706ac095870d1c822b2c55c85850a7e16d22eccadd0936296a0d2c97d02f225040478e5715ba17640d2874b0e9a1cfc38c8be90b66069c32a817515da18b42edc283143d176645a886d0bb106960d2897c8bb325f40bc8941011e395c22887890f8619542ec434985de304411a83488a0b26e454f8179128225f44fd83050bb62ae443885048bb705e42ed8a9f065e2bb456e897d13f6395c52d8545057e304450f874d177e2182436c3ad14b5069660889fa82f305e44368ae682f327ec616832f15da26e418281a5116a05e43b7486d985a2a7c1978aed15ba069453d83530d2e43345658dc114b506960d2832f8caa395a0d2c57f06a625f45768133143e0a0c4408ae7116a) (ReplayFast.packedGroup 6 0xc740918fe30e8a0954649431d860a18d4118874704aa36c20c6c357139205741b4811d0c6a14a44f282312039052e338861103361a6c1a082fb11160d4423c803917ba08c42f18ff719920c7423f89c9139e052c29b855109e217448258529031a168c153414b9d92308c42d8ecb029511fe308869b17f21d2c3a787d70ffe1a9c6f0865503b616b223cc88b06a2172c18ec12307a2076c39942c381b6066c0a9869b05f6030c16182310822048c098831d0e961d3c3eb87ff088e11e4655862b02b61a9c44c8de1108511e617d8cea888f3bb40618859095e42642c544119dda0bec445850b19d6162c84c885882a70d0417d888b01b6054c0618eed090a104449b82c3088e048c2858c5519d640046778479020e1c2a223c0c305f60b0c11889eb060a24dc18a874d0f3e3bb44458c8d155e195432f82bf03b60a7c257858a8823054c061848505f6222c06d8643075208c41ab83690a5240843a28757012e09fc1f9ca690501054e4f5869f1496054c49b83098c220bec1a880db199215f432183a9024608c41b485490ba214a20a9ca4b0c22036c4f583051116057408e8ac10c6a08c418a81530e8a21643ab835706d2132c294415d90e6048a0a9c3050d3e0c543a787ff03b6074c35340db861226cc32b89af05de0c244d982fb0822036c675858b088e216206dc9b5135e187c34d80a5135a054c1778039047e090418489b3130609541a08993108e178c06d8ba110b205bc0b3816d18461e8c343871d1c11054e4da82ef06a233242be85f902ba1b3c0a940db936a02944d680390bbe178c177823f0d2e26bc4c18255061226cc1a0899305f60d4422382c5198a1c3c67780cf0ed2308c66483f301b615440198ee70b01111e1ab898304fe0da4211c5290dde311c1c3441185de0d442e5871d0822154c4c989af134a0f744da861f061226cc17789830682095476a88091d851046177830913660d442e5871d136a26bc34d861f108e260c35387f50ea2104442c81da88230d5c1c3834386d214a21a0c3e904ca07a2198cbdf17d609d41378bd90a222f6a184c6b513690bbe4da823385de08cc05d89ac846710441a08309135e0d7c2de862b05de240434d89490d6a26cc1a1899304661a9c3fb87fb06621f5c15f89831a4226921a1c3410c560d7c1778901061226bc34d894906860cc43fb86a70a6e153c4c8434393260c244d78cbd057e260c7ec83e90e3a26942a983f104aa1f9a198c72b0eb216f434d85290dde0a0c19887eb0c9205d40bb84bd084a31fc4d4434192920c244d782ef120218ac4cd811706be2ff4047898307d233447ec8255179233b467485e3084e264c67289a90756048c84885750536131c1a5818e85df1ad44d98655129204cc29480a5135a260c1af82ef135e0c2632b8da085df1a5c34f85bd1102352c0db899b02462fbc4d4411f8506165c359835706da39a408f875d0b6e1f6c73e8647182a3572119c537022e163438e4211992e26d20e2c12b0262182a035cc210d7227c426e887f1cae009c03586f283631a6469a80d99c92171a035c2ef0eca198414e40278cd213741a5836910ce199c330829d004e2b8c06c806b184218b44f8823518221d2c3e5873f096a36dc56b827f0d2e111a035c86706d2199c1a58d9300d607b464c8a2b03030834868406b804e19a443383690cce198406c893d053a0d2c6c990c5187a108c34689f100d63264097c20d071901ae13f8ae30b060da426e90bf0b3e166c8678ab5158a0ac437584c300d629dc2bd88cb1fc604bc3a583a30f9617ac23f40d9853a0da42c1834b1b2604cc57c81990302167c2cd81c7187a2ad4562847d04fe01ae84e8864804f0da433086670696364c43386690d72036457586970b7e01ac013830306820d0c40b821115f20c22035c4dd046201ac11a8c2080d71ae433080d915d6125c4a285bf0d2e0a743338867069613747c885eb0bce0e8c6d681c513fe01ac2bd8577119608cc567406b8d72297c34b8f9106960da46c9847d049612c403585970b3615d40eb855314564392035c3a3159e160403581b11579125e35c829d19b604cc2fc81bd08fa2b3c73988ca804f1ae406c8aeb0d2e198414e886709ba0c543a5874d0fb61e7c013827f04223e4424b8f5f0bf211f47ad8ace892f198414e86450d021ae4433849708fa3d6c56785970aea2af446580671dfd125e35c857b14be232c03388548613125c18442118266084431640278d720364575869706d21984333834b1b26219c33485af187a0c440138133088f2cac2b18298804f07b434b8f9115f2009a06cc6b906d2198414e86670696364c433866909ba17342dd80d91302156c11d83150ede1d2c3a687db0e32227c322827f187a05d40f68c9915f228ac799894521a211f40fa8447034d156e34284dc81b3198414e85bb0b9a1ae443384dd054208f4316817501b2156c342c30511e1156e2c183150e8a1eb4365855b159e165c4ff86a5157903662e6868502f6378a012c02501b117661368c8a8a53286c2ec86b50a51176650a85d91311176e1d686290476396c6cb45d98bb6176450c45db9436187c4df85db12a630443a587d70caa378450b45db943626fc12a8be10d3e187c0528a130da236c41ab85da8da31b443a387ff04621a9c08b85370b1a28022edc86b0a4d176635a8a1a8b17)) (q (ReplayFast.packedGroup 6 0x1bc03d81810bad01be03e807b00fe020435b814b05de20dc0378235102614a203ec07b014a01ec35b88bc80df01ec36d834b010602041b48655057e18b40e981a70b96154c03e86b300de3b8a03ec34b0d2e3a8436d83690caa18b40d38019010601f419f82e51122203407381a4834f01ec08b8bfd0912353433b41a588ca34420c0c6b500f5028e11a908080f701ec03f808300fa028c46888b70302228468087b10f6e1d243cd871b034a21bc1b4884d10c636a441682090b22304441f81a705f20bcc0958eff065622aa0d3c0a311a20824041807f116e06044508d010f661e2c03e8f031742224c68a88ec834b020c03f80a3116e06044508d010f6e1d8435f884c8303028c45b807f010601f44268c2d105a06040d387150f5a1d5c2ae86bf0b06219c437418191a2028c45b8c2d0d3201fc041808103ea06042af8f510aba12f445585830b4a154401588670d6637c48158e0683032344426808300fa1ec43d987b70e921e2c3b086bf10de0d2c1b485cb10c6224c68a8c1111da2e8441f40a380fe01f4468884d030221bc35f875d0ebe1cfc3c58719014620b46d481a9114204ac38681a50d3215d47c8883e834b0e8c041807d0102144c46c8bed077a224a051c84d030221bc35f875d0fb61e2c39f807d010215e40c388d90a2634c441f88e5014619544498d4311d9061e1a98dc283030d2c1b483971da222ac0c0882d030e23047068cfb068a174c12b864f07190606426807f00fa424445081310e2e36a2090c60504c1044622380da81b302dc1f74099837a00ae01583510b964244148802d096a0be406c80990221036634c802b0302036433183512122172c33083ef005a12d417c81210a860b146738655028e1b1c5cf81e2824306940158351005a172c8488291030200dc33084c50d321ac41ca8121036106960158351005a12d43318e85111d00b600d802c83030d442e581bd0aa21a64262802b0f3a088c0c085751fc213e437241818056198c15a83710d6222341108820829f295c160406187fe23d413382690e0e1b64030402b9f9200aa088c35100421fbc26f402b805602161a8886706d2165c2cf859d1b260dbc5158181089100ae1a884c50d32172c7378f91010a434c7438223005604fc09c81a510361532015d0950d32131411185511c82017c5cf85e10dc60c4c169802b088605ca042c55106a2172c04282f902221fe4720408586a2172c0a380850aa2131434c86c3198a0b0404c8223194215340a7813902e5153634c80370626334a2a1c35109620bec44586f503b506ee49281bb06890bd61a8865d05ea0b2226dc4db1315150682182c88a17029435d4291806a0a42016c02d10ee0922148c5c90522142a28dc2fb10910b6616c8c1b081e3162288c315063909261248de88a17280c3284503862a036a271d0210a51133e2cb8c3f1ed50e862e183a08997422c4198260896f0a3c00844b58cc629543328448892f080c00641ab83ce06aa23fc21d0ef511f679e8ec304e231d2208d005093a0b021ebc3cb00b20b22192c4c507ad025626784d10e3e025401b4215860a1a8c3a887bd181e0c942fb84bd0286085218fcd9310350a1e5fb8e1f080638620e9c733014a11e418f81d2801f15ec1438317077a04fc76b800e863f0c7c2a0814b1dc9074e18f85410a86256418f8541138e14dc208823101b61a742d68ee50cae074c2de87310a061b9a18fc0a50a6e18ac35b89dd01b62ab4558841104622fe4253874b0296195c6a5872f0f16259c43481d3125a16f439884bd1d62299c18f8aa688f31b1c2a58c890d8d111e8128528886719343354047808e024a07cc05f209903ae5a680f901d62ed2216c2d3114e1a52211c30517ad106e2dc8d97047618645f844118b1a045a1b2c3050c250d0e3e984b6861b07c40b983e109fe13ec35688b2804b21dc01240e788660c3201dc03b01cd00fe044803e86430d9423e41f383e6369a18ecd7f13790c260f884e285872cac2a64211810a3b020e2c3530835049e2a68126831b0d546df41898a361fb20aac131098205dc60f89d11a7904de09b817a82a727c412a80108297036c0a581530c6627c400886a3060a09540aa835706421d4c3ac81890bc607a413f80971ef106260a98633029627c4008825502aa1a8c06d830506ae0c843a9872b1fa206240c6893d08e608446928528831b222c0f0418986a2221c7f18bf9038a048c1188ac50b9607a42f580bf14ee09fc2db90b715c105560a98633029627c400882550682294417d888b06a2036c5d08859075205bc0b3816d127a33240aa813102460624384870509f506262f181dd07e905566ad8bc11aa2104c1398d530bc635220a9c88b06a2030c7768153095e1bdc2168cab19920b0c0ad801d090a0bec1a88ba10312055460c41538186121480087290b15052e32b82fb0682054c0a5818d0822111c09182c317420ea40b790070c3e300476a42c3818612144458280831b052c0a9869b01b60b0c42c8357063a08c41a1830914d2272413f818c8587222c0f082c28687242c80383050e8e36c218ec14b02a60bec0f4864304fe242c0c284228587052c1a082fb17420ea40b7816d200e245c16181171bd61c1c2a481228587245c2f18671184506361ab8bf90e8a1d5c04b834282970b0c30880db02a6052c42c8357031a) (q (ReplayFast.packedGroup 6 0x31c17f8679020e30b46f880b319b240f42f381170b6e0a8c19b40c789ea0dca058c0470caa02ac000804f07760f0c34b86b30cba16840f88cd90bce17145528139025102ae043862d103501fe03d80c701aa217c37c8bba80f7110c33c865f1a6d013e1de86970d1e13141cd84eb0726139c664822d009e0ddc5dd404f82e60dcc18486b28003011c1de83c3185a195434b86330bba31a423780010d26131426381810cbe3d744178263045d000602780470bba18cc634846f077a30b41e180b30776195434b80010cba0afc19e85f5024e15447198e45105e01fc19280d903b60bdc106815f054623ec1c482351ced00060278633008e1774634846f00223fac1de8c2d078602cc1dd86550d2e02c432f8cd50d2a40f401f80eb1be202ac8058f7500f635f425b80010d6616f417381d1066d02ae0088feb18d230b414286ad06e62eec33982a301550a1635784ef01e612941bd817281e72eec07940eb86960da449240b1808e177461686550d2e15d4750805b877a0eec14d8575194619740928d0b031d013e3388655185a011c1de85dd0c6631a4237869709ea3a841e180b309da197c2798feb18d2013c1f082850ce6018425b404f85fe08340b4810e808f30b432a8697008e217c2ba84c70e1a3a84243849914a6151c1118dea808f195432e8093008e206c02784c50d2e01542f588330b86137a02ac05b19b1013e7208047809e02c433885ed0cba1be432a865f101a024c40d8e7b06da015469b85e50d1e30b464081070b8a1f8c27d8cd120ca0bdc29b85b707d208c415c869709561ac46f8804701d618ac71583368163197c32a865d1cf62034049881b009e0db402a86f905ee320434b84ab185a37c47f486790c2208340588169214a3a9a058cc8101620a3c2f58833022e1a3c30b84b702e20b643b4826706b90a3e0f9823117fa141c00884b700f61de400085bd066d02c6264909280ab32b47d1404f985a19543598335009e0c5c02a8c2e809f1acc3e88c810d6635f432e86551776024c40d86972096013c152823119a23f6405885e5042e1a3c1da84fb0a6e03ae25b81f30c56089a058c6550cbe19740498bbb0d6616840f88c810996412c6be804f054a08c461680b1066a37c43088673070a1ab415384ff0a6e07cc1138011096e0a3c03d88c30ed223ac1268c5f01d6413c14342a78462320482586550cba024c0b5806d03e6141c25b42a5990217b408b8673096e0e14764816b1b79013e7fb8f75009e17b46de80f38ce60e12049c01d18c5011e32f881b06da32b41ab81f30df240040728507002203cc17383dd06fa024c1528c651762302463b8c71008e2fd2152c3dd054e09b4152897681273bac6ca8efb1b1633d46268ef50082024a283c1d3044d0df65088acd104e25b41418e9e85cf24bc44d82e6854f0f742c28c771df609b4762422783521744113428f80220504153828e867f3f6466884d686734084113430d8a96048a163c2411006045a115ca290185089e35b852881f31a6411180f9044e13ea0c9c8cb0caa232c1508aa3003a283435e81930eba1f6c32b88250021064e4d183071146076c06580cd0cba39a48638357184a2384714401d8696219c31683691da204cc1b7859f0326310400e41a79da2141a084c6ad0b7e179c08481a7022e37c433082c70b021ab42df85e7021217ac24a82ed09ea08ac0a042c78cc216fc2f585e70d5a1a5c05e8ef90bfa13ac6dd410986fa04242d48de90b0d069e2df8e230cc20bb43568669178e1a5c18683790d660c7c0d382c705f21124223430d8b7e388c11485eb0bce12546f8822b8c0a0a8a114c6970451069e49d814191f6240c4898765128502f60a08bc7017906167ce8dbb0625050634885e70d1a1a4c31e81e9030a195473740bd8cc219a41a88de90a9a08ac19c8867017a069c86740bd8d22179c2f586610a9a08ac19f831110ce1a3433486030cce0d446d68de91f220acc22182f9145602f422481f10a9e050427a84ef061905060a087e08a9f07341508693033615fc0e181bd022e05ac713824b1906345c6e58e5e8a9b1a442f5868d0cd2199c1a88dad1bd23e4416090d308860be451581dd14aa11240f881bd03821f82037c06f1fc9150e03785648a2701bc3bb451180de1d0a286c0db102214a227cc5290d6e1bca271c7570f5a05dc2e78d5688230fa42084489846a3932173c19b155617bc1b6836905ce278c0ca8dfb141d120e5d38d8883df1c2405f89c483cb07941b68ba081b3197474289e101b207ba223d0f70f1e0a7a17ac1db018612bc2a181011fce0bd221bd0bf21a10ffe35b87f71fa20a4a041c36901060ad21cbc6e9086d0e36327846886eb0dd413682791da90dd67578f0a85bf09c413c82df1b5d0dc61ba836d05f200b47444333921e23ec43f8944865704c47d48eff138620143d0429389c6036a12bc06b063a27fc55e898115e2095460886e70b7a1d2c3a287d7181e14342fd42218b32166c17b41f584fa14420f1c6b5193906ee35b81b195a209544f441a98d6e0bba0d3c20d035506962178c990c7906064338b3f06963a02073c483121100760ca8193003a06ea041c36906a60ccc14986b3013a0d140f68e8881032674481808f129901fe1af899d120626ac4c58ccb129901f65168a4714ba1564528407b8712226c0e888a480df) (ReplayFast.packedGroup 6 0x6140ba80a5002a1adc35d8657029906162bc856d0ade134c24586b308723eac1404115802a04d42bb8185014a00543158115049e074c35b8233126a0f440914185827a195c07a80a5002a05d435b814d95a225bc56985290dde32d209ec0a5002a1aea09cc6570d7503d600a80a501ea04d400c86ba81eb3b4400a8369182e0294433859b0b3228ac1d490cf056a08340b781ab0c56074c2178c9905d218e40dd8ed4802b03d400a85530d2e3b44612836d027a04e42bb888109b216fc27241398272045a09ecfb5211e133c60a8ca51cf904e634b86e9091610e485386611cfa430c1698f6a802b1a5c00a8ed10ed6165c61f8139022e429c1698e7c827322040d3412f83ea35fa00ac139002a1a5c0db813d06d2305c75086b30b36158c09781a4827b074c30880f5027a01140a5c6b70466048c29486ef07a223dc48b887d125904f607a8611004b074c44b87f7004a24ea075c1d301d504e632a83a7002900963cc84a7119632346bf401581ea1ccc3158697036e03d409c85c11ac6009432a813d002a3b845fe8e631a360aec6c281a3127504f62e08347207e358a012c13901ea1a5c4058eed004a04f42e0834710ee13540ad8697030a0e5209ec1390d2e19846b183e91daa202c01281b702960dc40a641398d2e06dc09c80451dee202c7768117027a06241b48683015630f20c4c139008a3bb434b880b022e04f40db814b20b63b541bc814d86a23c2c16281470bb1052e1a886b3103616642cd8a2b0d860e1209ec2b1102a02241b4828d086e433c6c3820d193104e634b81b701ea002c093c6b70d6a35fc49d815d0f0504363158ed9044d041e33e85d081eb18d42ba8ef718c2131c34b8cd881d70ffc44b40e58cf235cc16240c78b861704776871f006e20ec2f640b383be144a058c0e707a502ae19d871080ff19c41c6407d84aa261a03dc2fd21ad01866d6870f0ea9013e2a585451519011e38783f4808b222c022804710b210ba023c0450bf21a5c405811d11163e4417d836b06da0da403e865505ea01ec0f48e870e4e090411f85df0e1e379c21686151dce05cc7b581250311011644582fb0cbe011404c81db008e2aa46928475015629a2023c88b008a076c04c86971f220bec1a885811e6602842a090990a4d0116445852706d201140278c2d1116195c17d86971f22149c1b683410766197c1a8801100fe030c32a904b0d62289c62b804701ca083417380b10bc636b427780608163222c32b82fb20961954061834102961a5c7c8866d05421c24205829f0e0a177c743834d0e1e428c060835d0ed20a2c2c482cf0a2101fe445804f0d2e3e4461685270766197c03f80b10caa3f9a058c3f5089607ba027c0b10d2e3e442c086550cbe222c32e852705020da402740b18cbe222c17d8aa91a4a195432e83a9050201ec534407d86d61a5c405807d1f2204742fc807f0157195403d407f85f63ae40f4407d8d2e202c2fc811d06d6222c7c882fb01861954358855300f607a47438727048208fc2ef870f09aa08a41a6817280f727147f38be4809f111c79940458d6e052a01dc7f71fa20ce2005c00100f6011403e804f0cae03d443487330aa611f4005862b002226644ad89cd0be617c411a807e801701ec005807d196e013c00086550d2e322c74c83751a9a33447ec805f027a0dfc1c185af078e346c7e184411102065c01d8247043101ee32b804501ea002c03e804f00021a5c2a981ad0e6601ec0558e990dd63f6402f845f078d02ae3158621002101ee2a9873306ea0cba022c00b00fa32dc02780010caa1a5c00e881b03b6033406582ff19660a2402f8044801701f402786570002195434b85ed0bca380c6688fd90d1e2a9432e805500ae01ec280800b0162289c05580cd01ca084c1f78217095e0e7c0869001003a06442678c5f0b020d0c10b856111a60dcc0b181cf03f21c847f88f3b06620b7c1fe8dd48163032c0ed40ab8bda380c2f28a27019a002c03d8cd1154a015c34b868f00aa197403e804f0cae195400e82f70cf232cc800870b1232246c48888fd0a3a23ca005c07b0bda380c2f28cd1154a015c34b868f00aa19540058a27036e082c048407b8bda380c2f28cd1154a015c32e8fd90caa01ec0a684af144e19740a684af14aa1be42cd81e7160e19d4210407b8cae17b47ec83f100fa000405980b10bda380c2f28cd1154a015c34b868f00aa19546a68cb70b5e01ec05583530122070c2c990e0815717b470185e50162195c6688aa500ae1a5c34780550cba16dc118807d009e00042c080ab19920dfc33c40b18cae17b47ec85e507e2380c6688aa500ae1a5c34780550cba16dc118807d009e000405881b7016602ae086900110d21c2c05540b38aa61bb2055c905123202ac47e40b18caa179432e8e6d0bda380c347867904421acc2b981eb05ed02ae12a807f8d420c145fc874b0e8a1f5c3a88f9680fb01f47eb84950cf101f634b85ed0bca1a3c830405b91ee1adc47d404f8dc2195c130404790d229742de807c8003000402383c30caa013c02d801d1036195c0ed82ff0cf2041c34b8cd907f1016e32a80470002013c1de8c2d07761a5c055865700fe15d414d865d1d422f240c7818b05ee016c16e80310bc2197c12f8bd280ff02c41b48697008e0f0c0008655009e0ef403f80ab0cae197c058836d144e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c003804506d241b40418351002a219c5dd8b3f030233fc6be90cf03da1a441a282c7007e01a4444403786d241b40038e851bba28ac1d48084800f006c00380370ce2002a01bc01b009a220402a8065015d001e00d804d00aa039440d80070c56220400a869701d603d47d18037195e11a4083800b03b619cc696805701360e14181867f0d62043404885eb0d4e08c41ff4107803601343158881024d015e00a801b0d2e039400380eb01ea013401b8469195e015440d862b11023e8c32b800b03b619cc696809b070a1ac404880570d4e1fdc7e88107021a17ac11883150351043634b868f0b862a942ff8c26820f1a5c349869119b217aa01bc01b009a0154072881b000e18ac44080150d2e03ac07a8fa31eba0e8c1dc83c1012202bc32b800b1fd2015c2ee85e30d4e1fdc3fd8fd10f321f5c01b83030c561adc06d86c919ee113c6f0894e806f1a5c34a8d7509a200da048ca010d6e048c2a4809081d7006c02688810c5619742458fa3024d02be315812680ab006c0268881000e01546f580e50c56074c0a54055800e006c02688810d2e02bc18b805509d2003a057c23101ca001c315801b0d2e005407580af0bbe002a072c007003601344408697002a0d2c1b48867058618b2003c01b0caa198402688810d2e0054003834b06d2219c161860101bf18f465b40078036001c06ec6611c69015e34f869b13ae261448688731395001e32a86610e82001c359835701ba198432a81fb046235fc32a86b5025e09f43a787470ffe225c54e8fc113b1001e026801b00ae005434b80dd0fb21704330865503f62204114821f044621046f885190d6218f42f2845908b61bac767800681bb006c2e086610caa03640264057809a006c32a86610b82015c06cc63d1999015e00d85c10d2e0054057801b0b82015c33088410caa1344587850480af006c2e0869719f21a52026c01b009a005406e80570d6e18ac08b823101b614a409182930e9a1e7c048815d12620bac48f409181b61df40aa891680af005406e801b022e31b47ec8ce704621a5c000810d19a2380c29b81d3098a088c02a8a4909f5013600a801b022e03746368fd919ce334470183530d2e013434785df154a015400580570412070c2c988230121013600a80dd0036045c34b8c2d009a02be66880de809b082400d811719a2037400a8baf009a04ec43d404d802a006c08b8cd101ba2ebc2808c2d04121a5c1218cd9043a38ec06c81c3009a02bc75f89ef019e003406e801b022e08c407286571d9e0432072c3570036045c2f1801501ba31b47ec8ce7087a0fbc31e86b1021e041c1268ec90ed203041ae816305160b3c46181130a85036600d811701ba00546368fd919ce30b434b82091c0604ac0b580e50cae197406c820f06ae041e08b8231021e1adc31580db0a52048c2a48106821f045c11886b70a5229344ac82830a1903960b5816900361a5c1a986af0382045c06e801518da3f646738c2d19b238ec2f184bd0412380c072866709620f6c1bc86b30a4a03de036879281cb045c1188d7f053a3adc17181e281bf1f6419f842881bb006c08b80df026619842e086db06d2377400a80dd0c7a0d1a06fc01b022e0da4433906d0d2e0d2c00a82c30c0218b47cd83110caa198475085811492105a054c6b5025d02963fa80398d6e1ad46bf829d1d6e078c253873d1585006e07280390afe0d4c35780a500360db474286990ffa039401c857f06a6032c06880df14aa07b400a862b0a1603cc43a8b9a8073039400d820306da029409a8ba10d75006e00d8135002a039400d8039026601dc40d8a270a15027e0e490a9039501de1a9820b1f56027c85481b4807303941a98015007215fc3578f63002e3a24066820b1f56027c0da811902d605641038369167e219c14c85910a62193c33088311fd6338a01cc135003704e4087836906d601dc0728353002a121405482910036082451580e3007203dc5b8809d038902a62bf80a90416053209cc0e500ee060c1b481390072120c09e4183841212140c1800c827b0dac2428fe707e504e605280e50afe32e40e381990f561aea03bc0e5041201dc0728483001a04566ee8a2a821f03940878483001a198c515410f8412039203bc07706d203941058c0501ca01dc10580a501aa043a03bc0a501ca120c03b80cf021f289c35d40f7885600e200dc01b049101de0728a2b0502027408780e506a60da400a80f702d201dc01c83e3039503e662483d681cb142c07c83511622030c61582fb0cbe195408a813917420db465980391032039209cc0f91622197c1a88c2b040a08aa08ac3691362434421b8a4481f3029408a86c701f21adc05289f301b61e1409c40f98a6e100423c84c501f200e41658d4f02b23e5209cc96f073227a208ac0a5027103d6374843e802b005401c8231027a18ac08a859701ea195432b81d30d6e036c29486310ba1005609e8115002a03d42cd8655030a18ac2cb81d3014a277c35387f70d6e3f44021418586a230ac513865f1e663f9c03d40438a521bbc02185028307120c515414d99723a2208ac0a5002a045432a86ba822b029407a80150c56045435b86bb01b622fc4f48ad30a52047432b812315a216f40a689351fc6201c1e88745155a14dc0d88214829b06140c186b30cba0dac0f083610319045607a881b022a) (ReplayFast.packedGroup 6 0x35c0ff40a7802e09e45bd40958d321a2c0538095161603962978732812b07fc05380a901ae00f43388b0d01ca183404a8afe81cb2c3434b8626814f1a640b181591616029c57a40e397062e142018b02815300f432b8017007a02a433c40a7998e002201ec03d0d2e0394053869704f209b407140e5802e1a5c01e8b65012a18fc5be40a795fe025405340e38c7e2dba06ac0d501c62bf41368b5281c709cc3b140d5802e2c045ab826916c902d634b8454807b005c34b86ab007a18dc572826500e62d84160845480e7005c34b86ab043a01ca02fc20116b900f6306805f007a1814085809081570b2422a405f802e1a5c355805f002e02ac580827716ad02ae13c80170d2e1aac13a8afd00bf08741229005194100f601e805f002e1a5c25940a78c7e2c3204fc0171602104c5b9406581221a640328c0280bb120435486ab0122034463e88830a020174004817880bf008c02f4095802e09c41378b0080e73284122405f812206fc05a81bf002e1a5c240803d161a2df412883ef0c1a09b45b7403d8d2e05ea011c05f002e1a5c3558699048a09443b883cd08c2150200bc017013e024434b817b05f618ac5f140178d2e00f400b802308e22c3200bc023002e1a24039865919e62c340108f7680e7008c00b8697209618ec5c98b0d0e1e425416b80948047029c00b807300461a6404880ed01a2154c0634073802e029c7c386a900e602ac1f240738cb2005c03980910d2e1a641e285530819029e04880170d3203540718b8d0832029a071c0d501221a5c2018409172e18fc17d824508aa2d7206ac091002e1a6401180d51726101c2a98b9a81ab1a5c33a817a81a701cc0578568813f1a5c1508245013d034620e84131715031e5c38415173502d62b880af815e02d458240af87f6102458140ab9772119a053c553171d027e04f82a1002e1a5c34c873308aa2d7a04fc01703fd025604886a90d2e1a645cb8b0d07ee2e2c1e287c902c2014c312408b800e1db2011c69721d9005e00b802301160bcc17c83228117029c003837907061a5c12288af16862e9401182ed0d521aac61283010cc203fc00e8b13013e37c40a0819f1671008e0458697004618da045c0230d2e2b941bc8e85000e02541bc80230116045204ac6971199022e34480890116034c06a86510cd5008e0548095000e008a054c6970c75025604a810503b5029e17f801703b5008e17d869700462e9c8288b60814b017484f40958d2e18ec17d80950d2e091434b86270e49025682482db04be007c01a86970d32024431383cb0c762e2c58690c307fa2e4a048c0070f2a1b1c02286550122025404dc34b06d20074079800a8123026c048895a8137266450282a1012a291c4e686c70cae1954000801114ba28e42de86a302aa1304407891d1102229204ac9990d8e061c4428095003200941b483e706962d3c1c24095939a0c1448e86c714a21a5c048895b140a19540008a5d1472047c195886881230114363406981b6025c29440658a920c32030c3550df6289a02bc1571e9e2a1202ac7510eae025c7e089c2809b0094868403b8b7216f457440398016184420f8998806f27f455d85e91f5900ae3a28d5e804b0054003834b06d242fc8368209041a00946128c99002207cc433816f02ce174c5138eb3068a16bc24f80ab1dee095a012c20d04120da4836834b10ce0dbc0d5401b93c62af44b48365156d00561c0837b040a083418f8e88800f005401b801b000e0d44012823100c10096015862b004a00dc00d8007008a00ec44b402b8036001c0228d7e804b006c00380451dca00940158231003621dc00a8037000e3bdc1a88099096a0be408180fb070a3a1c1ab827f0e3a2044500402b800e006c02282ae804b005401b801b000e0d440308015006e006c0038ef7047e205438790951d0d005602a837900aa00dc00d80071dee0d4400a811705820b2423281ee802b001c1a8801b0c1e01541b68ef7008a005402b8039004a00ac2c08e890a46117c1d3815a8057006c012800706a2015c3078037008a1a5c00a83b30cc60e5c1ef82b709620f6a012c039000e0d4400d823f0462183c02a836b006e3bdc0228697002a18ac4e282c5004a0a0405085810e0a00ac33581d30b7e225c34a87f706063f4435b8502804b001c1a8801b00aa00dc11f89c5058a00e4120860f1dee0114067848f198a07741d9845d004a16741d08dd30e3e058c6b440258c56009201cc01b000e0d4402b8241047e01541ce860f06da0dac01b8ef7008a1a5c00a804d0c5627141628a690382038c24786670072058c45382d30c7a1a5406381b903a638b201cc1730072375c3158537014a225a01cc62b0a6e225c3fa860f012a00e2026c00706a208c402a860f06ae00dc331828114d209fc026405786f6015600d800706a2011400a805507520e145dd8099015d015600d80071dee019402b80550036001c00a816b0d6637742d081f1006e1c2403481170bd6029c2e1812880d3006c00380450a6e18ac44b87f71fa200dc11880a880cb001c17c82f30d6600dc14b4057800e0bcc3598ddd006e006c77b80450d2e00545dd85a101a207c40b98057201e13d403281171102119411490d3021210ca032c6970bc2046c38f40578036001c6ee8037008a1a5c0be84b901ed01562778552809b1adc2864037806e)) (q (ReplayFast.packedGroup 6 0x28439b40e1898603847d740d595ae1ae457580d500a903863508fb681ab00ec50e8ad715d229e4254817701aa24fa06bc0d115ae035606986551c6d034e56b8ae914f230b404f8a9b0046370404840d18afe0d4c02540c995ae1ae45758d25127e066c0648a9b010a26dc4fb8ab702623eb456b40c98696172c0128369174238e2049c3691c72006432a8ddd0125031e0988d3c812b0d4404a406d80da024205dc0bb1b7620ea004c00919b102ee0048d06816f002437440b58012202a057c009029d02ae00480b6815300247b240a780121b32052c00902f9027e00481b681370024737409580124332046c009058501e600483b480e70024284407180123a82032c0090235018e00486c480bf0024111405d80121a52027c0091f21012e00486ae8037006c4d3400f877e003a020c577004500ae0048f668047001c011802b159208ec4d5402393560104536802b15921df41d68e05159e008c50883070ede012a011c04114da00ac564877d075a01744d5802305f606f45628a8d009e126c18c812b041218a43c6808d0b46070a02ec9e70efa1b744d5802b159225b411e8bf90e961f2c182804114da0eb42c7876f0022194c566402b805638140228ace80571b7401186db0056015632b8010805725b45088041158a29b445c80230efa352c32a865f009e2a344d589e7159a0eac18386a3050616f46d28aab03b6197406588e106ae0154015405380123d7a020c0091ec2008e0118e050d6a008e0208023159e02ec56340238082008c02980071266279c5648a8d060a2b143be804f075e347202cc3b11a8a0f22029c0070082008c4f38ac900a60d4456485cb0efa176c536405392da279c11e8bf90e961f2c3be8629118a012e32a8acc8083008c0038acf008a00044998a8d026201144b686550cae2b3404d8011142216f4430403d808a0002011c0071355005e11480028013008c00b86ab007a002438782c8807b43bc011400980461c3c011816902be05c401e8091000e1aa435586990396010402580b516862c4c5af81a30d820022025c017163e2c8415480028083024401186970d321a2c4bd89650a660ebc5938b230a76014c84f853112d100f60b680238046024402084070a6e018c01e80170d321a2c399804b0a62016433c80e121b9016601180910082107429b86990e661a2c0318407009614c4032805c8097267c34c87330a56056459240418046010457b899f02b22bd2020c0230d321ccc280802300122bd4048814300822c0c34b86990802059c1d78afb0b62048a020c0230a6e1a5c34c868b0e66267c29880a515e9008e0118b0b00962c14048804116060fdc584803d015e19c458640418046010434b86270c762c32020c6970d32008c02090e9002e1a5c35580ab15f9010634b8699078a005c580803d08c2016433c83cb0c0a094457f826715f9008e03180170d2e1a64011848d0082012c5bc8b87071e01c47b7404b8096018a020c0630046024420780410096105404a404b8d32147c2a9404180c600f400b8679172a147c404402381221a5c34c802300f2024434b8699078a01ca011c091002e1aa434b8699179e008c04f83fd16ea01041398b5a8083005c1fe8b75007a103c5c684af0082012c03186970d3209b402f824508562da44258cad01ce0a84064824708fe317c5a581cd10a22c6a02fc01716ea09b402f8b68813f0244039c0d3007a19c4071405f85c201ca011c09f00be005c5ba827300462d6a02fc01716ea1a6434b86a9007a19e402f846b00b20f2c01a812104da2da202fc699002e2dd4048869707223124139805e813f02a40488409002e01945be827300462d8204acb9b00cb19c401e4063807a1a6434580a9012a024403180650a5a1ccc5c784090ce21b5a025c04b0826101c5c140658152018c0488095007a019433880d1018d0196032809501521a5c34c8f71071e01c6624807080cb018c04880950152124c01e80170d2e1aac34c8b79080e107404f8b7516fa0e3c287859501f20192031c0a7015200f400b86a90d2e1a3435586990d1605bc03183c50f92114c230856b0f0e154c0b581631ee20e3c84f85010396194c07c801f0f72065c06a8b4716ee2c84597881d1675035634c869700c61a2c0548787071e31247b8809500e309e413980d50c0e2d82031c091012a00f405480a701ae10540b786970d3201c4031807980f22992038c67116a1018e0b58091012a00f405480a701ae105435486ab00c619c40bc40638d161a643c381630122025405480a701ae105400b869700c62cbc59b826d0c76181c596406388821a642a985010d161e1c04880950152029c06b8415002e1aa479d86ff1fe21b7c33d8063163a2c5c236826d00e22c52031c0a9007a005c22b80630ce22df2031c0a703aa025407780630d2e09b413980e516c2196c06a40e58d2e410423f8b6316d611ec16640d782de005c34b869916e62d2406b84410aa6058c280816b16622c8c79d86ff0dbe19ec139826d16322d6423f8b6681af05bc5a481d5002e2dcc07886990d161e1c2a981630d0e14040b58b3102022c8c58c85ab0339029e04a80a7166a035c0b18b9881af024404a80a90d32104c203841d17122e445ce84810a1e383c06a40a78d321a2c0a180a701ca2e62053c0a7173a050c00b8b7b0d2e09b431d8b6d0c0e) (q (ReplayFast.packedGroup 6 0x2e32b80111822106c3a5803b0fae002c3088dde800f195c0088007020a039c00281070caa147401b40078cae3fa402880390caa0114005809100023d7432b801100e20eac003807d025e3a742f18e64800f00e432a80450016195c3088011006e16f400380e9216a03b2003c65700721954022800100e2024401b8dc1000e008a038c01101e203cc0a38255209604a42a987331d85001e04885450072195402280910756014404f80070e69014601c8655008a0244000803700a208d407280ed12ae03c418383ab1b8230a4011809f000d014632b801100721954022800104622f9413080911eba00dc06d807d025e1c745e8849b1d4a3a8c6e0855302a2024c01140398072001422a40398076195c00880390e961f2c3138f00807300ec01c86570022014430c806d9bde408406b40518cae00442dc80f50c3217543e287bd04d5011e1ee80908073195401b402b8936024200fc7591fa240846228096800b0d4417d8045004200ac10483a9003e00e42c58ceb020211cc2a0842b16e2001201cc0451505007e17d802104120d441d4839d008a007c01583c5012a011c048867900721ac431d855302d6058c32986030a02128c4618c5706ba1da40608113181a0b3c14580b28043011c00f804500760d4417d802101160f14025858100a219e423b80390c76154c32984cd006e145c0574051803e0114010808b00760bec32a80370b7619c42c58ceb04fe040432283cf07e9008602382fb008a0084036803900a20fd412880710ca618ec053407186a20084023804505f601b401c8051095a12bc16285411116321c5d0820514890146231804e8043007c1a882fb008a03e401a802104a232840fe807b0896077433c80710de1011e1a8804500a2011a036c01f0aa6222c03680a103b501b61a8804b0aee0bec02282c507ea0944036867908d201fc621406d803e154c44584af03b500e633c83eb00d9007e17d80450f76007c32a835105f601141b485cb0cae18ec2c58ceb103204041fa401f86a2172c5d0820d007206f417d80450a3633ac31d814d07ea02b400f8edc829b087c76e4039974232f40124007800e00e20a5c007216100ee003803a8037001c00d407d800e01f20a3c0070325050e0038e008103001c0404141800e0cca09ec00709b501ae003806a804f001c013413b800e054a09cc00709b904d600385328263001c4634067800e019a008c007002104be00389ba8253001c5434127800e3082090c007093d047e00387f2823b001c125411b800e41aa08cc0071089045e0038894822b001c477410f800e23a2086c0071579042e0038ab48213001c4d34107800e257a082c0071339040e0038a7e81ff001c53b40fd800e24f207dc007128903de003898a81eb001c4c340f3800e276a078c00712c903be003898081db001c4bb40eb800e2b8a074c00713e1039e0038a0681cb001c4aa40e3800e288a06bc00713850356003895081a7001c4ff40cb800e25a2030c007129900f60038902806f001c1af806115c200f451080d31546032c00e80368197001c06580450da5034e06580d3008a0a72069c007007a2884065834b0b9629f4030894306be25fc000808f01a62bc201ec29d000e00f44fe8ae101960d7c03080450cae00040088091154617a4351854501d20954011842306ae309201ec0070196035c06a803d15e1035e003835f00c22b8401b8aa28197001c01d829d000e0d7c32b8011083627f2030c00701ae032c473829d05f6079432f8a2700c203867f3847281af0a740038353185a2a8c4fe80d112fe29f4570835f0196288432b80111abe106c3a6803b0f3e33242bc80910e723fec01140d5800e192a069c34913f9032e14e8d25026502d61dc80fc8157131c01140518e1e42540289044814f084c048400998ba0022052c225004501de386802280ab027c01140398cba39b404980770072015417740938cae133c05590c28073000432b801100ee01544ce89a30072269a02ac00100aa3d7432b8131014a2a1c2a987331dbd01de0008657002205fc49589431242240c49785390b7a0c146d580738756024202ac5330d7a26ec0988d3f0bd100ee56b8e370caa00ec5748073143a01544db851d12f501ce01d897b0126195c53c802501a627dc00890d1127e1c8c24e808f11520914317403b809e0bec0398369168a434415a802515d215dc01d8bba80e7195457489f7136e2874183803b156e1904048807303d209fc04d84bd0cae2b5c008853f0b7a37f43d3875b0b0635c419640738cbe0bec1a888db1fce0b1403980770cba02d408e80a7014a154c0a3838a80ef236c7f38073127e0bec1a882c5012228740118df102ee07945138211019e040407d8e9518ae0294143407385f601841b684968077190446d81db019601cc06a8a1d007601dc06940d583b60bfc066886721a2195c168403b927e1904039802302ee03542c1803a81ab26dc183864100e6008c32b86b313ee00441ab86a30b7a408c46e875b12f61f5404c84c1153501ce46d81db0196197406b84cd0b2e3b4432b807311ae02de05b907081930da461e403b95ae155435c8aeb136e035406480930cae007474a8011156e27dc01d878081ab26dc56b86b915d6197c57488db143a0c1c06a80d1127e05dc32b80110076038455b81db05fe23744bd83511e66) (ReplayFast.packedGroup 6 0x1540a5825d01d1016600981bd00a2042c12980fc809303fc025804d1dee008406d830706a200a401b85bf0092004c0de80511002042c07e8427098605dc467855f04fe1ec43bf8749192d012602580ff06a200a4091804900420c9c00084b1023a01cc2a9873301763ca2024c04b06a2008419380db009a3bdc07f8123005200dc00086670962047403980490296016c213807b01763c9a024c307064e323c6148039007a012429b852f05a602f2026c02101b600a401b803b0c4601d2025c029006e008406d885d01d900a6330802d01b600a400a80210022186c00880db06a20004074813b00960e1417680590e961cbc026827a80b30004810804d8462159a025c351064e0d5c1bc83870ea63f443ac90211e8e01a2014c02100760c1c3308f990021005e2e08773002d0086010805900be0004016831d01de08d4025402180c6016402682f300520082031c00109f2002e005808280b3000427c40538082013a024c03d1b710076003801c807f08f41d8831b17aa1d343cf8058803b000401680d3002622ec002811f01d600740298dc6803b00e443340138026027c00e8001007e047200ec01d007f15ec024812b002637641d18001013200ec05c81391072049a00ec01300763f2404c80b3015e000419082d502720c8411e8d388027007472380010962047401f85510092390402883c30776004c6b185e700ca00dc03881b91e862a942138116802702640318013003a39041e1804900a21ab47e4803f1c8e000408e84b1098a368c68c8cd1196e090c0408db9017e0044035814103423892031c099007e024c0088cb71b1d004e00e8e410aa200fc7238001023a12c46c180631b0202546bb80131ab2019484a826f1ac901962a8803f0bce06e465f4063979a36040458d82807f0074024801d007e178c720403f807e0074723805f80020c8201fc05f007e00740008e4700c60c74032809901dd019608e84b1011e08d466f4063813200b202fc57d016500fe00e8e41003a15f472380991b45007604c805f003a13dc2f085e3196e1b8a00ec0011bd605642a885210dc605642a88fbd0ece131402f84f707763bcc09f8fc9013200e43348da30cc20edc01b803f003a018c0a18427015e1c0c27c405f82b213c427a85210bd617940008099018218f42628d8f00ca017c18940c18d5a15f402884f509e214842f587e3017f00c41878f9b043e1dd481740b9807602bc09c823d01720c6c35c830501d102e601d8237063a2f9c06940b599a20bc2059c001028502be00081268057431c01b4025804a03bc11a81030056038c025c00701a603ec608874b0e7e1cb4176804c805703bc11a80eb0206357c3a5873f0f1600543308011009603ec04782ad04fe0f7c212802b0899012e6af87450ea21d2c39f8749060e08d41a98c2d009622ec02d843501a60e1c1ab8329028a0e12056c115000e038c18e830704fe12d401b82e50892011405880ac80af0d540758aa901c60c741838103006e045477b8c2d14d2016c45d84c1084e08240698431015e004433480b10b06112402b810d03ae1ec43cd80731f3d02c63338a54815f17bc2de86a304aa10440b285ab0b4e38f2056c5bd0021029e05f83a302561ab405c85371d760d8c6d68172810f3264744801110a600da031c1070206041442e80e6804b047409b8024805f3f6405a40258c7e12c422a82451d2d001e1a7800700b6012a003c025000e00ba029c0870e66051c4ab4007800e04cc21286910cc61944014800100a60134842806305662b9422a8637048a338474b84450641018e00380290002037a017c5af005e014c026402f852a215c1a78e7f000e0da4433860108863774025806303660e9471083090a3205ca012c02f000e30b4012834f0266000409c804b10ce367c2d787b106061a443a483150ca2115411888350bd500be0038c2d004a00a4099800104fe04e409380531b3e01343d982ed0e7e0aac118823d0ace00ea014c001004d00962608119028e03c2003c36910ce014c02682f305f241a40008007089230b4090400790ce0d3c554802906d2013401290691bba28ac003802f0179028635c810c805f0d9c0f6802f0c3a0d1204fc00102f5008e01e8039004502461ea8090812f0f640484095880a0242049c6210121023625080908117107404840898a7e0242043c545012101fe2aa858080fb155426b407b8aaa10ea038c555087901b62aa819480d715540cb40238ada008a030c5730045016e2bc802280a315d4011403d899a008a016c66d00d500860008d8680331a8c7e0400b86a200b2003c84f0331001609c8001800e001436d8000800f0004003800b004a19cc868400b80021954010862d06d20d2c00c808d10cd001e000800b000e030a005c0070cf2197c32a83690c5a219c17f906d0161001e33a84370cbe001c65680250cea4342003c08701120322000c0050caa001c32b8011006e16f400580f501ee018409786a30616034401e800117a2011435888dd0c8a04f43ef8c250faa12fc084400180c2195c008807d0002189c08d82450c761242005c657002200dc2de800b0002189c01d813117e201b2022cc950d65002e00386570022002c07280ed01aa095435180d1026a01146b88422808b03c409a805b1f5a055406580398b2e008a005c657002216f4005851d01ad)))) (q (q (ReplayFast.packedGroup 5 0xfb400c40178042019c07d80e301d6000c45d81151dfe043400a8017096a05dc7e2820d0b62348a012c0ef063a08dc12d874b0e8a1d343ed87ad0e321e7c4568eff0aae00dc00a810c80430344001401f8eae13040bb84e3005500662a980471af1005e36a806b00da00cc26881250b3e14d402e86092185003601c800d0045005601c80a4800700a435c8002801b14f43594003802e14040018021064e0004081831d11760c1c0068037002a0064062803b19fa015c02d8815013600c401a807c8033005401480030042000418e88bb002e08247d4812b001a00dc0778283091201340ba8790802b005c00080031176008418e80150051003600b8001000622ec014831d0042003400ac11f1f51003601480030002005c010831d004a22ec3308011002a12fc08a8fa90256034c389803b00320d5c00686b31bba28ac06e81ed057a070a00cc0170002000c45d84bf063a0d4c014802101a60094054805b0cc2004400a871300763ea41c387531fa21e6400f9021013a08c405340178042000400b8351007e045418e810d0032005425a82f9070a0d5c0248473192229a2024c01706a2006400a8001007e045408684b505f20e141ab804f000622ec18e8103004200a407d811f00fe3c5c25d80c7007a00e43a585b3033e05d43c5844d084a018200cc0170042000401f831d060e040c00188bb064e00dc062803b1dee0d440698019019a033c17c81d906ae0124070805680930004001803f1176043418e8021064e03ec03f80c7007a00e40ba80b700c1006600b8021000200fc18e83070206000c45d8037018a00ec77b810d022a012407d807f1e2e00e43a286b301621d441ab801900210126000803f021a005c0108327015a015a01fc6b90051005e0008049027200a435c804b0336008418380030002040c08f80ef1176023c0288037002e00fc01d40518002040c02580ef011e0084141804d8146357a025c021060e00a400083210d7202cc0578115004a00dc6af87650e961d1417687db0eae39a41ab8e850d6611d40438038804b000401240498052000405040038052000400980a1185a001400184c30052161401083070002047404486b90166043c7c681770dfa1ec43db87b50f5e034c3a487a50ec21efc35287e906b60d646ab85b50a2a086c09681f70472024404b806e80070144027800100060c84059808f015d000e055805109fa01240018029000212c408e808902d6345a024c0af00020c840028021025601dc1d1811d08a21e243a48d5e80530004075804b009a3bdc01080db060e00a401b80ff009200442de80590246015421384c10fe203a202ac0db006e) (ReplayFast.packedGroup 3 0x5c35c8027002a03a4005801104ba00da00bc02d000d0056010814a801b005c00a83270042001c33680030286052c08881550e8a1d3402087570f3e003408584bf0e66138200bc8c9000d005635c8007800222ec0758015000e0c7403380d31f5a0434042801c802b008407d80e3000622ec18e801502aa014a00ac0e3063a0c1c010806701f603ac00188bb01de005401b8283002e3bfc086801902ee05248634019808200e4011803d008a1acc19d85b700b9005e45d80e3004203ec18e87a10e9e3c5a00ac003117603ac071802101f6019c012803b01de0c742e086610452004400b8797003e0054020810d03ae)) (q (ReplayFast.packedGroup 2 0x1d3c7ae82450c7e39e409780750086038c072808d0cdd00263308007800e0014000800301b215ec1de83b30d1e00245fd4007800a00045728637000615ec0278455048a04e4008803b0836034c008803b0b72000c002857b009e004c12c812b035e0fc474980470035001600280070cda003427c80070cda) (q (ReplayFast.packedGroup 1 0xc004800d004e002a006c57b009e220405a82f1062e00bc5d5807909d2003a005c009006e000c002857b009e115401d800102f622c43e387e50f9e) (ReplayFast.packedGroup 0 0x280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33370 : (runProg 6 (evenMask 217) (s33370,get4 s33370 0) p33370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h90 h92 h96 h100 h112 h118 h119 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u55 := (R u119 Z2825 119)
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
  have good : Claims4 f s33370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z785 76),(R Z5522 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1824,Z6781,Z1824,Z1824⟩,⟨Z2643,Z7326,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4504 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R Z5754 u112 112),Z1028,Z1028⟩,⟨(R u71 Z2010 71),Z6872,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7517,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4945 u90 90) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u84 84),Z5986,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2189,Z7010,Z2189,Z2189⟩,⟨Z3425,Z7719,Z3425,Z3425⟩⟩,⟨⟨Z628,(R Z5310 u124 124),Z628,Z628⟩,⟨(R u96 (R u92 Z1644 92) 96),Z6594,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R Z2396 u112 112),Z7163,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5582 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1842,Z6801,Z1842,Z1842⟩,⟨(R u20 Z2676 20),Z7384,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z289,(R Z4583 u124 124),Z289,Z289⟩,⟨Z1076,Z5783,Z1076,Z1076⟩,⟨Z2047,Z6894,Z2047,Z2047⟩,⟨(R u57 Z3032 57),Z7572,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5010 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z6126,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2222,Z7048,Z2222,Z2222⟩,⟨Z3471,Z7799,Z3471,Z3471⟩⟩,⟨⟨Z657,(R (R Z5375 u90 90) u112 112),Z657,Z657⟩,⟨Z1706,Z6714,Z1706,Z1706⟩,⟨(R Z2449 u112 112),Z7202,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4248 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R Z5676 u100 100),Z909,Z909⟩,⟨Z1924,Z6821,Z1924,Z1924⟩,⟨Z2719,Z7428,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R Z4654 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),(R Z5818 u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7613,Z3321,Z3321⟩⟩,⟨⟨(R Z491 u90 90),(R Z5049 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1495 u125 125),Z6286,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2248,Z7075,Z2248,Z2248⟩,⟨Z3534,Z7834,Z3534,Z3534⟩⟩,⟨⟨Z696,(R Z5428 u91 91),Z696,Z696⟩,⟨Z1757,Z6735,Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z7241,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z4362 u91 91) u124 124),Z88,Z88⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5710 u112 112),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1963,Z6852,Z1963,Z1963⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7481,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4702 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5848 u112 112) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6957,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z7673,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z581 76),(R Z5270 u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6394,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2323,Z7121,Z2323,Z2323⟩,Z3596⟩,⟨⟨(R u71 Z733 71),(R Z5476 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1777,Z6756,Z1777,Z1777⟩,⟨Z2596,Z7285,Z2596,Z2596⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3899,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u76 Z796 76) 96),(R Z5544 u112 112),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1828,Z6786,Z1828,Z1828⟩,⟨(R u119 Z2651 119),Z7341,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4518,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z5761 u112 112),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z6878,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z7533,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4956 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),Z6010,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z7018,Z2198,Z2198⟩,⟨Z3441,Z7725,Z3441,Z3441⟩⟩,⟨⟨Z637,(R (R Z5333 u90 90) u112 112),Z637,Z637⟩,⟨(R u1 Z1663 1),Z6618,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z7174,Z2408,Z2408⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z5656 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6806,Z1893,Z1893⟩,⟨(R u20 Z2682 20),Z7398,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z293,(R Z4614 u124 124),Z293,Z293⟩,⟨Z1088,Z5793,Z1088,Z1088⟩,⟨Z2054,Z6898,Z2054,Z2054⟩,⟨(R u126 Z3205 126),Z7581,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,Z5017,Z436,Z436⟩,⟨Z1461,Z6162,Z1461,Z1461⟩,⟨Z2230,Z7056,Z2230,Z2230⟩,⟨Z3503,Z7808,Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5390 u90 90) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1720,Z6718,Z1720,Z1720⟩,⟨Z2463,Z7209,Z2463,Z2463⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4305 u90 90) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5687 u100 100) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,Z6830,Z1937,Z1937⟩,⟨(R (R Z2744 u54 54) u61 61),Z7441,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4662 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),(R Z5826 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),Z6934,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7618,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5201 u90 90) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1499 u125 125),Z6318,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,Z7082,Z2256,Z2256⟩,⟨Z3566,Z7844,Z3566,Z3566⟩⟩,⟨⟨Z702,(R (R (R Z5447 u91 91) u100 100) u112 112),Z702,Z702⟩,⟨(R Z1761 u100 100),Z6741,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2551 121),Z7258,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),(R Z5723 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1973 u118 118),Z6858,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7494,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4721 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5858 u124 124),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2166,Z6965,Z2166,Z2166⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R Z5283 u124 124),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6422,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2336,Z7138,Z2336,Z2336⟩,Z3610⟩,⟨⟨(R u71 Z742 71),(R (R Z5488 u91 91) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z6760,Z1791,Z1791⟩,⟨Z2610,Z7295,Z2610,Z2610⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3947 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5564 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z6790,Z1832,Z1832⟩,⟨Z2666,Z7364,Z2666,Z2666⟩⟩,⟨⟨Z268,(R Z4546 u124 124),Z268,Z268⟩,⟨Z1056,(R Z5769 u112 112),Z1056,Z1056⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6885,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z2962 121),Z7548,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4967 u100 100),Z387,Z387⟩,⟨(R u121 Z1280 121),Z6042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,Z7023,Z2208,Z2208⟩,⟨Z3447,Z7771,Z3447,Z3447⟩⟩,⟨⟨Z646,(R (R Z5354 u90 90) u100 100),Z646,Z646⟩,⟨(R u65 Z1692 65),Z6642,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z7182,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4196 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R Z5665 u100 100) u112 112),Z864,Z864⟩,⟨Z1902,Z6811,Z1902,Z1902⟩,⟨(R u20 Z2686 20),Z7405,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z297,(R Z4624 u112 112),Z297,Z297⟩,⟨Z1103,(R Z5798 u112 112),Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u112 112),Z6912,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7586,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z459,(R Z5029 u112 112),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),Z6202,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2239 u123 123),Z7062,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩,⟨⟨Z684,(R (R Z5399 u90 90) u112 112),Z684,Z684⟩,⟨Z1729,Z6724,Z1729,Z1729⟩,⟨(R u64 Z2473 64),Z7219,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4330 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z922 20),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6834,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7461,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4667 u112 112) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5838 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6940,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z7623,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5220 u91 91) u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6342,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u76 Z2272 76),Z7096,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3572⟩,⟨⟨(R u7 Z710 7),(R (R Z5462 u91 91) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6745,Z1765,Z1765⟩,⟨Z2576,Z7267,Z2576,Z2576⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z980 20),(R Z5733 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,Z6863,Z1977,Z1977⟩,⟨(R u119 Z2910 119),Z7499,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4922 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u32 32),(R Z5869 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2175,Z6983,Z2175,Z2175⟩,⟨Z3388,Z7708,Z3388,Z3388⟩⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R Z5293 u112 112),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R u127 Z1595 127),Z6470,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2346 u125 125),Z7148,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5492 u91 91) u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u100 100),Z6767,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2616,Z7301,Z2616,Z2616⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z5569 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,Z6795,Z1836,Z1836⟩,⟨(R u20 Z2670 20),Z7377,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z285,Z4558,Z285,Z285⟩,⟨Z1072,Z5776,Z1072,Z1072⟩,⟨Z2035,Z6889,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7562,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4997 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6070,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2216,Z7029,Z2216,Z2216⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩,⟨⟨Z651,(R (R (R Z5361 u90 90) u100 100) u124 124),Z651,Z651⟩,⟨(R u65 Z1700 65),Z6690,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2441 127),Z7194,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4228 u112 112),Z35,Z35⟩,⟨(R u20 Z878 20),(R (R Z5670 u100 100) u124 124),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1920,Z6815,Z1920,Z1920⟩,⟨(R (R Z2715 u84 84) u100 100),Z7416,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4644 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R Z5809 u124 124),Z1110,Z1110⟩,⟨(R (R Z2081 u100 100) u112 112),Z6923,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7607,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5038 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1484,Z6238,Z1484,Z1484⟩,⟨Z2243,Z7069,Z2243,Z2243⟩,⟨Z3524,Z7825,Z3524,Z3524⟩⟩,⟨⟨Z689,(R (R Z5410 u90 90) u124 124),Z689,Z689⟩,⟨Z1744,Z6729,Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z7223,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4344 u91 91) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,(R Z5699 u100 100),Z930,Z930⟩,⟨Z1955,Z6848,Z1955,Z1955⟩,⟨(R u119 Z2857 119),Z7470,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4687 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5843 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6947,Z2136,Z2136⟩,⟨Z3355,Z7654,Z3355,Z3355⟩⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R (R Z5251 u100 100) u112 112),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨Z1564,Z6370,Z1564,Z1564⟩,⟨(R (R Z2316 u46 46) u61 61),Z7102,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u7 Z719 7),(R Z5470 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,Z6750,Z1770,Z1770⟩,⟨(R (R Z2585 u54 54) u58 58),Z7275,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4486 u100 100) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z989 20),(R Z5741 u124 124),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1990 7),Z6867,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7510,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4933,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1222 96),Z5966,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2185,Z6987,Z2185,Z2185⟩,⟨Z3415,Z7714,Z3415,Z3415⟩⟩,⟨⟨Z620,Z5300,Z620,Z620⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6518,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u126 Z2384 126),Z7154,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5500 u91 91),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1820,Z6774,Z1820,Z1820⟩,⟨(R Z2638 u55 55),Z7308,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z787 96),(R (R Z5525 u100 100) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1825,Z6782,Z1825,Z1825⟩,⟨(R u119 Z2645 119),Z7330,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4506 u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5755,Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z6874,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7518,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4950 u90 90) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,⟨Z2193,Z7011,Z2193,Z2193⟩,⟨Z3427,Z7720,Z3427,Z3427⟩⟩,⟨⟨Z629,(R (R (R Z5320 u90 90) u91 91) u112 112),Z629,Z629⟩,⟨(R u96 (R u92 Z1649 92) 96),Z6602,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2401,Z7165,Z2401,Z2401⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4086,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z5584 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1844,Z6802,Z1844,Z1844⟩,⟨(R u20 Z2679 20),Z7386,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z290,(R Z4584 u124 124),Z290,Z290⟩,⟨Z1077,(R Z5784 u124 124),Z1077,Z1077⟩,⟨Z2048,Z6895,Z2048,Z2048⟩,⟨(R u57 Z3033 57),Z7573,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5012,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z6138,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2224,Z7053,Z2224,Z2224⟩,⟨Z3472,Z7800,Z3472,Z3472⟩⟩,⟨⟨Z663,(R (R Z5380 u90 90) u124 124),Z663,Z663⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨Z2459,Z7203,Z2459,Z2459⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4254 u90 90) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5678 u100 100) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z6822,Z1925,Z1925⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7436,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4658 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R Z5820 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),Z6928,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z7614,Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z5052 u124 124),Z493,Z493⟩,⟨(R Z1496 u125 125),Z6294,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2250,Z7076,Z2250,Z2250⟩,⟨Z3550,Z7835,Z3550,Z3550⟩⟩,⟨⟨Z699,(R (R Z5429 u91 91) u124 124),Z699,Z699⟩,⟨Z1758,Z6737,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z7242,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4363 u91 91) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),Z5714,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1965,Z6854,Z1965,Z1965⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7484,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4704 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5850 u112 112) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6960,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3376,Z7674,Z3376,Z3376⟩⟩,⟨⟨(R u92 (R u76 Z582 76) 92),Z5273,(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R Z1579 u63 63),Z6402,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2325,Z7122,Z2325,Z2325⟩,Z3606⟩,⟨⟨(R u71 Z736 71),(R (R Z5479 u91 91) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,Z6757,Z1787,Z1787⟩,⟨Z2602,Z7288,Z2602,Z2602⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3915 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 Z798 96),Z5545,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1829,Z6787,Z1829,Z1829⟩,⟨(R u119 Z2652 119),Z7346,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4524,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5765,Z1049,Z1049⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6879,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u121 Z2952 121),Z7539,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4959 u91 91) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z6014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,Z7019,Z2202,Z2202⟩,⟨Z3443,Z7728,Z3443,Z3443⟩⟩,⟨⟨Z638,(R (R Z5338 u90 90) u124 124),Z638,Z638⟩,⟨(R u1 Z1666 1),Z6622,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,Z7177,Z2412,Z2412⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4114 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5657 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6807,Z1894,Z1894⟩,⟨Z2683,Z7399,Z2683,Z2683⟩⟩,⟨⟨Z294,(R Z4615 u124 124),Z294,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5794 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,Z6899,Z2055,Z2055⟩,⟨(R u126 Z3206 126),Z7582,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,(R Z5019 u124 124),Z440,Z440⟩,⟨Z1464,Z6178,Z1464,Z1464⟩,⟨Z2233,Z7059,Z2233,Z2233⟩,⟨Z3505,Z7809,Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5395 u90 90) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,Z6719,Z1723,Z1723⟩,⟨(R u64 Z2464 64),Z7210,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4306 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R (R Z5688 u100 100) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6831,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u119 Z2757 119),Z7442,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4663 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5830 u124 124),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6937,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3327,Z7619,Z3327,Z3327⟩⟩,⟨⟨(R Z518 u12 12),(R Z5205 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6322,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2259,Z7088,Z2259,Z2259⟩,⟨Z3568,Z7849,Z3568,Z3568⟩⟩,⟨⟨Z704,(R (R Z5449 u91 91) u100 100),Z704,Z704⟩,⟨(R Z1762 u100 100),Z6742,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2556,Z7259,Z2556,Z2556⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4396 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z974 20),Z5729,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1974 u118 118),Z6859,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2874 119),Z7495,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4722 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5860 u124 124),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2167,Z6966,Z2167,Z2167⟩,⟨Z3384,Z7705,Z3384,Z3384⟩⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5285 u112 112),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z6426,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R Z2342 u125 125),Z7139,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R (R Z5489 u91 91) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,Z6762,Z1808,Z1808⟩,⟨(R Z2611 u118 118),Z7298,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5566 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6791,Z1833,Z1833⟩,⟨Z2667,Z7370,Z2667,Z2667⟩⟩,⟨⟨Z269,(R Z4547 u124 124),Z269,Z269⟩,⟨Z1058,(R Z5770 u112 112),Z1058,Z1058⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7550,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4977 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6046,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2209,Z7024,Z2209,Z2209⟩,⟨Z3449,Z7772,Z3449,Z3449⟩⟩,⟨⟨Z647,(R (R (R Z5356 u90 90) u100 100) u112 112),Z647,Z647⟩,⟨(R u65 Z1694 65),Z6646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),Z7183,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4208 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z866 20),(R Z5666 u100 100),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1905,Z6812,Z1905,Z1905⟩,⟨Z2693,Z7406,Z2693,Z2693⟩⟩,⟨⟨Z298,Z4632,Z298,Z298⟩,⟨Z1105,(R Z5799 u112 112),Z1105,Z1105⟩,⟨(R (R Z2078 u100 100) u112 112),Z6918,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7599,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5034 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1475,Z6206,Z1475,Z1475⟩,⟨(R Z2240 u123 123),Z7063,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3519,Z7820,Z3519,Z3519⟩⟩,⟨⟨Z685,(R (R Z5400 u90 90) u112 112),Z685,Z685⟩,⟨Z1732,Z6725,Z1732,Z1732⟩,⟨(R u64 Z2474 64),Z7220,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4332 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z924 20),(R Z5693 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1951,Z6835,Z1951,Z1951⟩,⟨(R u119 Z2852 119),Z7463,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4668 u112 112) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5839 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6941,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u91 91),(R Z5228 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6350,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7099,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3574⟩,⟨⟨(R u7 Z713 7),(R Z5464 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1766,Z6746,Z1766,Z1766⟩,⟨(R (R Z2581 u54 54) u58 58),Z7268,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨Z141,(R Z4469 u100 100),Z141,Z141⟩,⟨(R u20 Z982 20),(R Z5734 u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2911 119),Z7501,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4925 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1210 96),Z5954,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2177,Z6984,Z2177,Z2177⟩,⟨Z3390,Z7710,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z594 76),(R Z5294 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z6502,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R Z2347 u125 125),Z7150,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨(R u71 Z751 71),(R Z5494 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u100 100),Z6771,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2623,Z7302,Z2623,Z2623⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R (R Z5570 u112 112) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1837,Z6798,Z1837,Z1837⟩,⟨(R u20 Z2673 20),Z7378,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z286,(R Z4562 u112 112),Z286,Z286⟩,⟨Z1073,(R Z5777 u124 124),Z1073,Z1073⟩,⟨Z2041,Z6890,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7567,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4998 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6074,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2217,Z7032,Z2217,Z2217⟩,⟨Z3458,Z7785,Z3458,Z3458⟩⟩,⟨⟨Z652,(R (R Z5366 u90 90) u112 112),Z652,Z652⟩,⟨(R u65 Z1701 65),Z6694,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2443 127),Z7195,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z879 20),(R (R Z5673 u100 100) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1921,Z6816,Z1921,Z1921⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),Z7417,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4650 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,(R Z5812 u124 124),Z1113,Z1113⟩,⟨(R (R Z2082 u100 100) u112 112),Z6924,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3317,Z7608,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z477 76),(R Z5039 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1485,Z6250,Z1485,Z1485⟩,⟨Z2244,Z7070,Z2244,Z2244⟩,⟨Z3528,Z7827,Z3528,Z3528⟩⟩,⟨⟨Z692,(R (R Z5413 u90 90) u124 124),Z692,Z692⟩,⟨Z1746,Z6731,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z7225,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4350 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R Z5700 u100 100) u124 124),Z943,Z943⟩,⟨Z1957,Z6849,Z1957,Z1957⟩,⟨(R u119 Z2858 119),Z7471,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4688 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5844 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2138,Z6948,Z2138,Z2138⟩,⟨Z3359,Z7661,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5256 u100 100) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1565,Z6374,Z1565,Z1565⟩,⟨(R (R Z2318 u46 46) u61 61),Z7103,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R u7 Z720 7),(R (R Z5471 u91 91) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,Z6751,Z1771,Z1771⟩,⟨(R (R Z2586 u54 54) u58 58),Z7276,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨Z194,(R (R Z4487 u100 100) u112 112),Z194,Z194⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5745 u124 124),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1992 7),Z6869,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7514,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4935 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1223 96),Z5970,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2186,Z6990,Z2186,Z2186⟩,⟨Z3417,Z7715,Z3417,Z3417⟩⟩,⟨⟨Z621,(R Z5301 u124 124),Z621,Z621⟩,⟨(R u96 (R u92 Z1638 92) 96),Z6522,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u126 Z2391 126),Z7155,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨(R Z780 u12 12),(R (R Z5501 u91 91) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1821,Z6777,Z1821,Z1821⟩,⟨(R Z2639 u55 55),Z7314,(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u76 Z790 76) 96),(R (R Z5530 u100 100) u124 124),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1826,Z6784,Z1826,Z1826⟩,⟨(R u119 Z2646 119),Z7337,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4508 u100 100) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z5758,Z1044,Z1044⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6875,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2947 57),Z7520,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4954 u91 91) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z6002,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z7016,Z2194,Z2194⟩,⟨Z3428,Z7721,Z3428,Z3428⟩⟩,⟨⟨Z631,(R (R Z5322 u90 90) u91 91),Z631,Z631⟩,⟨(R (R u96 Z1656 96) u128 128),Z6610,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2402,Z7168,Z2402,Z2402⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4094 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5653 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,⟨Z2680,Z7390,Z2680,Z2680⟩⟩,⟨⟨Z291,Z4590,Z291,Z291⟩,⟨Z1079,(R Z5786 u124 124),Z1079,Z1079⟩,⟨Z2049,Z6896,Z2049,Z2049⟩,⟨(R u57 Z3034 57),Z7574,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5014 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z6142,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,Z7054,Z2226,Z2226⟩,⟨Z3473,Z7801,Z3473,Z3473⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5383 u90 90) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1714,Z6716,Z1714,Z1714⟩,⟨Z2461,Z7204,Z2461,Z2461⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4286 u90 90) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5680 u100 100) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,Z6823,Z1928,Z1928⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7437,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4660 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u118 118),(R (R Z5821 u112 112) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2112 121),Z6932,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3324,Z7615,Z3324,Z3324⟩⟩,⟨⟨Z509,(R Z5054 u124 124),Z509,Z509⟩,⟨(R Z1497 u125 125),Z6298,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2253,Z7077,Z2253,Z2253⟩,⟨Z3563,Z7838,Z3563,Z3563⟩⟩,⟨⟨Z700,(R (R Z5444 u91 91) u100 100),Z700,Z700⟩,⟨(R Z1759 u100 100),Z6739,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2542 121),Z7244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4364 u91 91) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),(R Z5715 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1968,Z6856,Z1968,Z1968⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7489,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z334,(R Z4715 u124 124),Z334,Z334⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5854,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6963,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3378,Z7676,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z583 76),(R Z5275 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u96 Z1581 96),Z6406,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2330,Z7123,Z2330,Z2330⟩,Z3608⟩,⟨⟨(R u71 Z739 71),(R (R Z5481 u91 91) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,Z6758,Z1788,Z1788⟩,⟨(R Z2607 u118 118),Z7293,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z5549 u124 124),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1830,Z6788,Z1830,Z1830⟩,⟨(R u119 Z2658 119),Z7347,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z247,(R Z4526 u112 112),Z247,Z247⟩,⟨Z1051,(R Z5766 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6881,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z7541,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4961 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),Z6022,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z7020,Z2204,Z2204⟩,⟨Z3445,Z7769,Z3445,Z3445⟩⟩,⟨⟨Z641,(R (R Z5352 u90 90) u100 100),Z641,Z641⟩,⟨(R u1 Z1672 1),Z6634,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z7179,Z2423,Z2423⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4115 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z5661 u100 100) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z6809,Z1897,Z1897⟩,⟨(R u20 Z2684 20),Z7400,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z295,(R Z4616 u124 124),Z295,Z295⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5796 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2059,Z6909,Z2059,Z2059⟩,⟨(R u126 Z3209 126),Z7583,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z446,(R Z5022 u112 112),Z446,Z446⟩,⟨(R (R Z1469 u30 30) u61 61),Z6182,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2236 u123 123),Z7060,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3509,Z7810,Z3509,Z3509⟩⟩,⟨⟨Z680,(R (R Z5397 u90 90) u112 112),Z680,Z680⟩,⟨Z1724,Z6720,Z1724,Z1724⟩,⟨(R u64 Z2471 64),Z7213,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4307 u90 90) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5689 u100 100) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6832,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2758 119),Z7454,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4664 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5833 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6938,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3328,Z7620,Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z5206 u90 90) u124 124),Z519,Z519⟩,⟨(R u126 Z1535 126),Z6326,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2264 u12 12),Z7089,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3569⟩,⟨⟨Z705,(R (R (R Z5452 u91 91) u100 100) u124 124),Z705,Z705⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,⟨Z2560,Z7265,Z2560,Z2560⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z976 20),(R Z5730 u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1975 u118 118),Z6860,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2878,Z7496,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),(R Z4723 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5864 u124 124),Z1182,Z1182⟩,⟨Z2171,Z6969,Z2171,Z2171⟩,⟨Z3385,Z7706,Z3385,Z3385⟩⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z5290 u124 124),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z6438,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R Z2344 u125 125),Z7145,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R (R Z5490 u91 91) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u100 100),Z6764,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2612 u118 118),Z7299,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3963,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5567 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6793,Z1834,Z1834⟩,⟨Z2668,Z7371,Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z4548 u124 124),Z270,Z270⟩,⟨Z1064,(R Z5771 u112 112),Z1064,Z1064⟩,⟨Z2031,Z6887,Z2031,Z2031⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7557,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4992 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6050,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2210,Z7025,Z2210,Z2210⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩,⟨⟨Z649,(R (R Z5358 u90 90) u100 100),Z649,Z649⟩,⟨(R u65 Z1695 65),Z6674,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z7191,Z2438,Z2438⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4226 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z875 20),(R Z5668 u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1914,Z6813,Z1914,Z1914⟩,⟨(R (R Z2713 u100 100) u124 124),Z7412,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4642 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1107,(R (R Z5800 u112 112) u124 124),Z1107,Z1107⟩,⟨(R Z2079 u100 100),Z6919,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7605,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5036 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1478,Z6222,Z1478,Z1478⟩,⟨(R Z2241 u123 123),Z7064,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3521,Z7823,Z3521,Z3521⟩⟩,⟨⟨Z686,(R (R (R Z5401 u90 90) u112 112) u124 124),Z686,Z686⟩,⟨Z1738,Z6726,Z1738,Z1738⟩,⟨(R Z2476 u46 46),Z7221,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4340 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z926 20),(R Z5695 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1952,Z6836,Z1952,Z1952⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7466,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4674,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5840 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6942,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z573 76),(R Z5233 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),Z6354,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,Z7100,Z2295,Z2295⟩,Z3579⟩,⟨⟨(R u7 Z714 7),(R (R Z5466 u91 91) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1767,Z6748,Z1767,Z1767⟩,⟨(R (R Z2582 u54 54) u58 58),Z7270,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3787⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4474 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z983 20),(R Z5735 u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1984 7),Z6865,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2914 119),Z7503,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u7 Z342 7),Z4927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5958,Z1212,Z1212⟩,⟨Z2180,Z6985,Z2180,Z2180⟩,⟨Z3412,Z7712,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z5295 u112 112),Z599,Z599⟩,⟨(R u96 Z1634 96),Z6506,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2380 126),Z7152,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨Z758,(R Z5496 u91 91),Z758,Z758⟩,⟨Z1817,Z6772,Z1817,Z1817⟩,⟨(R Z2635 u55 55),Z7303,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4062 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5575 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,Z6799,Z1838,Z1838⟩,⟨Z2674,Z7380,Z2674,Z2674⟩⟩,⟨⟨Z287,(R Z4564 u112 112),Z287,Z287⟩,⟨Z1074,Z5780,Z1074,Z1074⟩,⟨Z2042,Z6892,Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7570,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5000 u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6094,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2219,Z7046,Z2219,Z2219⟩,⟨Z3469,Z7792,Z3469,Z3469⟩⟩,⟨⟨Z653,(R (R Z5371 u90 90) u124 124),Z653,Z653⟩,⟨(R u65 Z1703 65),Z6702,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2444 127),Z7196,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4246 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z5674 u100 100),Z882,Z882⟩,⟨Z1922,Z6818,Z1922,Z1922⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),Z7418,(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4651 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R Z5814 u124 124),Z1114,Z1114⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,⟨Z3318,Z7610,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5040 u112 112) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1487,Z6266,Z1487,Z1487⟩,⟨Z2245,Z7073,Z2245,Z2245⟩,⟨Z3530,Z7828,Z3530,Z3530⟩⟩,⟨⟨Z693,(R (R Z5415 u90 90) u124 124),Z693,Z693⟩,⟨Z1755,Z6732,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z7232,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4352 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5703 u100 100) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1959,Z6850,Z1959,Z1959⟩,⟨(R u127 (R u119 Z2859 119) 127),Z7472,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4696,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5845 u112 112) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6953,Z2151,Z2151⟩,⟨Z3372,Z7668,Z3372,Z3372⟩⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z5261 u112 112),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R Z1574 u32 32),Z6382,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7105,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3594⟩,⟨⟨(R u7 Z722 7),(R (R Z5474 u91 91) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z6752,Z1773,Z1773⟩,⟨Z2589,Z7278,Z2589,Z2589⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4488 u100 100) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5748 u124 124),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1995 7),Z6870,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7515,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4940 u90 90) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5974,Z1224,Z1224⟩,⟨Z2187,Z7003,Z2187,Z2187⟩,⟨Z3422,Z7716,Z3422,Z3422⟩⟩,⟨⟨Z623,(R Z5305 u124 124),Z623,Z623⟩,⟨(R u96 Z1640 96),Z6526,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2393 126),Z7156,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3653⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5504 u91 91) u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1822,Z6779,Z1822,Z1822⟩,⟨(R u119 Z2640 119),Z7320,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R Z5540 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1827,Z6785,Z1827,Z1827⟩,⟨Z2649,Z7339,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4516,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5759 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6876,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7532,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4955 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z6006,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z7017,Z2196,Z2196⟩,⟨Z3430,Z7723,Z3430,Z3430⟩⟩,⟨⟨Z635,(R (R (R Z5325 u90 90) u91 91) u124 124),Z635,Z635⟩,⟨Z1659,Z6614,Z1659,Z1659⟩,⟨Z2403,Z7173,Z2403,Z2403⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4096 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5655 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6804,Z1879,Z1879⟩,⟨(R u20 Z2681 20),Z7393,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z292,(R Z4594 u112 112),Z292,Z292⟩,⟨Z1082,(R Z5789 u112 112),Z1082,Z1082⟩,⟨Z2052,Z6897,Z2052,Z2052⟩,⟨(R (R Z3095 u28 28) u58 58),Z7576,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z5016,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6154,Z1447,Z1447⟩,⟨Z2228,Z7055,Z2228,Z2228⟩,⟨Z3501,Z7803,Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5388 u90 90) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1715,Z6717,Z1715,Z1715⟩,⟨(R u64 Z2462 64),Z7208,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4288 u90 90) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R Z5685 u100 100) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z6824,Z1931,Z1931⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7438,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4661 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),Z5825,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),Z6933,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,Z7616,Z3325,Z3325⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5196 u90 90) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1498 u125 125),Z6306,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2254,Z7078,Z2254,Z2254⟩,⟨Z3564,Z7843,Z3564,Z3564⟩⟩,⟨⟨Z701,(R (R Z5445 u91 91) u100 100),Z701,Z701⟩,⟨(R Z1760 u100 100),Z6740,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),Z7246,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),(R Z5718 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1971 u118 118),Z6857,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7490,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4716 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5855 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z6964,Z2164,Z2164⟩,⟨Z3380,Z7683,Z3380,Z3380⟩⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R Z5278 u112 112),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,⟨(R u96 Z1582 96),Z6418,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2334,Z7126,Z2334,Z2334⟩,Z3609⟩,⟨⟨(R u71 Z740 71),(R (R Z5486 u91 91) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,Z6759,Z1790,Z1790⟩,⟨(R Z2608 u118 118),Z7294,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3939,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z5557 u124 124),Z811,Z811⟩,⟨Z1831,Z6789,Z1831,Z1831⟩,⟨(R Z2663 u123 123),Z7350,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z267,(R Z4528 u112 112),Z267,Z267⟩,⟨Z1054,(R Z5768 u112 112),Z1054,Z1054⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6884,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z2961 121),Z7547,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,(R (R Z4964 u91 91) u124 124),Z386,Z386⟩,⟨(R u121 Z1279 121),Z6030,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z7022,Z2207,Z2207⟩,⟨Z3446,Z7770,Z3446,Z3446⟩⟩,⟨⟨Z644,(R (R Z5353 u90 90) u100 100),Z644,Z644⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u63 63),Z7180,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5663 u100 100),Z859,Z859⟩,⟨Z1899,Z6810,Z1899,Z1899⟩,⟨(R u20 Z2685 20),Z7404,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z296,(R Z4622 u112 112),Z296,Z296⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5797 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2072,Z6911,Z2072,Z2072⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7584,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z457,(R Z5027 u124 124),Z457,Z457⟩,⟨(R (R Z1470 u30 30) u61 61),Z6190,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2238 u123 123),Z7061,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3512,Z7813,Z3512,Z3512⟩⟩,⟨⟨Z682,(R (R Z5398 u90 90) u112 112),Z682,Z682⟩,⟨Z1726,Z6723,Z1726,Z1726⟩,⟨Z2472,Z7216,Z2472,Z2472⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4308 u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z919 20),(R (R Z5690 u100 100) u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6833,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2761 119),Z7455,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4666 u112 112) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5835 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6939,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z7621,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5215 u91 91) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u126 Z1536 126),Z6330,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2267 u12 12),Z7090,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3570⟩,⟨⟨(R u7 Z707 7),(R (R Z5457 u91 91) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u100 100),Z6744,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2563,Z7266,Z2563,Z2563⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4415 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z977 20),(R Z5732 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1976 u118 118),Z6861,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2901 u54 54) u55 55),Z7497,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4724 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1195 20),(R Z5866 u124 124),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2173,Z6976,Z2173,Z2173⟩,⟨Z3386,Z7707,Z3386,Z3386⟩⟩,⟨⟨(R u92 (R u76 Z591 76) 92),(R Z5292 u112 112),(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u127 Z1594 127),Z6442,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2345 u125 125),Z7147,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R (R Z5491 u91 91) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z6766,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,Z7300,Z2613,Z2613⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3967 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R Z5568 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,Z6794,Z1835,Z1835⟩,⟨Z2669,Z7372,Z2669,Z2669⟩⟩,⟨⟨Z271,Z4554,Z271,Z271⟩,⟨Z1070,(R (R Z5772 u112 112) u124 124),Z1070,Z1070⟩,⟨Z2032,Z6888,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7559,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4995 u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6058,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2212,Z7027,Z2212,Z2212⟩,⟨Z3454,Z7780,Z3454,Z3454⟩⟩,⟨⟨Z650,(R (R Z5360 u90 90) u100 100),Z650,Z650⟩,⟨(R u65 Z1698 65),Z6682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2439 127),Z7193,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4227 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z877 20),(R Z5669 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1919,Z6814,Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u124 124),Z7415,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4643 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5805 u124 124),Z1108,Z1108⟩,⟨(R Z2080 u112 112),Z6920,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7606,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5037 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1481,Z6226,Z1481,Z1481⟩,⟨Z2242,Z7068,Z2242,Z2242⟩,⟨Z3522,Z7824,Z3522,Z3522⟩⟩,⟨⟨Z687,(R (R Z5406 u90 90) u124 124),Z687,Z687⟩,⟨Z1743,Z6728,Z1743,Z1743⟩,⟨Z2507,Z7222,Z2507,Z2507⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4342 u91 91) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R (R Z5696 u100 100) u124 124),Z928,Z928⟩,⟨Z1954,Z6837,Z1954,Z1954⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7469,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4676,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5841 u112 112) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z6946,Z2131,Z2131⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z574 76),(R Z5248 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨Z2310,Z7101,Z2310,Z2310⟩,Z3589⟩,⟨⟨(R u7 Z716 7),(R Z5468 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,Z6749,Z1768,Z1768⟩,⟨(R Z2584 u58 58),Z7273,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4478 u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z986 20),(R (R Z5736 u112 112) u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2923,Z7506,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z343 7),(R Z4930 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1217 96),Z5962,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2183,Z6986,Z2183,Z2183⟩,⟨Z3413,Z7713,Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R Z5296 u112 112) u124 124),Z609,Z609⟩,⟨(R u96 Z1635 96),Z6510,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2382 126),Z7153,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨Z773,(R (R Z5497 u91 91) u124 124),Z773,Z773⟩,⟨Z1819,Z6773,Z1819,Z1819⟩,⟨Z2637,Z7307,Z2637,Z2637⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5579 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1839,Z6800,Z1839,Z1839⟩,⟨(R u20 Z2675 20),Z7383,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z288,(R Z4582 u124 124),Z288,Z288⟩,⟨Z1075,(R Z5781 u124 124),Z1075,Z1075⟩,⟨Z2044,Z6893,Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7571,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5005 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨Z2220,Z7047,Z2220,Z2220⟩,⟨Z3470,Z7798,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z5373 u90 90),Z654,Z654⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2446 127),Z7197,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4247 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R Z5675 u100 100),Z897,Z897⟩,⟨Z1923,Z6820,Z1923,Z1923⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),Z7421,(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4652 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5817 u112 112),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7612,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z481 76),(R Z5045 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1490,Z6270,Z1490,Z1490⟩,⟨Z2247,Z7074,Z2247,Z2247⟩,⟨Z3531,Z7830,Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z5424 u91 91) u112 112),Z695,Z695⟩,⟨Z1756,Z6733,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z7240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5705 u100 100) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,Z6851,Z1961,Z1961⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7479,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4701 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5847 u112 112),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6954,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z7669,Z3373,Z3373⟩⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z5266 u124 124),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6386,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7112,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u7 Z723 7),(R Z5475 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1776,Z6753,Z1776,Z1776⟩,⟨Z2590,Z7283,Z2590,Z2590⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4496 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5750 u124 124),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6871,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7516,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4942 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1228 96),Z5978,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2188,Z7009,Z2188,Z2188⟩,⟨Z3424,Z7718,Z3424,Z3424⟩⟩,⟨⟨Z625,(R Z5308 u124 124),Z625,Z625⟩,⟨(R u96 (R u92 Z1643 92) 96),Z6578,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u126 Z2394 126),Z7158,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3656⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5506 u91 91) u124 124),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1823,Z6780,Z1823,Z1823⟩,⟨Z2642,Z7325,Z2642,Z2642⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33370 ok33370)
